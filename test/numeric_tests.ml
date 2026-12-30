(* Numeric decisions (ADR 0009).
   - N1: [p >>> compute e ≡ compute e] when [p] is total; C8 shows it fails
     when [p] can fail (the error of [p] is still reported);
   - PID1: the PID example agrees with a direct reference implementation;
   - PID2: its output stays in [u_min, u_max], its integral in ±i_max;
   - AS2: the numeric autoscaler agrees with the ranking one;
   - transitions can read the numeric output; unit errors in gains. *)

open Policy_algebra
open Fixtures
module Pid = Policy_algebra_examples.Pid
module AS = Policy_algebra_examples.Autoscaler
module G = QCheck.Gen

let test = QCheck.Test.make ~count:300

let n1 =
  test ~name:"N1 total p >>> compute e = compute e"
    (QCheck.make G.(pair Properties.gen_items (int_range (-5) 5)))
    (fun (items, k) ->
      let e = Expr.(add cap (int (Int64.of_int k))) in
      let run p = Eval.check_and_run p snap0 (set_exn items) in
      run Policy.(filter Expr.(ge a (int 0L)) >>> compute e)
      = run (Policy.compute e))

let c8 () =
  (* [maybe] is missing for ids starting with "missing": the filter fails, so the
     composition fails while [compute e] alone succeeds. *)
  let e = Expr.(add cap (int 1L)) in
  let set = set_exn [ item "missing1" ] in
  let left =
    Eval.check_and_run
      Policy.(filter Expr.(ge maybe (int 0L)) >>> compute e)
      snap0 set
  and right = Eval.check_and_run (Policy.compute e) snap0 set in
  Alcotest.(check bool) "left fails" true (Result.is_error left);
  Alcotest.(check bool) "right is 6" true (right = Ok 6L)

(* Direct PID reference, same integer rounding. *)
let ref_pid ~u_min ~u_max ~i_max ~dt ~kp ~ki ~kd ~setpoint measurements =
  let fdiv a b =
    let q = Int64.div a b and r = Int64.rem a b in
    if r <> 0L && Int64.compare r 0L < 0 <> (Int64.compare b 0L < 0) then
      Int64.pred q
    else q
  in
  let clamp lo hi x = max lo (min hi x) in
  let _, out =
    List.fold_left
      (fun ((integral, prev), acc) m ->
        let e = Int64.sub setpoint m in
        let i' =
          clamp (Int64.neg i_max) i_max (Int64.add integral (Int64.mul e dt))
        in
        let u =
          fdiv
            (Int64.add
               (Int64.add (Int64.mul kp e) (Int64.mul ki i'))
               (fdiv (Int64.mul kd (Int64.sub e prev)) dt))
            1000L
        in
        ((i', e), (clamp u_min u_max u, i') :: acc))
      ((0L, 0L), [])
      measurements
  in
  List.rev out

let gen_pid =
  G.(
    pair
      (quad (int_range 1 3) (int_range 0 3000) (int_range 0 500)
         (int_range 0 1000))
      (pair (int_range 0 200) (list_size (int_range 0 30) (int_range 0 200))))

let pid_laws =
  [
    test ~name:"PID1 PID2 PID agrees with the reference and stays in bounds"
      (QCheck.make gen_pid) (fun ((dt, kp, ki, kd), (setpoint, ms)) ->
        let i64 = Int64.of_int in
        let u_min = -300L and u_max = 300L and i_max = 500L in
        let snap m =
          {
            Pid.setpoint = i64 setpoint;
            measurement = i64 m;
            dt = i64 dt;
            kp = i64 kp;
            ki = i64 ki;
            kd = i64 kd;
          }
        in
        let c =
          match Stateful.check (Pid.policy ~u_min ~u_max ~i_max) with
          | Ok c -> c
          | Error _ -> QCheck.Test.fail_report "check failed"
        in
        match
          Stateful.simulate c ~init:Pid.empty
            (List.map (fun m -> (snap m, Pid.no_candidates)) ms)
        with
        | Error (_, e) -> QCheck.Test.fail_reportf "%s" (Error.to_string e)
        | Ok h ->
            let got =
              List.map (fun (u, (m : Pid.memory)) -> (u, m.integral)) h
            in
            got
            = ref_pid ~u_min ~u_max ~i_max ~dt:(i64 dt) ~kp:(i64 kp)
                ~ki:(i64 ki) ~kd:(i64 kd) ~setpoint:(i64 setpoint)
                (List.map i64 ms)
            && List.for_all
                 (fun (u, i) ->
                   u >= u_min && u <= u_max
                   && i >= Int64.neg i_max
                   && i <= i_max)
                 got);
    test ~name:"AS2 numeric autoscaler agrees with the ranking one"
      (QCheck.make
         G.(
           pair
             (triple (int_range 1 50) (int_range 0 2000) (int_range 1 1000))
             (pair (int_range 1 10) (int_range 0 30))))
      (fun ((current, metric, target), (lo, width)) ->
        let i64 = Int64.of_int in
        let lo = i64 lo and hi = i64 (lo + width) in
        let s =
          { AS.current = i64 current; metric = i64 metric; target = i64 target }
        in
        let set = AS.range ~min:lo ~max:hi in
        match
          ( Eval.check_and_run AS.policy s set,
            Eval.check_and_run (AS.compute_policy ~lo ~hi) s set )
        with
        | Ok sel, Ok n -> Selection.ids sel = [ Int64.to_string n ]
        | _ -> false);
  ]

let schema = Memory.schema "numeric_tests"

let unit_tests =
  let t name f = Alcotest.test_case name `Quick f in
  [
    t "C8 compute after a failing stage" c8;
    t "compute trace" (fun () ->
        match Check.policy (Policy.compute Expr.(add cap (int 2L))) with
        | Error _ -> Alcotest.fail "check"
        | Ok c -> (
            match Eval.run_traced c snap0 (set_exn []) with
            | Ok (7L, steps) ->
                Alcotest.(check string)
                  "trace" "compute((cap + 2)): 7"
                  (Eval.trace_to_string steps)
            | _ -> Alcotest.fail "expected 7"));
    t "transition reads the numeric output" (fun () ->
        let last =
          Memory.register ~schema ~name:"last" ~measure:Pid.power
            ~get:(fun (m : int64) -> m)
            ~set:(fun _ v -> v)
        in
        (* The decision outputs power: a snapshot quantity in power. *)
        let setpoint () =
          Expr.snapshot
            (Env.lift_snapshot
               (Feature.snapshot ~namespace:"pid" ~name:"setpoint" ~ty:Value.Int
                  ~measure:Pid.power (fun () -> Some 42L)))
        in
        let p =
          Stateful.make
            ~decide:(Policy.compute (setpoint ()))
            ~observe:Outcome.of_number
            ~transition:
              (Transition.set last
                 (Expr.snapshot (Env.output ~measure:Pid.power ())))
        in
        match Stateful.check p with
        | Error es ->
            Alcotest.fail (String.concat "; " (List.map Error.to_string es))
        | Ok c ->
            Alcotest.(check bool)
              "memory" true
              (Stateful.step c ~memory:0L () Pid.no_candidates = Ok (42L, 42L)));
    t "U2 a relabelled output unit is rejected" (fun () ->
        (* compute 42 is dimensionless; reading it as power would relabel a
           number without a conversion (ADR 0018). *)
        let last =
          Memory.register ~schema:(Memory.schema "u2") ~name:"last"
            ~measure:Pid.power
            ~get:(fun (m : int64) -> m)
            ~set:(fun _ v -> v)
        in
        let relabel decide =
          Stateful.make ~decide ~observe:Outcome.of_number
            ~transition:
              (Transition.set last
                 (Expr.snapshot (Env.output ~measure:Pid.power ())))
        in
        let expect name decided result =
          match result with
          | Error es ->
              Alcotest.(check bool)
                name true
                (List.exists
                   (function
                     | Error.Output_unit_mismatch { decided = d; _ } ->
                         d = decided
                     | _ -> false)
                   es)
          | Ok _ -> Alcotest.failf "%s: accepted" name
        in
        expect "dimensionless" (Some Value.Measure.Unitless)
          (Stateful.check (relabel (Policy.compute (Expr.int 42L))));
        (* A non-numeric decision has no output unit to relabel. *)
        expect "not numeric" None
          (Stateful.check
             (Stateful.make
                ~decide:Policy.(rank [] >>> take 1)
                ~observe:(fun s -> Outcome.of_selection s)
                ~transition:
                  (Transition.set last
                     (Expr.snapshot (Env.output ~measure:Pid.power ())))));
        (* Branches of a numeric decision must agree on their unit. *)
        let tick () =
          Expr.snapshot
            (Feature.snapshot ~namespace:"pid" ~name:"t" ~ty:Value.Int
               ~measure:(Named "tick") (fun () -> Some 1L))
        in
        match
          Check.policy
            (Policy.if_ Expr.true_
               (Policy.compute (tick ()))
               (Policy.compute
                  (Expr.snapshot
                     (Feature.snapshot ~namespace:"pid" ~name:"p" ~ty:Value.Int
                        ~measure:Pid.power (fun () -> Some 1L)))))
        with
        | Error
            [ Error.Unit_mismatch { node = "if branches (output unit)"; _ } ] ->
            ()
        | _ -> Alcotest.fail "branches with different units accepted");
    t "gain units are checked" (fun () ->
        (* kp declared as plain power: kp * e is power*level, not power. *)
        let bad_kp =
          Expr.snapshot
            (Feature.snapshot ~namespace:"pid" ~name:"bad_kp" ~ty:Value.Int
               ~measure:Pid.power (fun () -> Some 1L))
        and e =
          Expr.snapshot
            (Feature.snapshot ~namespace:"pid" ~name:"err" ~ty:Value.Int
               ~measure:Pid.level (fun () -> Some 1L))
        in
        match
          Check.policy
            (Policy.compute
               Expr.(
                 add (mul bad_kp e)
                   (snapshot
                      (Feature.snapshot ~namespace:"pid" ~name:"bias"
                         ~ty:Value.Int ~measure:Pid.power (fun () -> Some 0L)))))
        with
        | Error [ Error.Unit_mismatch _ ] -> ()
        | _ -> Alcotest.fail "expected Unit_mismatch");
  ]

let properties = List.map QCheck_alcotest.to_alcotest (n1 :: pid_laws)
