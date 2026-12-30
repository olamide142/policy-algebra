(* Stateful policies (ADR 0006): unit tests and properties.

   Properties:
   - ST1 replay determinism: the same inputs give the same history;
   - ST2 simultaneous transitions: [all [a := b; b := a]] swaps, whatever
     the order inside [all];
   - ST3 round robin: over n workers, every n consecutive steps serve each
     worker exactly once;
   - ST4 GCRA: the limiter agrees with an independent reference
     implementation, and accepted times satisfy the burst bound;
   - ST5 a rejected request leaves the limiter's memory unchanged. *)

open Policy_algebra
module RR = Policy_algebra_examples.Round_robin
module RL = Policy_algebra_examples.Rate_limiter
module G = QCheck.Gen

(* ---------- A tiny two-register domain ---------- *)

type snap = { now : int64 }
type item = { name : string; pos : int64 }
type mem = { a : int64; b : int64; seen : (string * int64) list }

let m0 = { a = 1L; b = 2L; seen = [] }
let unit_t = Value.Measure.Named "t"
let schema = Memory.schema "stateful_tests"

let ra =
  Memory.register ~schema ~name:"a" ~measure:unit_t
    ~get:(fun m -> m.a)
    ~set:(fun m v -> { m with a = v })

let rb =
  Memory.register ~schema ~name:"b" ~measure:unit_t
    ~get:(fun m -> m.b)
    ~set:(fun m v -> { m with b = v })

let seen_t =
  Memory.table ~schema ~name:"seen" ~measure:unit_t
    ~find:(fun m id -> List.assoc_opt id m.seen)
    ~set:(fun m id v ->
      { m with seen = (id, v) :: List.remove_assoc id m.seen })

let a () = Expr.snapshot (Env.register ra)
let b () = Expr.snapshot (Env.register rb)

let now =
  Env.lift_snapshot
    (Feature.snapshot ~namespace:"t" ~name:"now" ~ty:Value.Int ~measure:unit_t
       (fun s -> Some s.now))

let items names =
  Result.get_ok
    (Candidate_set.of_list
       ~id:(fun i -> i.name)
       (List.mapi (fun i name -> { name; pos = Int64.of_int i }) names))

let ok_check p =
  match Stateful.check p with
  | Ok c -> c
  | Error es ->
      Alcotest.failf "check: %s"
        (String.concat "; " (List.map Error.to_string es))

let mem_of p ~memory =
  match
    Stateful.step (ok_check p) ~memory { now = 5L } (items [ "x"; "y" ])
  with
  | Ok (_, m) -> Ok m
  | Error e -> Error e

let with_transition transition =
  Stateful.make ~decide:Policy.id ~observe:Outcome.of_set ~transition

(* ---------- Unit tests ---------- *)

let swap_is_simultaneous () =
  let swap = Transition.(all [ set ra (b ()); set rb (a ()) ]) in
  match mem_of (with_transition swap) ~memory:m0 with
  | Ok m -> Alcotest.(check (pair int64 int64)) "swapped" (2L, 1L) (m.a, m.b)
  | Error e -> Alcotest.fail (Error.to_string e)

let conflicting_write () =
  let t = Transition.(all [ set ra (Expr.int 3L); set ra (Expr.int 4L) ]) in
  match mem_of (with_transition t) ~memory:m0 with
  | Error (Error.Conflicting_write { cell })
    when Cell.equal cell (Memory.register_cell ra) ->
      ()
  | Error e -> Alcotest.fail (Error.to_string e)
  | Ok _ -> Alcotest.fail "expected a conflicting write"

let exclusive_branches_may_share_a_cell () =
  let big = Expr.(gt (a ()) (int 0L)) in
  let t =
    Transition.(
      all
        [
          when_ big (set ra (Expr.int 10L));
          when_ (Expr.not_ big) (set ra (Expr.int 20L));
        ])
  in
  match mem_of (with_transition t) ~memory:m0 with
  | Ok m -> Alcotest.(check int64) "a" 10L m.a
  | Error e -> Alcotest.fail (Error.to_string e)

let pos =
  Env.lift
    (Feature.candidate ~namespace:"t" ~name:"pos" ~ty:Value.Int
       ~measure:(Named "position") (fun (_ : snap) i -> Some i.pos))

let set_each_writes_selected_only () =
  let p =
    Stateful.make
      ~decide:Policy.(rank [ desc (Expr.field pos) ] >>> first)
      ~observe:Outcome.of_selection
      ~transition:(Transition.set_each seen_t (Expr.snapshot now))
  in
  match mem_of p ~memory:m0 with
  | Ok m ->
      Alcotest.(check (list (pair string int64))) "seen" [ ("y", 5L) ] m.seen
  | Error e -> Alcotest.fail (Error.to_string e)

let outcome_read_rejected () =
  let p =
    Stateful.make
      ~decide:Policy.(if_ (Expr.snapshot (Env.accepted ())) id id)
      ~observe:Outcome.of_set ~transition:Transition.unchanged
  in
  match Stateful.check p with
  | Error [ Error.Outcome_read_in_decision { feature } ] ->
      Alcotest.(check string) "feature" "outcome.accepted" feature
  | Error es -> Alcotest.fail (String.concat "; " (List.map Error.to_string es))
  | Ok _ -> Alcotest.fail "expected Outcome_read_in_decision"

let transition_unit_mismatch () =
  let other =
    Env.lift_snapshot
      (Feature.snapshot ~namespace:"t" ~name:"count" ~ty:Value.Int
         ~measure:(Named "items") (fun _ -> Some 1L))
  in
  match
    Stateful.check (with_transition (Transition.set ra (Expr.snapshot other)))
  with
  | Error [ Error.Unit_mismatch _ ] -> ()
  | Error es -> Alcotest.fail (String.concat "; " (List.map Error.to_string es))
  | Ok _ -> Alcotest.fail "expected Unit_mismatch"

let missing_entry_without_default () =
  let last = Env.table seen_t ~id:(fun i -> i.name) ~default:None in
  let p =
    Stateful.make
      ~decide:Policy.(rank [ asc (Expr.field last) ] >>> first)
      ~observe:Outcome.of_selection ~transition:Transition.unchanged
  in
  match Stateful.step (ok_check p) ~memory:m0 { now = 0L } (items [ "x" ]) with
  | Error (Error.Missing_feature { feature; _ }) ->
      Alcotest.(check string) "feature" "memory.stateful_tests.seen" feature
  | Error e -> Alcotest.fail (Error.to_string e)
  | Ok _ -> Alcotest.fail "expected Missing_feature"

let failed_transition_writes_nothing () =
  (* The second write overflows; the first must not be applied either. *)
  let t =
    Transition.(
      all [ set ra (Expr.int 9L); set rb Expr.(add (int Int64.max_int) (b ())) ])
  in
  match mem_of (with_transition t) ~memory:m0 with
  | Error (Error.Overflow _) -> ()
  | Error e -> Alcotest.fail (Error.to_string e)
  | Ok _ -> Alcotest.fail "expected Overflow"

let demo_round_robin () =
  let c = ok_check RR.policy in
  let set = Result.get_ok (RR.workers [ "w1"; "w2"; "w3" ]) in
  let steps = List.init 7 (fun t -> ({ RR.now = Int64.of_int t }, set)) in
  match Stateful.simulate c ~init:RR.empty steps with
  | Error (_, e) -> Alcotest.fail (Error.to_string e)
  | Ok h ->
      Alcotest.(check (list string))
        "order"
        [ "w1"; "w2"; "w3"; "w1"; "w2"; "w3"; "w1" ]
        (List.concat_map (fun (s, _) -> Selection.ids s) h)

let unit_tests =
  [
    Alcotest.test_case "swap is simultaneous" `Quick swap_is_simultaneous;
    Alcotest.test_case "conflicting write" `Quick conflicting_write;
    Alcotest.test_case "set_each writes selected only" `Quick
      set_each_writes_selected_only;
    Alcotest.test_case "exclusive branches share a cell" `Quick
      exclusive_branches_may_share_a_cell;
    Alcotest.test_case "decision may not read outcome" `Quick
      outcome_read_rejected;
    Alcotest.test_case "transition unit mismatch" `Quick
      transition_unit_mismatch;
    Alcotest.test_case "missing entry without default" `Quick
      missing_entry_without_default;
    Alcotest.test_case "failed transition writes nothing" `Quick
      failed_transition_writes_nothing;
    Alcotest.test_case "round robin demo" `Quick demo_round_robin;
  ]

(* ---------- Properties ---------- *)

let test = QCheck.Test.make ~count:300

let st1_replay =
  let gen =
    G.(pair (int_range 1 6) (list_size (int_range 0 20) (int_range 0 5)))
  in
  test ~name:"ST1 replay determinism" (QCheck.make gen) (fun (n, extra) ->
      let names = List.init n (fun i -> Printf.sprintf "w%d" i) in
      (* Vary the candidate set between steps: drop worker [k mod n]. *)
      let steps =
        List.mapi
          (fun t k ->
            let keep = List.filteri (fun i _ -> n = 1 || i <> k mod n) names in
            ({ RR.now = Int64.of_int t }, Result.get_ok (RR.workers keep)))
          extra
      in
      let c = ok_check RR.policy in
      let run () =
        match Stateful.simulate c ~init:RR.empty steps with
        | Ok h ->
            Ok
              (List.map
                 (fun (s, (m : RR.memory)) ->
                   (Selection.ids s, List.sort compare m.last_served))
                 h)
        | Error (i, e) -> Error (i, Error.to_string e)
      in
      run () = run ())

let st2_order_independent =
  test ~name:"ST2 all is order-independent and simultaneous"
    (QCheck.make G.(triple int64 int64 bool))
    (fun (x, y, flip) ->
      let writes = Transition.[ set ra (b ()); set rb (a ()) ] in
      let t = Transition.all (if flip then List.rev writes else writes) in
      match mem_of (with_transition t) ~memory:{ m0 with a = x; b = y } with
      | Ok m -> m.a = y && m.b = x
      | Error _ -> false)

let st3_round_robin_fair =
  test ~name:"ST3 round robin serves each worker once per n steps"
    (QCheck.make G.(pair (int_range 1 7) (int_range 0 40)))
    (fun (n, steps) ->
      let set =
        Result.get_ok
          (RR.workers (List.init n (fun i -> Printf.sprintf "w%d" i)))
      in
      let inputs =
        List.init steps (fun t -> ({ RR.now = Int64.of_int t }, set))
      in
      match Stateful.simulate (ok_check RR.policy) ~init:RR.empty inputs with
      | Error _ -> false
      | Ok h ->
          let served =
            Array.of_list (List.concat_map (fun (s, _) -> Selection.ids s) h)
          in
          let ok = ref (Array.length served = steps) in
          for i = 0 to steps - n do
            let window = Array.to_list (Array.sub served i n) in
            if List.length (List.sort_uniq compare window) <> n then ok := false
          done;
          !ok)

(* An independent GCRA, written directly: the reference for ST4. *)
let gcra_reference ~interval ~burst times =
  let tau = Int64.(mul (of_int (burst - 1)) interval) in
  let _, decisions =
    List.fold_left
      (fun (tat, acc) t ->
        if Int64.compare tat (Int64.add t tau) <= 0 then
          (Int64.add (max tat t) interval, true :: acc)
        else (tat, false :: acc))
      (0L, []) times
  in
  List.rev decisions

let st4_gcra =
  let gen =
    G.(
      triple (int_range 1 5) (int_range 1 4)
        (map
           (fun gaps ->
             List.rev
               (snd
                  (List.fold_left
                     (fun (t, acc) g -> (t + g, (t + g) :: acc))
                     (0, []) gaps)))
           (list_size (int_range 0 30) (int_range 0 4))))
  in
  test ~name:"ST4 GCRA matches reference and burst bound" (QCheck.make gen)
    (fun (interval, burst, times) ->
      let interval = Int64.of_int interval in
      let times = List.map Int64.of_int times in
      let c = ok_check (RL.policy ~interval ~burst) in
      let arrivals = List.mapi (fun i t -> (t, Printf.sprintf "r%d" i)) times in
      match Stateful.simulate c ~init:RL.empty (RL.arrivals arrivals) with
      | Error _ -> false
      | Ok h ->
          let got = List.map (fun (v, _) -> Verdict.is_accepted v) h in
          let accepted =
            Array.of_list (List.filteri (fun i _ -> List.nth got i) times)
          in
          let bound = ref true in
          let k = Array.length accepted in
          for i = 0 to k - 1 do
            for j = i + 1 to k - 1 do
              let need = Int64.(mul (of_int (j - i - (burst - 1))) interval) in
              if Int64.compare (Int64.sub accepted.(j) accepted.(i)) need < 0
              then bound := false
            done
          done;
          got = gcra_reference ~interval ~burst times && !bound)

let st5_reject_keeps_memory =
  test ~name:"ST5 rejection leaves memory unchanged"
    (QCheck.make G.(pair (int_range 0 100) (int_range 0 100)))
    (fun (tat, now) ->
      let c = ok_check (RL.policy ~interval:3L ~burst:1) in
      let memory = { RL.tat = Int64.of_int tat } in
      match RL.arrivals [ (Int64.of_int now, "r") ] with
      | [ (s, set) ] -> (
          match Stateful.step c ~memory s set with
          | Ok (Verdict.Rejected _, m) -> m = memory
          | Ok (Verdict.Accepted _, m) -> m.tat > memory.tat
          | Error _ -> false)
      | _ -> false)

let properties =
  List.map QCheck_alcotest.to_alcotest
    [
      st1_replay;
      st2_order_independent;
      st3_round_robin_fair;
      st4_gcra;
      st5_reject_keeps_memory;
    ]
