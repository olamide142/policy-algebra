(* Stateful policies (ADR 0006): round robin and a GCRA rate limiter, run in
   the deterministic reference simulator. *)

open Policy_algebra
module RR = Policy_algebra_examples.Round_robin
module RL = Policy_algebra_examples.Rate_limiter

let fail errs =
  prerr_endline (String.concat "; " (List.map Error.to_string errs));
  exit 1

let () =
  print_endline "Round robin (least recently served)";
  print_endline "===================================";
  Printf.printf "%s\n" (Stateful.to_string RR.policy);
  let checked =
    match Stateful.check RR.policy with Ok c -> c | Error e -> fail e
  in
  let set = Result.get_ok (RR.workers [ "w1"; "w2"; "w3" ]) in
  let steps = List.init 7 (fun t -> ({ RR.now = Int64.of_int t }, set)) in
  (match Stateful.simulate checked ~init:RR.empty steps with
  | Error (i, e) -> Printf.printf "step %d: %s\n" i (Error.to_string e)
  | Ok history ->
      List.iteri
        (fun t (sel, _) ->
          Printf.printf "  tick %d: %s\n" t
            (String.concat ", " (Selection.ids sel)))
        history);
  print_newline ();
  print_endline "Rate limiter (GCRA, interval 2 ticks, burst 3)";
  print_endline "==============================================";
  let policy = RL.policy ~interval:2L ~burst:3 in
  Printf.printf "%s\n" (Stateful.to_string policy);
  let checked =
    match Stateful.check policy with Ok c -> c | Error e -> fail e
  in
  let arrivals =
    [
      (0L, "r1");
      (0L, "r2");
      (0L, "r3");
      (0L, "r4");
      (1L, "r5");
      (2L, "r6");
      (6L, "r7");
      (6L, "r8");
    ]
  in
  match Stateful.simulate checked ~init:RL.empty (RL.arrivals arrivals) with
  | Error (i, e) -> Printf.printf "step %d: %s\n" i (Error.to_string e)
  | Ok history ->
      List.iter2
        (fun (t, id) (v, (m : RL.memory)) ->
          Printf.printf "  tick %Ld %s: %-28s tat after = %Ld\n" t id
            (match v with
            | Verdict.Accepted _ -> "accepted"
            | Rejected { reason; _ } -> "rejected (" ^ reason ^ ")")
            m.tat)
        arrivals history
