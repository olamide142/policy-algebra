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

module TB = Policy_algebra_examples.Token_bucket
module RB = Policy_algebra_examples.Retry_backoff
module AS = Policy_algebra_examples.Autoscaler

let verdict_string = function
  | Verdict.Accepted _ -> "accepted"
  | Verdict.Rejected { reason; _ } -> "rejected (" ^ reason ^ ")"

let () =
  print_newline ();
  print_endline "Token bucket (capacity 2 tokens, rate 1 token/tick)";
  print_endline "===================================================";
  Printf.printf "%s\n" (Stateful.to_string TB.policy);
  let checked =
    match Stateful.check TB.policy with Ok c -> c | Error e -> fail e
  in
  let arrivals =
    [
      (0L, "r1");
      (0L, "r2");
      (0L, "r3");
      (1L, "r4");
      (1L, "r5");
      (4L, "r6");
      (4L, "r7");
      (4L, "r8");
    ]
  in
  match
    Stateful.simulate checked ~init:(TB.initial ~capacity:2L)
      (TB.arrivals ~capacity:2L ~rate:1L arrivals)
  with
  | Error (i, e) -> Printf.printf "step %d: %s\n" i (Error.to_string e)
  | Ok history ->
      List.iter2
        (fun (t, id) (v, (m : TB.memory)) ->
          Printf.printf "  tick %Ld %s: %-28s tokens after = %Ld\n" t id
            (verdict_string v) m.tokens)
        arrivals history

let () =
  print_newline ();
  print_endline "Retry with backoff (base 1, cap 4, at most 5 attempts)";
  print_endline "======================================================";
  let policy = RB.policy ~base:1L ~cap:4L ~max_attempts:5L in
  Printf.printf "%s\n" (Stateful.to_string policy);
  let checked =
    match Stateful.check policy with Ok c -> c | Error e -> fail e
  in
  let events = List.init 16 (fun t -> (Int64.of_int t, t = 12)) in
  match
    Stateful.simulate checked ~init:(RB.initial ~base:1L) (RB.steps events)
  with
  | Error (i, e) -> Printf.printf "step %d: %s\n" i (Error.to_string e)
  | Ok history ->
      List.iter2
        (fun (t, ok) (v, (m : RB.memory)) ->
          match v with
          | Verdict.Accepted _ ->
              Printf.printf
                "  tick %2Ld: retry (attempt %Ld, next at %Ld, delay now %Ld)\n"
                t m.attempts m.next_at m.delay
          | Rejected _ when ok ->
              Printf.printf "  tick %2Ld: succeeded, reset\n" t
          | Rejected _ -> ())
        events history

let () =
  print_newline ();
  print_endline "Autoscaler (HPA rule over replica counts 1..10)";
  print_endline "===============================================";
  Printf.printf "%s\n" (Inspect.to_string AS.policy);
  let candidates = AS.range ~min:1L ~max:10L in
  List.iter
    (fun (current, metric, target) ->
      let s = { AS.current; metric; target } in
      match Eval.check_and_run AS.policy s candidates with
      | Ok sel ->
          Printf.printf
            "  %Ld replicas at %Ld millicpu, target %Ld: scale to %s (closed \
             form %s)\n"
            current metric target
            (String.concat ", " (Selection.ids sel))
            (match Expr.eval_ctx s (AS.desired ()) with
            | Ok d -> Int64.to_string d
            | Error e -> Error.to_string e)
      | Error es -> fail es)
    [ (3L, 900L, 500L); (4L, 200L, 500L); (8L, 900L, 500L) ]

module Cache = Policy_algebra_examples.Cache

let () =
  print_newline ();
  print_endline "Cache eviction with event-driven history (capacity 3)";
  print_endline "=====================================================";
  let accesses = [ "a"; "a"; "a"; "b"; "c"; "d"; "b"; "e"; "a"; "c" ] in
  Printf.printf "accesses: %s\n" (String.concat " " accesses);
  List.iter
    (fun (name, policy) ->
      Printf.printf "%s: %s\n" name (Stateful.to_string policy);
      match Cache.run policy ~capacity:3 accesses with
      | Error e -> Printf.printf "  error: %s\n" e
      | Ok evictions ->
          Printf.printf "  evictions: %s\n"
            (String.concat " "
               (List.map2
                  (fun k -> function None -> k | Some e -> k ^ "(-" ^ e ^ ")")
                  accesses evictions)))
    [ ("LRU", Cache.lru); ("LFU", Cache.lfu) ]

module Pid = Policy_algebra_examples.Pid

let () =
  print_newline ();
  print_endline "PID controller (numeric decision), closed loop";
  print_endline "==============================================";
  let policy = Pid.policy ~u_min:0L ~u_max:400L ~i_max:1000L in
  Printf.printf "%s\n" (Stateful.to_string policy);
  let checked =
    match Stateful.check policy with Ok c -> c | Error e -> fail e
  in
  (* Plant (outside the algebra): level moves a fifth of the way toward the
     applied power each tick. *)
  let rec loop t level memory =
    if t <= 30 then
      let s =
        {
          Pid.setpoint = 100L;
          measurement = level;
          dt = 1L;
          kp = 2000L;
          ki = 200L;
          kd = 500L;
        }
      in
      match Stateful.step checked ~memory s Pid.no_candidates with
      | Error e -> Printf.printf "  error: %s\n" (Error.to_string e)
      | Ok (u, memory) ->
          if t mod 3 = 0 then
            Printf.printf "  tick %2d: level %3Ld, output %3Ld, integral %4Ld\n"
              t level u memory.Pid.integral;
          loop (t + 1)
            (Int64.add level (Int64.div (Int64.sub u level) 5L))
            memory
  in
  loop 0 20L Pid.empty

module Bandit = Policy_algebra_examples.Bandit

let () =
  print_newline ();
  print_endline "Epsilon-greedy bandit (explicit, seeded randomness)";
  print_endline "===================================================";
  let probabilities = [ ("a", 200L); ("b", 500L); ("c", 700L) ] in
  Printf.printf "arms pay 1 with probability (per mille): %s\n"
    (String.concat ", "
       (List.map (fun (a, p) -> Printf.sprintf "%s %Ld" a p) probabilities));
  List.iter
    (fun eps ->
      let policy = Bandit.policy ~epsilon_milli:eps in
      if eps = 100L then Printf.printf "%s\n" (Stateful.to_string policy);
      match Bandit.play policy ~base:1L ~rounds:2000 probabilities with
      | Error e -> Printf.printf "  error: %s\n" e
      | Ok pulls ->
          Printf.printf "  epsilon %4Ld/1000, 2000 rounds: pulls %s\n" eps
            (String.concat ", "
               (List.map (fun (a, n) -> Printf.sprintf "%s %Ld" a n) pulls)))
    [ 0L; 100L; 1000L ]
