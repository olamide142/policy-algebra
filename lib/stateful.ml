(* Stateful policies. See stateful.mli.

   A checked stateful policy holds its decision policy already checked, so
   [step] can call Eval.run directly. As with Check.checked, the guarantee
   that it was validated comes from the type being abstract in the
   interface. *)

type ('s, 'm, 'c, 'b) t = {
  decide : (('s, 'm, 'c) Env.t, 'c Candidate_set.t, 'b) Policy.t;
  observe : 'b -> 'c Outcome.t;
  transition : ('s, 'm, 'c) Transition.t;
  on_event : ('s, 'm, 'c) Transition.t;
}

let make ~decide ~observe ~transition =
  { decide; observe; transition; on_event = Transition.unchanged }

let on_event t p = { p with on_event = t }

let to_string p =
  Printf.sprintf "decide: %s; transition: %s%s"
    (Inspect.to_string p.decide)
    (Transition.to_string p.transition)
    (match p.on_event with
    | Transition.All [] -> ""
    | t -> "; on event: " ^ Transition.to_string t)

type ('s, 'm, 'c, 'b) checked = {
  policy : ('s, 'm, 'c, 'b) t;
  decide_checked : (('s, 'm, 'c) Env.t, 'c Candidate_set.t, 'b) Check.checked;
}

let check p =
  let decide_result = Check.policy p.decide in
  let decide_errors =
    match decide_result with Ok _ -> [] | Error errs -> errs
  in
  (* Phase separation: the decision may not read what only exists after it. *)
  let outcome_reads =
    Inspect.features p.decide
    |> List.filter Env.is_outcome_feature
    |> List.map (fun id ->
        Error.Outcome_read_in_decision { feature = Feature.Id.to_string id })
  in
  let cross_conflicts =
    Check.feature_conflicts
      (Inspect.feature_uses p.decide
      @ Transition.features p.transition
      @ Transition.features p.on_event)
  in
  let errors =
    decide_errors
    @ Transition.errors p.transition
    @ Transition.errors p.on_event
    @ outcome_reads
    @ List.filter (fun e -> not (List.mem e decide_errors)) cross_conflicts
  in
  match (errors, decide_result) with
  | [], Ok decide_checked -> Ok { policy = p; decide_checked }
  | errs, _ -> Error errs

let ( let* ) = Result.bind

let step_delta c ~memory snapshot candidates =
  let env = Env.before snapshot memory in
  let* decision = Eval.run c.decide_checked env candidates in
  let env = Env.after env (c.policy.observe decision) in
  let* d = Transition.delta env c.policy.transition in
  Ok (decision, d)

let step c ~memory snapshot candidates =
  let* decision, d = step_delta c ~memory snapshot candidates in
  Ok (decision, Transition.commit memory d)

let simulate c ~init steps =
  let rec go i memory acc = function
    | [] -> Ok (List.rev acc)
    | (snapshot, candidates) :: rest -> (
        match step c ~memory snapshot candidates with
        | Error e -> Error (i, e)
        | Ok (decision, memory) ->
            go (i + 1) memory ((decision, memory) :: acc) rest)
  in
  go 0 init [] steps

(* An event is applied like a decision's transition, with the involved
   candidates standing in for the selection. No decision is evaluated, so
   nothing here can read a decision. *)
let react_delta c ~memory snapshot events =
  let env = Env.after (Env.before snapshot memory) (Outcome.of_set events) in
  Transition.delta env c.policy.on_event

let react c ~memory snapshot events =
  let* d = react_delta c ~memory snapshot events in
  Ok (Transition.commit memory d)

let of_pure ~observe p =
  make
    ~decide:(Policy.map_snapshot (fun (env : _ Env.t) -> env.snapshot) p)
    ~observe ~transition:Transition.unchanged

let reads p =
  List.sort_uniq String.compare
    (List.filter_map Env.memory_cell (Inspect.features p.decide)
    @ Transition.reads p.transition
    @ Transition.reads p.on_event)

let writes p =
  List.sort_uniq String.compare
    (Transition.writes p.transition @ Transition.writes p.on_event)

let streams p =
  List.sort_uniq String.compare
    (Inspect.streams p.decide
    @ Transition.streams p.transition
    @ Transition.streams p.on_event)

let policy_of c = c.policy
