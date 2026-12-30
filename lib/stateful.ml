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
  transition_checked : ('s, 'm, 'c) Transition.checked;
  on_event_checked : ('s, 'm, 'c) Transition.checked;
}

let all_dependencies p =
  Inspect.dependencies p.decide
  @ Transition.dependencies p.transition
  @ Transition.dependencies p.on_event

let reads p =
  Cell.union
    (Env.footprint (Inspect.dependencies p.decide))
    (Cell.union (Transition.reads p.transition) (Transition.reads p.on_event))

let writes p =
  List.sort_uniq Cell.compare_location
    (Transition.writes p.transition @ Transition.writes p.on_event)

let write_footprint p = Cell.within (writes p)

let schemas p =
  let read_locations =
    match reads p with Cell.Within ls -> ls | Unbounded -> []
  in
  List.map (fun (l : Cell.location) -> l.schema) (read_locations @ writes p)

let check p =
  let decide_result = Check.policy p.decide in
  let decide_errors =
    match decide_result with Ok _ -> [] | Error errs -> errs
  in
  let transition_result = Transition.check p.transition in
  let on_event_result = Transition.check p.on_event in
  let errors_of = function Ok _ -> [] | Error errs -> errs in
  (* Phase separation: the decision may not read what only exists after it. *)
  let outcome_reads =
    Inspect.dependencies p.decide
    |> List.filter (fun (_, d) -> Option.is_some (Env.outcome_read d))
    |> List.map (fun (id, _) ->
        Error.Outcome_read_in_decision { feature = Feature.Id.to_string id })
  in
  (* Only library features may use the reserved namespaces, so that a
     namespace never vouches for a feature the library did not build. *)
  let reserved =
    all_dependencies p
    |> List.filter (fun ((id : Feature.Id.t), d) ->
        List.mem id.namespace Env.reserved_namespaces
        && not (Env.is_library_feature d))
    |> List.map (fun (id, _) -> Feature.Id.to_string id)
    |> List.sort_uniq String.compare
    |> List.map (fun feature -> Error.Reserved_namespace { feature })
  in
  (* Units survive the decision (ADR 0018): an output read must declare the
     decision's output unit. *)
  let decided = Check.output_measure p.decide in
  let output_units =
    Transition.dependencies p.transition @ Transition.dependencies p.on_event
    |> List.filter_map (fun ((id : Feature.Id.t), d) ->
        match (Env.outcome_read d, decided) with
        | Some Feature.Output, Some m when Value.Measure.equal m id.measure ->
            None
        | Some Feature.Output, _ ->
            Some
              (Error.Output_unit_mismatch
                 {
                   feature = Feature.Id.to_string id;
                   declared = id.measure;
                   decided;
                 })
        | _ -> None)
    |> List.sort_uniq compare
  in
  let cross_conflicts =
    Check.feature_conflicts
      (Inspect.feature_uses p.decide
      @ Transition.features p.transition
      @ Transition.features p.on_event)
  in
  let transition_errors =
    errors_of transition_result @ errors_of on_event_result
  in
  let errors =
    decide_errors
    @ List.filter
        (fun e -> not (List.mem e decide_errors))
        (transition_errors @ outcome_reads @ reserved @ output_units
        @ Check.schema_conflicts (schemas p)
        @ cross_conflicts)
  in
  let errors =
    List.fold_left
      (fun acc e -> if List.mem e acc then acc else acc @ [ e ])
      [] errors
  in
  match (errors, decide_result, transition_result, on_event_result) with
  | [], Ok decide_checked, Ok transition_checked, Ok on_event_checked ->
      Ok { policy = p; decide_checked; transition_checked; on_event_checked }
  | errs, _, _, _ -> Error errs

let ( let* ) = Result.bind

let step_delta c ~memory snapshot candidates =
  let env = Env.before snapshot memory in
  let* decision = Eval.run c.decide_checked env candidates in
  let env = Env.after env (c.policy.observe decision) in
  let* d = Transition.delta env c.transition_checked in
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
  Transition.delta env c.on_event_checked

let react c ~memory snapshot events =
  let* d = react_delta c ~memory snapshot events in
  Ok (Transition.commit memory d)

(* Embed a pure policy: its features are read through Env.lift, so they keep
   their identity and purity and are classified as reading only the domain
   snapshot (ADR 0017). *)
let of_pure ~observe p =
  make
    ~decide:
      (Policy.map_features
         { Expr.candidate = Env.lift; snapshot = Env.lift_snapshot }
         p)
    ~observe ~transition:Transition.unchanged

let streams p =
  List.sort_uniq String.compare
    (Inspect.streams p.decide
    @ Transition.streams p.transition
    @ Transition.streams p.on_event)

let policy_of c = c.policy
