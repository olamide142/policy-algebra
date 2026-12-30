(* Stateful environments. See env.mli.

   Memory and outcome features are ordinary features whose getters read the
   corresponding field. An outcome feature returns [None] (missing) while
   [outcome] is [None], so even if a decision read one, it would fail
   rather than see a value; Stateful.check also rejects that statically. *)

type ('s, 'm, 'c) t = {
  snapshot : 's;
  memory : 'm;
  outcome : 'c Outcome.t option;
}

let before snapshot memory = { snapshot; memory; outcome = None }
let after env o = { env with outcome = Some o }
let with_memory env memory = { env with memory }
let lift f = Feature.contramap (fun env -> env.snapshot) f
let lift_snapshot f = Feature.contramap_snapshot (fun env -> env.snapshot) f

let register r =
  Feature.snapshot ~namespace:"memory" ~name:(Memory.register_name r)
    ~ty:Value.Int ~measure:(Memory.register_measure r) (fun env ->
      Some (Memory.get r env.memory))

let table t ~id ~default =
  Feature.candidate ~namespace:"memory" ~name:(Memory.table_name t)
    ~ty:Value.Int ~measure:(Memory.table_measure t) (fun env c ->
      match Memory.find t env.memory (id c) with
      | Some v -> Some v
      | None -> default)

let outcome_namespace = "outcome"

let selected_count () =
  Feature.snapshot ~namespace:outcome_namespace ~name:"selected_count"
    ~ty:Value.Int ~measure:Unitless (fun env ->
      Option.map
        (fun (o : _ Outcome.t) -> Int64.of_int (List.length o.selected))
        env.outcome)

let accepted () =
  Feature.snapshot ~namespace:outcome_namespace ~name:"accepted" ~ty:Value.Bool
    ~measure:Unitless (fun env ->
      Option.map (fun (o : _ Outcome.t) -> o.accepted) env.outcome)

let output ~measure () =
  Feature.snapshot ~namespace:outcome_namespace ~name:"output" ~ty:Value.Int
    ~measure (fun env ->
      Option.bind env.outcome (fun (o : _ Outcome.t) -> o.value))

let was_selected ~id =
  Feature.candidate ~namespace:outcome_namespace ~name:"was_selected"
    ~ty:Value.Bool ~measure:Unitless (fun env c ->
      Option.map (fun o -> List.mem (id c) (Outcome.selected_ids o)) env.outcome)

let memory_cell (id : Feature.Id.t) =
  if String.equal id.namespace "memory" then Some id.name else None

let is_outcome_feature (id : Feature.Id.t) =
  String.equal id.namespace outcome_namespace
