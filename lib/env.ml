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

(* Classification (ADR 0017): every feature built here states exactly what
   it reads. A lifted feature reads only the domain snapshot and keeps the
   original's purity; memory and outcome features are library code, pure. *)
let lifted dep = { dep with Feature.reads = Feature.Domain }

let lift f =
  Feature.Unsafe.classify
    (lifted (Feature.dependency f))
    (Feature.contramap (fun env -> env.snapshot) f)

let lift_snapshot f =
  Feature.Unsafe.classify_snapshot
    (lifted (Feature.snapshot_dependency f))
    (Feature.contramap_snapshot (fun env -> env.snapshot) f)

(* "schema.name": unique per location, since a schema never declares one
   name twice (of either kind). *)
let feature_name (l : Cell.location) = l.schema.name ^ "." ^ l.name
let reads_memory loc = { Feature.purity = Pure; reads = Memory loc }
let reads_outcome field = { Feature.purity = Pure; reads = Outcome field }

let register r =
  Feature.Unsafe.classify_snapshot
    (reads_memory (Memory.register_location r))
    (Feature.snapshot ~namespace:"memory"
       ~name:(feature_name (Memory.register_location r))
       ~ty:Value.Int
       ~measure:(Memory.register_measure r)
       (fun env -> Some (Memory.get r env.memory)))

let table t ~id ~default =
  Feature.Unsafe.classify
    (reads_memory (Memory.table_location t))
    (Feature.candidate ~namespace:"memory"
       ~name:(feature_name (Memory.table_location t))
       ~ty:Value.Int ~measure:(Memory.table_measure t)
       (fun env c ->
         match Memory.find t env.memory (id c) with
         | Some v -> Some v
         | None -> default))

let outcome_namespace = "outcome"

let selected_count () =
  Feature.Unsafe.classify_snapshot
    (reads_outcome Selected_count)
    (Feature.snapshot ~namespace:outcome_namespace ~name:"selected_count"
       ~ty:Value.Int ~measure:Unitless (fun env ->
         Option.map
           (fun (o : _ Outcome.t) -> Int64.of_int (List.length o.selected))
           env.outcome))

let accepted () =
  Feature.Unsafe.classify_snapshot (reads_outcome Accepted)
    (Feature.snapshot ~namespace:outcome_namespace ~name:"accepted"
       ~ty:Value.Bool ~measure:Unitless (fun env ->
         Option.map (fun (o : _ Outcome.t) -> o.accepted) env.outcome))

let output ~measure () =
  Feature.Unsafe.classify_snapshot (reads_outcome Output)
    (Feature.snapshot ~namespace:outcome_namespace ~name:"output" ~ty:Value.Int
       ~measure (fun env ->
         Option.bind env.outcome (fun (o : _ Outcome.t) -> o.value)))

let was_selected ~id =
  Feature.Unsafe.classify
    (reads_outcome Was_selected)
    (Feature.candidate ~namespace:outcome_namespace ~name:"was_selected"
       ~ty:Value.Bool ~measure:Unitless (fun env c ->
         Option.map
           (fun o -> List.mem (id c) (Outcome.selected_ids o))
           env.outcome))

let reserved_namespaces = [ "memory"; outcome_namespace ]

let footprint deps =
  List.fold_left
    (fun acc (_, (d : Feature.dependency)) ->
      match d.reads with
      | Anything -> Cell.Unbounded
      | Memory l -> Cell.union acc (Cell.within [ l ])
      | Domain | Outcome _ -> acc)
    Cell.empty deps

let outcome_read (d : Feature.dependency) =
  match d.reads with Outcome f -> Some f | _ -> None

let is_library_feature (d : Feature.dependency) =
  match d.reads with Memory _ | Outcome _ -> true | Anything | Domain -> false
