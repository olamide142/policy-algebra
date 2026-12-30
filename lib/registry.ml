(* Registry of feature contracts. See registry.mli. A small association list
   in registration order: registries are tens or hundreds of entries and are
   built once. *)

type t = Contract.t list (* reversed registration order *)

let empty = []
let contracts t = List.rev t
let find t name = List.find_opt (fun c -> Contract.name c = name) t

let add (c : Contract.t) t =
  match find t (Contract.name c) with
  | Some _ ->
      Error
        (Error.Invalid_contract
           { feature = Contract.name c; reason = "registered twice" })
  | None -> Ok (c :: t)

(* Library features live in reserved namespaces; Stateful.check rejects any
   other feature there (Reserved_namespace). *)
let internal (id : Feature.Id.t) = List.mem id.namespace Env.reserved_namespaces

let rec cycle_from t path name =
  (* A cycle through [name], following dependencies depth first. [path] is
     the chain so far, most recent first. *)
  if List.mem name path then
    let rec upto acc = function
      | [] -> acc
      | x :: rest -> if x = name then x :: acc else upto (x :: acc) rest
    in
    Some (upto [ name ] path)
  else
    match find t name with
    | None -> None
    | Some c ->
        List.fold_left
          (fun found d ->
            match found with
            | Some _ -> found
            | None -> cycle_from t (name :: path) d)
          None c.Contract.derived_from

let validate t =
  let cs = contracts t in
  let invalid c reason =
    Error.Invalid_contract { feature = Contract.name c; reason }
  in
  let per_contract (c : Contract.t) =
    let deps =
      List.concat_map
        (fun d ->
          match find t d with
          | None ->
              [ invalid c (Printf.sprintf "depends on unregistered %s" d) ]
          | Some dc -> (
              (match (dc.determinism, c.determinism) with
                | Volatile _, Deterministic ->
                    [
                      invalid c
                        (Printf.sprintf
                           "derived from volatile %s but declared deterministic"
                           d);
                    ]
                | _ -> [])
              @
              match (dc.missing, c.missing) with
              | May_be_missing, Never_missing ->
                  [
                    invalid c
                      (Printf.sprintf
                         "derived from %s, which may be missing, but declared \
                          never missing"
                         d);
                  ]
              | _ -> []))
        c.derived_from
    in
    let range =
      match c.range with
      | None -> []
      | Some (lo, hi) ->
          (if Int64.compare lo hi > 0 then
             [ invalid c (Printf.sprintf "empty range [%Ld, %Ld]" lo hi) ]
           else [])
          @
          if c.id.ty <> Value.ty_name Value.Int then
            [ invalid c "a range needs an integer feature" ]
          else []
    in
    deps @ range
  in
  let cycles =
    List.fold_left
      (fun acc (c : Contract.t) ->
        match cycle_from t [] (Contract.name c) with
        | None -> acc
        | Some cyc ->
            (* Report each cycle once, whichever member found it. *)
            let same a b =
              List.sort_uniq compare a = List.sort_uniq compare b
            in
            if
              List.exists
                (function
                  | Error.Dependency_cycle c' -> same c' cyc | _ -> false)
                acc
            then acc
            else acc @ [ Error.Dependency_cycle cyc ])
      [] cs
  in
  List.concat_map per_contract cs @ cycles

let of_list cs =
  let t, errs =
    List.fold_left
      (fun (t, errs) c ->
        match add c t with Ok t -> (t, errs) | Error e -> (t, errs @ [ e ]))
      (empty, []) cs
  in
  match errs @ validate t with [] -> Ok t | errs -> Error errs

let uses ids =
  (* First use of each name, internal features dropped. *)
  List.fold_left
    (fun acc (id : Feature.Id.t) ->
      if internal id || List.exists (Feature.Id.same_name id) acc then acc
      else acc @ [ id ])
    [] ids

let check_features t ids =
  List.concat_map
    (fun (id : Feature.Id.t) ->
      let name = Feature.Id.to_string id in
      match find t name with
      | None -> [ Error.Unregistered_feature { feature = name } ]
      | Some c when not (Feature.Id.equal c.id id) ->
          [ Error.Feature_conflict { first = c.id; second = id } ]
      | Some { determinism = Volatile reason; _ } ->
          [ Error.Volatile_feature { feature = name; reason } ]
      | Some _ -> [])
    (uses ids)

let check_policy t p = check_features t (Inspect.feature_uses p)

let check_stateful t (p : _ Stateful.t) =
  check_features t
    (Inspect.feature_uses p.decide
    @ Transition.features p.transition
    @ Transition.features p.on_event)
(* Memory and outcome features in the list are skipped by [uses]. *)

let sorted = List.sort_uniq String.compare

let partial t ids =
  sorted
    (List.filter_map
       (fun id ->
         let name = Feature.Id.to_string id in
         match find t name with
         | Some { Contract.missing = Never_missing; _ } -> None
         | Some _ | None -> Some name)
       (uses ids))

let dependencies t ids =
  let rec go seen = function
    | [] -> seen
    | n :: rest when List.mem n seen -> go seen rest
    | n :: rest ->
        let deps =
          match find t n with Some c -> c.derived_from | None -> []
        in
        go (n :: seen) (deps @ rest)
  in
  sorted (go [] (List.map Feature.Id.to_string (uses ids)))

let sources t ids =
  sorted
    (List.filter_map
       (fun n ->
         match find t n with
         | Some c when c.source <> "" -> Some c.source
         | _ -> None)
       (dependencies t ids))

let check_freshness t ~age ids =
  List.filter_map
    (fun (id : Feature.Id.t) ->
      let name = Feature.Id.to_string id in
      match find t name with
      | Some { max_age = Some max_age; _ } -> (
          match age id with
          | Some a when Int64.compare a max_age <= 0 -> None
          | a -> Some (Error.Stale_feature { feature = name; age = a; max_age })
          )
      | _ -> None)
    (uses ids)
