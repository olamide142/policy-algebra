(* Multi-resource greedy packing. See packing.mli.

   The state is the vector of remaining budgets, in resource order. Loop
   invariant: 0 <= remaining_r <= budget_r for every r. A candidate is
   accepted only when 0 <= c_r <= remaining_r for every r, so no subtraction
   can go negative or overflow. *)

type decision =
  | Selected of { costs : int64 list }
  | Skipped of { costs : int64 list; blocking : string list }

type resource = {
  name : string;
  budget : int64;
  used : int64;
  remaining : int64;
}

type 'c t = {
  names : string list;
  budgets : int64 list;
  remaining : int64 list;
  selected : 'c Candidate_set.entry list;
  decisions : (string * decision) list;
}

let invalid reason = Error (Error.Invalid_parameter { node = "pack"; reason })

let pack ~budgets ~costs ranked =
  let names = List.map fst budgets and bs = List.map snd budgets in
  if names = [] then invalid "at least one resource is required"
  else if List.length (List.sort_uniq String.compare names) <> List.length names
  then invalid "resource names must be distinct"
  else
    match List.find_opt (fun b -> Int64.compare b 0L < 0) bs with
    | Some b -> Error (Error.Negative_budget b)
    | None ->
        let k = List.length names in
        let rec go remaining selected decisions = function
          | [] ->
              Ok
                {
                  names;
                  budgets = bs;
                  remaining;
                  selected = List.rev selected;
                  decisions = List.rev decisions;
                }
          | (e : _ Candidate_set.entry) :: rest -> (
              match costs e with
              | Error err -> Error err
              | Ok cs when List.length cs <> k ->
                  invalid
                    (Printf.sprintf "%d costs for %d resources (candidate %s)"
                       (List.length cs) k e.id)
              | Ok cs -> (
                  match List.find_opt (fun c -> Int64.compare c 0L < 0) cs with
                  | Some c ->
                      Error (Error.Negative_cost { candidate = e.id; cost = c })
                  | None -> (
                      let blocking =
                        List.concat
                          (List.map2
                             (fun (n, c) r ->
                               if Int64.compare c r > 0 then [ n ] else [])
                             (List.combine names cs) remaining)
                      in
                      match blocking with
                      | [] ->
                          go
                            (List.map2 Int64.sub remaining cs)
                            (e :: selected)
                            ((e.id, Selected { costs = cs }) :: decisions)
                            rest
                      | _ ->
                          go remaining selected
                            ((e.id, Skipped { costs = cs; blocking })
                            :: decisions)
                            rest)))
        in
        go bs [] [] (Ranked.entries ranked)

let resources t =
  List.map2
    (fun (name, budget) remaining ->
      { name; budget; remaining; used = Int64.sub budget remaining })
    (List.combine t.names t.budgets)
    t.remaining

let selected t = t.selected
let ids t = List.map (fun (e : _ Candidate_set.entry) -> e.id) t.selected
let decisions t = t.decisions

(* Independent re-check: replay the decisions against the budgets with
   checked arithmetic. Each selected candidate must fit what remained, each
   skipped one must be blocked exactly by the resources it lists, and the
   final remainder must be what was stored. *)
let verify t =
  let nonneg x = Int64.compare x 0L >= 0 in
  let k = List.length t.names in
  let replay =
    List.fold_left
      (fun acc (_, d) ->
        Option.bind acc (fun rem ->
            match d with
            | Selected { costs } ->
                if
                  List.length costs = k
                  && List.for_all2
                       (fun c r -> nonneg c && Int64.compare c r <= 0)
                       costs rem
                then Some (List.map2 Int64.sub rem costs)
                else None
            | Skipped { costs; blocking } ->
                if List.length costs <> k || not (List.for_all nonneg costs)
                then None
                else
                  let actual =
                    List.concat
                      (List.map2
                         (fun (n, c) r ->
                           if Int64.compare c r > 0 then [ n ] else [])
                         (List.combine t.names costs)
                         rem)
                  in
                  if actual <> [] && actual = blocking then Some rem else None))
      (Some t.budgets) t.decisions
  in
  let ids = ids t in
  let logged =
    List.filter_map
      (function id, Selected _ -> Some id | _, Skipped _ -> None)
      t.decisions
  in
  List.for_all nonneg t.budgets
  && replay = Some t.remaining
  && List.equal String.equal ids logged
  && List.length (List.sort_uniq String.compare ids) = List.length ids
