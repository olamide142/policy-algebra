(* Ordered selections: a prefix of a ranking. See selection.mli. A selection
   can only be built from a ranking ([take]) or by a top-1 scan ([best]), so
   it inherits the ranking's distinctness and order. *)
type 'c t = 'c Candidate_set.entry list

let take k ranked =
  if k < 0 then
    Error
      (Error.Invalid_parameter
         {
           node = "take";
           reason = Printf.sprintf "count must be nonnegative, got %d" k;
         })
  (* The first k elements, or all of them if there are fewer than k. *)
    else Ok (List.filteri (fun i _ -> i < k) (Ranked.entries ranked))

let best ~directions ~keys set =
  Result.map Option.to_list (Ranked.best ~directions ~keys set)

let entries t = t
let ids t = List.map (fun (e : _ Candidate_set.entry) -> e.id) t
let length = List.length
