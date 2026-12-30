type direction = Asc | Desc

(* Totally ordered collections. See ranked.mli.

   A ranking is stored as its entries in rank order. The evaluated key values
   are used only while sorting and are not kept. *)
type 'c t = 'c Candidate_set.entry list

(* Lexicographic comparison of two key vectors. Descending order swaps the
   arguments of Value.Q.compare instead of negating either the values or the
   result: negating Int64.min_int overflows, which would silently invert the
   order of extreme values (a mutation test covers this). Vectors of unequal
   length cannot reach here, because [rank] and [best] check arity first. *)
let rec compare_keys directions a b =
  match (directions, a, b) with
  | d :: ds, x :: xs, y :: ys ->
      let c =
        match d with Asc -> Value.Q.compare x y | Desc -> Value.Q.compare y x
      in
      if c <> 0 then c else compare_keys ds xs ys
  | _ -> 0

(* Keys first, then candidate id. Ids are distinct within a set, so this is a
   strict total order: two different candidates never compare equal. That is
   what makes rankings deterministic and independent of input order, and why
   [rank] and [best] always agree on the winner. *)
let compare_keyed directions (ka, (ea : _ Candidate_set.entry))
    (kb, (eb : _ Candidate_set.entry)) =
  let c = compare_keys directions ka kb in
  if c <> 0 then c else String.compare ea.id eb.id

let arity_error =
  Error.Invalid_parameter
    { node = "rank"; reason = "key count does not match directions" }

(* Two phases. First evaluate every candidate's keys once, in set order,
   stopping at the first error. Then sort the cached keys. Separating them
   means the comparator never calls a feature getter: keys are read exactly
   once per candidate, and errors are reported in a predictable order rather
   than in whatever order the sorting algorithm compares elements. *)
let rank ~directions ~keys set =
  let arity = List.length directions in
  let rec collect acc = function
    | [] -> Ok (List.rev acc)
    | (e : _ Candidate_set.entry) :: rest -> (
        match keys e with
        | Error err -> Error err
        | Ok k when List.length k <> arity -> Error arity_error
        | Ok k -> collect ((k, e) :: acc) rest)
  in
  match collect [] (Candidate_set.entries set) with
  | Error err -> Error err
  | Ok keyed ->
      Ok (List.map snd (List.stable_sort (compare_keyed directions) keyed))

(* The least element under [compare_keyed], in one pass with constant extra
   space. Keys are evaluated in the same order as [rank] (each candidate once,
   in set order), so for every input [best] and [rank] then [take 1] produce
   the same selection or the same first error. The incumbent is kept when it
   compares <= the new candidate; with a strict total order that means
   strictly less. *)
let best ~directions ~keys set =
  let arity = List.length directions in
  let rec scan current = function
    | [] -> Ok (Option.map snd current)
    | (e : _ Candidate_set.entry) :: rest -> (
        match keys e with
        | Error err -> Error err
        | Ok k when List.length k <> arity -> Error arity_error
        | Ok k -> (
            match current with
            | Some c when compare_keyed directions c (k, e) <= 0 ->
                scan current rest
            | _ -> scan (Some (k, e)) rest))
  in
  scan None (Candidate_set.entries set)

let entries t = t
let ids t = List.map (fun (e : _ Candidate_set.entry) -> e.id) t
let length = List.length
