type direction = Asc | Desc
type 'c t = 'c Candidate_set.entry list

let rec compare_keys directions a b =
  match (directions, a, b) with
  | d :: ds, x :: xs, y :: ys ->
      let c =
        match d with Asc -> Int64.compare x y | Desc -> Int64.compare y x
      in
      if c <> 0 then c else compare_keys ds xs ys
  | _ -> 0

let compare_keyed directions (ka, (ea : _ Candidate_set.entry))
    (kb, (eb : _ Candidate_set.entry)) =
  let c = compare_keys directions ka kb in
  if c <> 0 then c else String.compare ea.id eb.id

let arity_error =
  Error.Invalid_parameter
    { node = "rank"; reason = "key count does not match directions" }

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
