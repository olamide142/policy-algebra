type 'c entry = { id : string; value : 'c }

(* Validated collections of distinct candidates. See candidate_set.mli.

   Representation: a list in construction order. The type is abstract in the
   interface, so the only ways to get a [t] are [of_list] / [of_entries]
   (which check distinctness) and [filter] (which keeps a subsequence and
   therefore cannot introduce duplicates). That is how the invariant is
   protected without re-checking it everywhere. *)
type 'c t = 'c entry list

(* Duplicate detection. The hash table is local to this call and discarded,
   so there is no shared mutable state. The first repeated id in input order
   is reported, which makes the error deterministic. *)
let of_entries entries =
  let seen = Hashtbl.create 16 in
  let rec go = function
    | [] -> Ok entries
    | e :: rest ->
        if Hashtbl.mem seen e.id then Error (Error.Duplicate_id e.id)
        else (
          Hashtbl.add seen e.id ();
          go rest)
  in
  go entries

let of_list ~id values =
  of_entries (List.map (fun v -> { id = id v; value = v }) values)

let empty = []
let entries t = t
let ids t = List.map (fun e -> e.id) t
let length = List.length

(* Order-preserving filter that stops at the first predicate error. Kept
   entries are accumulated in reverse and reversed once at the end. *)
let filter p t =
  let rec go acc = function
    | [] -> Ok (List.rev acc)
    | e :: rest -> (
        match p e with
        | Error err -> Error err
        | Ok true -> go (e :: acc) rest
        | Ok false -> go acc rest)
  in
  go [] t
