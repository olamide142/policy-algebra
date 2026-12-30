(* Structured memory identities. See cell.mli.

   Schemas are generative: a counter gives each one a unique id within the
   process. Identity is (uid, kind, name[, key]); the schema's name is only
   for printing. *)

type schema = { uid : int; name : string }
type kind = Register | Table
type location = { schema : schema; kind : kind; name : string }
type t = Register_cell of location | Entry of location * string

let counter = ref 0

let fresh_schema name =
  incr counter;
  { uid = !counter; name }

let location schema kind name = { schema; kind; name }
let register l = Register_cell l
let entry l key = Entry (l, key)
let location_of = function Register_cell l | Entry (l, _) -> l
let equal_schema a b = a.uid = b.uid
let kind_rank = function Register -> 0 | Table -> 1

let compare_location a b =
  match Int.compare a.schema.uid b.schema.uid with
  | 0 -> (
      match Int.compare (kind_rank a.kind) (kind_rank b.kind) with
      | 0 -> String.compare a.name b.name
      | c -> c)
  | c -> c

let equal_location a b = compare_location a b = 0

let compare a b =
  match (a, b) with
  | Register_cell x, Register_cell y -> compare_location x y
  | Register_cell _, Entry _ -> -1
  | Entry _, Register_cell _ -> 1
  | Entry (x, k), Entry (y, k') -> (
      match compare_location x y with 0 -> String.compare k k' | c -> c)

let equal a b = compare a b = 0

let location_to_string l =
  l.schema.name ^ "." ^ l.name
  ^ match l.kind with Register -> "" | Table -> "[]"

let to_string = function
  | Register_cell l -> l.schema.name ^ "." ^ l.name
  | Entry (l, k) -> Printf.sprintf "%s.%s[%s]" l.schema.name l.name k

type footprint = Within of location list | Unbounded

let empty = Within []
let within ls = Within (List.sort_uniq compare_location ls)

let union a b =
  match (a, b) with Within x, Within y -> within (x @ y) | _ -> Unbounded

let disjoint a b =
  match (a, b) with
  | Within x, Within y ->
      List.for_all (fun l -> not (List.exists (equal_location l) y)) x
  | _ -> false

let footprint_to_string = function
  | Unbounded -> "unbounded"
  | Within ls -> "{" ^ String.concat ", " (List.map location_to_string ls) ^ "}"
