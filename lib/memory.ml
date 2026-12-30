(* Declared cells of policy-local memory. See memory.mli. Like features, a
   cell is metadata plus accessor closures; the closures are never compared
   or printed. A schema is a generative Cell.schema plus the names declared
   in it so far, which is how duplicate declarations are refused. *)

type 'm schema = { id : Cell.schema; mutable declared : string list }

type 'm register = {
  loc : Cell.location;
  measure : Value.Measure.t;
  get : 'm -> int64;
  set : 'm -> int64 -> 'm;
}

type 'm table = {
  tloc : Cell.location;
  tmeasure : Value.Measure.t;
  find : 'm -> string -> int64 option;
  tset : 'm -> string -> int64 -> 'm;
}

(* A schema name may not contain '.', so that "schema.name" (the name of a
   memory feature) determines the schema and the declaration. *)
let schema name =
  if name = "" || String.contains name '.' then
    invalid_arg
      (Printf.sprintf "Memory.schema: %S is empty or contains '.'" name);
  { id = Cell.fresh_schema name; declared = [] }

let schema_id s = s.id

let declare s kind name =
  if List.mem name s.declared then
    invalid_arg
      (Printf.sprintf "Memory: schema %s already declares %s" s.id.name name);
  s.declared <- name :: s.declared;
  Cell.location s.id kind name

let register ~schema ~name ~measure ~get ~set =
  { loc = declare schema Cell.Register name; measure; get; set }

let table ~schema ~name ~measure ~find ~set =
  {
    tloc = declare schema Cell.Table name;
    tmeasure = measure;
    find;
    tset = set;
  }

let register_location r = r.loc
let register_cell r = Cell.register r.loc
let register_name r = r.loc.name
let register_measure r = r.measure
let get r = r.get
let set r = r.set
let table_location t = t.tloc
let entry_cell t key = Cell.entry t.tloc key
let table_name t = t.tloc.name
let table_measure t = t.tmeasure
let find t = t.find
let set_entry t = t.tset
