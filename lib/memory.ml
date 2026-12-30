(* Declared memory cells. See memory.mli. Like features, a cell is metadata
   plus accessor closures; the closures are never compared or printed. *)

type 'm register = {
  name : string;
  measure : Value.Measure.t;
  get : 'm -> int64;
  set : 'm -> int64 -> 'm;
}

type 'm table = {
  tname : string;
  tmeasure : Value.Measure.t;
  find : 'm -> string -> int64 option;
  tset : 'm -> string -> int64 -> 'm;
}

let register ~name ~measure ~get ~set = { name; measure; get; set }

let table ~name ~measure ~find ~set =
  { tname = name; tmeasure = measure; find; tset = set }

let register_name r = r.name
let register_measure r = r.measure
let get r = r.get
let set r = r.set
let table_name t = t.tname
let table_measure t = t.tmeasure
let find t = t.find
let set_entry t = t.tset
