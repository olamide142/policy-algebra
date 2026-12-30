(* Typed feature keys. See feature.mli.

   A feature is metadata ([Id.t]) plus a getter closure. The closure is kept
   out of [Id.t] on purpose: identity, equality and printing use only the
   metadata, so a policy can later be serialized or compared without
   comparing functions. *)

type scope = Candidate | Snapshot
type purity = Pure | Unknown_effects
type outcome_field = Selected_count | Accepted | Output | Was_selected

type reads =
  | Anything
  | Domain
  | Memory of Cell.location
  | Outcome of outcome_field

type dependency = { purity : purity; reads : reads }

(* The conservative class of an arbitrary getter: it may have effects and
   may read anything reachable from its context. *)
let unknown = { purity = Unknown_effects; reads = Anything }

module Id = struct
  type t = {
    namespace : string;
    name : string;
    scope : scope;
    ty : string;
    measure : Value.Measure.t;
  }

  let same_name a b =
    String.equal a.namespace b.namespace && String.equal a.name b.name

  (* Full equality: same name and same declared scope, type and unit. [Check]
     reports a conflict when two uses share a name but differ here. *)
  let equal a b =
    same_name a b && a.scope = b.scope && String.equal a.ty b.ty
    && Value.Measure.equal a.measure b.measure

  let to_string t = t.namespace ^ "." ^ t.name
end

(* The value type ['a] appears only in the getter's result. The getter returns
   [None] for a missing value; the evaluator turns that into an error. *)
type ('s, 'c, 'a) t = {
  id : Id.t;
  ty : 'a Value.ty;
  dep : dependency;
  get : 's -> 'c -> 'a option;
}

type ('s, 'a) snapshot = {
  sid : Id.t;
  sty : 'a Value.ty;
  sdep : dependency;
  sget : 's -> 'a option;
}

let make_id ~namespace ~name ~scope ~ty ~measure =
  { Id.namespace; name; scope; ty = Value.ty_name ty; measure }

let declared purity = { purity; reads = Anything }

let candidate ?(purity = Unknown_effects) ~namespace ~name ~ty ~measure get =
  {
    id = make_id ~namespace ~name ~scope:Candidate ~ty ~measure;
    ty;
    dep = declared purity;
    get;
  }

let snapshot ?(purity = Unknown_effects) ~namespace ~name ~ty ~measure get =
  {
    sid = make_id ~namespace ~name ~scope:Snapshot ~ty ~measure;
    sty = ty;
    sdep = declared purity;
    sget = get;
  }

(* [f] is arbitrary code: the result may read anything of the new context
   and may have effects. *)
let contramap f k =
  { id = k.id; ty = k.ty; dep = unknown; get = (fun t c -> k.get (f t) c) }

let contramap_snapshot f k =
  { sid = k.sid; sty = k.sty; sdep = unknown; sget = (fun t -> k.sget (f t)) }

let dependency k = k.dep
let snapshot_dependency k = k.sdep

module Unsafe = struct
  let classify dep k = { k with dep }
  let classify_snapshot dep k = { k with sdep = dep }
end

(* An instrumented getter may have effects (Audit's log), so the result is
   classified as such; the identity and what it reads are unchanged. *)
let instrument f k =
  { k with get = f k.get; dep = { k.dep with purity = Unknown_effects } }

let instrument_snapshot f k =
  { k with sget = f k.sget; sdep = { k.sdep with purity = Unknown_effects } }

let ty k = k.ty
let snapshot_ty k = k.sty
let id f = f.id
let name f = f.id.name
let measure f = f.id.measure
let get f = f.get
let snapshot_id s = s.sid
let snapshot_name s = s.sid.name
let snapshot_measure s = s.sid.measure
let get_snapshot s = s.sget
