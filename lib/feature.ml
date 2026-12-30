(* Typed feature keys. See feature.mli.

   A feature is metadata ([Id.t]) plus a getter closure. The closure is kept
   out of [Id.t] on purpose: identity, equality and printing use only the
   metadata, so a policy can later be serialized or compared without
   comparing functions. *)

type scope = Candidate | Snapshot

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
  get : 's -> 'c -> 'a option;
}

type ('s, 'a) snapshot = {
  sid : Id.t;
  sty : 'a Value.ty;
  sget : 's -> 'a option;
}

let make_id ~namespace ~name ~scope ~ty ~measure =
  { Id.namespace; name; scope; ty = Value.ty_name ty; measure }

let candidate ~namespace ~name ~ty ~measure get =
  { id = make_id ~namespace ~name ~scope:Candidate ~ty ~measure; ty; get }

let snapshot ~namespace ~name ~ty ~measure get =
  {
    sid = make_id ~namespace ~name ~scope:Snapshot ~ty ~measure;
    sty = ty;
    sget = get;
  }

let contramap f k = { id = k.id; ty = k.ty; get = (fun t c -> k.get (f t) c) }

let contramap_snapshot f k =
  { sid = k.sid; sty = k.sty; sget = (fun t -> k.sget (f t)) }

(* Same identity, wrapped getter: used by Audit only. *)
let instrument f k = { k with get = f k.get }
let instrument_snapshot f k = { k with sget = f k.sget }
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
