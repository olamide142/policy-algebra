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

  let equal a b =
    same_name a b && a.scope = b.scope && String.equal a.ty b.ty
    && Value.Measure.equal a.measure b.measure

  let to_string t = t.namespace ^ "." ^ t.name
end

type ('s, 'c, 'a) t = { id : Id.t; get : 's -> 'c -> 'a option }
type ('s, 'a) snapshot = { sid : Id.t; sget : 's -> 'a option }

let make_id ~namespace ~name ~scope ~ty ~measure =
  { Id.namespace; name; scope; ty = Value.ty_name ty; measure }

let candidate ~namespace ~name ~ty ~measure get =
  { id = make_id ~namespace ~name ~scope:Candidate ~ty ~measure; get }

let snapshot ~namespace ~name ~ty ~measure get =
  { sid = make_id ~namespace ~name ~scope:Snapshot ~ty ~measure; sget = get }

let id f = f.id
let name f = f.id.name
let measure f = f.id.measure
let get f = f.get
let snapshot_id s = s.sid
let snapshot_name s = s.sid.name
let snapshot_measure s = s.sid.measure
let get_snapshot s = s.sget
