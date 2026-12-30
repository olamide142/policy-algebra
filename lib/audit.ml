(* Run-time auditing. See audit.mli. *)

type log = { mutable found : Error.t list (* newest first *) }

let create () = { found = [] }
let clear log = log.found <- []
let violations log = List.rev log.found

let record log e =
  if not (List.exists (Error.equal e) log.found) then
    log.found <- e :: log.found

let range_errors : type a.
    a Value.ty -> (int64 * int64) option -> a -> string option =
 fun ty range v ->
  match (ty, range) with
  | Value.Int, Some (lo, hi)
    when Int64.compare v lo < 0 || Int64.compare v hi > 0 ->
      Some (Printf.sprintf "value %Ld outside [%Ld, %Ld]" v lo hi)
  | _ -> None

(* Check one pair of answers against the contract. *)
let audit_read log reg ~name ~ty ~candidate first second =
  let violate reason =
    record log (Error.Contract_violation { feature = name; candidate; reason })
  in
  if first <> second then violate "two reads of the same input differed";
  let contract = Registry.find reg name in
  (match (first, contract) with
  | None, Some { Contract.missing = Never_missing; _ } ->
      violate "missing, but declared never missing"
  | Some v, Some c -> Option.iter violate (range_errors ty c.range v)
  | _ -> ());
  first

let candidate log reg ?id k =
  let name = Feature.Id.to_string (Feature.id k) and ty = Feature.ty k in
  Feature.instrument
    (fun get s c ->
      let first = get s c in
      let second = get s c in
      audit_read log reg ~name ~ty
        ~candidate:(Option.map (fun f -> f c) id)
        first second)
    k

let snapshot log reg k =
  let name = Feature.Id.to_string (Feature.snapshot_id k)
  and ty = Feature.snapshot_ty k in
  Feature.instrument_snapshot
    (fun get s ->
      let first = get s in
      let second = get s in
      audit_read log reg ~name ~ty ~candidate:None first second)
    k

(* A cell, uniformly: its name, how to read it (as an option, so absent
   table entries compare too) and how to write it. *)
type 'm cell = {
  cname : string;
  read : 'm -> int64 option;
  write : 'm -> int64 -> 'm;
}

let lenses ~registers ~tables m v w =
  let cells =
    List.map
      (fun r ->
        {
          cname = "memory." ^ Memory.register_name r;
          read = (fun m -> Some (Memory.get r m));
          write = Memory.set r;
        })
      registers
    @ List.concat_map
        (fun (t, keys) ->
          List.map
            (fun k ->
              {
                cname = Printf.sprintf "memory.%s[%s]" (Memory.table_name t) k;
                read = (fun m -> Memory.find t m k);
                write = (fun m x -> Memory.set_entry t m k x);
              })
            keys)
        tables
  in
  let violation c reason =
    Error.Contract_violation { feature = c.cname; candidate = None; reason }
  in
  List.concat_map
    (fun c ->
      let mv = c.write m v in
      let read_write =
        if c.read mv = Some v then []
        else
          [
            violation c (Printf.sprintf "wrote %Ld, read back something else" v);
          ]
      in
      let independent =
        List.filter_map
          (fun c' ->
            if c'.cname <> c.cname && c'.read mv <> c'.read m then
              Some
                (violation c (Printf.sprintf "writing it changed %s" c'.cname))
            else None)
          cells
      in
      let last_wins =
        let twice = c.write mv w and once = c.write m w in
        if List.for_all (fun c' -> c'.read twice = c'.read once) cells then []
        else
          [
            violation c "writing twice differs from writing the last value once";
          ]
      in
      read_write @ independent @ last_wins)
    cells
