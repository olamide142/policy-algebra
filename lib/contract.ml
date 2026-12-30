(* Feature contracts. See contract.mli. A contract is plain data keyed by
   the feature's identity; it holds no getter. *)

type missing = Never_missing | May_be_missing
type determinism = Deterministic | Volatile of string

type t = {
  id : Feature.Id.t;
  description : string;
  source : string;
  missing : missing;
  determinism : determinism;
  max_age : int64 option;
  range : (int64 * int64) option;
  derived_from : string list;
}

let make ?(description = "") ?(source = "") ?(missing = May_be_missing)
    ?(determinism = Deterministic) ?max_age ?range ?(derived_from = []) id =
  {
    id;
    description;
    source;
    missing;
    determinism;
    max_age;
    range;
    derived_from;
  }

let candidate ?description ?source ?missing ?determinism ?max_age ?range
    ?derived_from k =
  make ?description ?source ?missing ?determinism ?max_age ?range ?derived_from
    (Feature.id k)

let snapshot ?description ?source ?missing ?determinism ?max_age ?range
    ?derived_from k =
  make ?description ?source ?missing ?determinism ?max_age ?range ?derived_from
    (Feature.snapshot_id k)

let name c = Feature.Id.to_string c.id

let to_string c =
  let parts =
    [
      Some
        (Printf.sprintf "%s : %s [%s]" (name c) c.id.ty
           (Value.Measure.to_string c.id.measure));
      (match c.missing with
      | Never_missing -> Some "never missing"
      | May_be_missing -> Some "may be missing");
      (match c.determinism with
      | Deterministic -> None
      | Volatile r -> Some ("volatile: " ^ r));
      (if c.source = "" then None else Some ("from " ^ c.source));
      Option.map (Printf.sprintf "max age %Ld") c.max_age;
      Option.map
        (fun (lo, hi) -> Printf.sprintf "range [%Ld, %Ld]" lo hi)
        c.range;
      (match c.derived_from with
      | [] -> None
      | ds -> Some ("derived from " ^ String.concat ", " ds));
    ]
  in
  String.concat "; " (List.filter_map Fun.id parts)
