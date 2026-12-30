(* Symbolic memory transitions. See transition.mli and
   docs/stateful-semantics.md.

   [delta] computes, without changing anything, the writes a transition
   would make; [commit] applies them. Simultaneous composition evaluates
   every part against the same environment and unions the deltas
   (conflicts are errors). Sequential composition evaluates its second part
   against the memory as updated by the first, then overrides. *)

type ('s, 'm, 'c) env = ('s, 'm, 'c) Env.t

type ('s, 'm, 'c) t =
  | Set :
      'm Memory.register * (('s, 'm, 'c) env, int64) Expr.ctx
      -> ('s, 'm, 'c) t
  | Set_each :
      'm Memory.table * (('s, 'm, 'c) env, 'c, int64) Expr.t
      -> ('s, 'm, 'c) t
  | When : (('s, 'm, 'c) env, bool) Expr.ctx * ('s, 'm, 'c) t -> ('s, 'm, 'c) t
  | All : ('s, 'm, 'c) t list -> ('s, 'm, 'c) t
  | Seq : ('s, 'm, 'c) t * ('s, 'm, 'c) t -> ('s, 'm, 'c) t

let unchanged = All []
let set r e = Set (r, e)
let set_each t e = Set_each (t, e)
let when_ c t = When (c, t)
let all ts = All ts
let seq a b = Seq (a, b)

let rec to_string t =
  let nested t =
    match t with
    | All (_ :: _ :: _) | Seq _ -> "(" ^ to_string t ^ ")"
    | _ -> to_string t
  in
  match t with
  | Set (r, e) ->
      Printf.sprintf "%s := %s" (Memory.register_name r) (Expr.to_string e)
  | Set_each (t, e) ->
      Printf.sprintf "%s[selected] := %s" (Memory.table_name t)
        (Expr.to_string e)
  | When (c, t) -> Printf.sprintf "when %s: %s" (Expr.to_string c) (nested t)
  | All [] -> "unchanged"
  | All ts -> String.concat "; " (List.map nested ts)
  | Seq (a, b) -> nested a ^ " then " ^ nested b

let rec features = function
  | Set (_, e) -> Expr.features e
  | Set_each (_, e) -> Expr.features e
  | When (c, t) -> Expr.features c @ features t
  | All ts -> List.concat_map features ts
  | Seq (a, b) -> features a @ features b

let rec dependencies = function
  | Set (_, e) -> Expr.dependencies e
  | Set_each (_, e) -> Expr.dependencies e
  | When (c, t) -> Expr.dependencies c @ dependencies t
  | All ts -> List.concat_map dependencies ts
  | Seq (a, b) -> dependencies a @ dependencies b

let rec streams = function
  | Set (_, e) -> Expr.streams e
  | Set_each (_, e) -> Expr.streams e
  | When (c, t) -> Expr.streams c @ streams t
  | All ts -> List.concat_map streams ts
  | Seq (a, b) -> streams a @ streams b

let reads t = Env.footprint (dependencies t)

let rec write_list = function
  | Set (r, _) -> [ Memory.register_location r ]
  | Set_each (t, _) -> [ Memory.table_location t ]
  | When (_, t) -> write_list t
  | All ts -> List.concat_map write_list ts
  | Seq (a, b) -> write_list a @ write_list b

let writes t = List.sort_uniq Cell.compare_location (write_list t)
let schemas t = List.map (fun (l : Cell.location) -> l.schema) (writes t)

let rec errors = function
  | Set (r, e) ->
      let node = "set " ^ Memory.register_name r in
      Check.units ~node (Some (Memory.register_measure r)) (Expr.measure e)
      @ Check.expr ~node e
  | Set_each (t, e) ->
      let node = "set_each " ^ Memory.table_name t in
      Check.units ~node (Some (Memory.table_measure t)) (Expr.measure e)
      @ Check.expr ~node e
  | When (c, t) -> Check.expr ~node:"when" c @ errors t
  | All ts -> List.concat_map errors ts
  | Seq (a, b) -> errors a @ errors b

(* Inside this module a checked transition is the transition; the interface
   makes it abstract, so [delta] and [apply] only accept checked ones. *)
type ('s, 'm, 'c) checked = ('s, 'm, 'c) t

let check t =
  match errors t @ Check.schema_conflicts (schemas t) with
  | [] -> Ok t
  | errs -> Error errs

let transition_of t = t

(* A delta is a list of pending writes in write order, with distinct cells.
   A write is the cell it targets and how to apply it. *)
type 'm write = { cell : Cell.t; commit : 'm -> 'm }
type 'm delta = 'm write list

let empty = []
let cells d = List.map (fun w -> w.cell) d
let commit m d = List.fold_left (fun m w -> w.commit m) m d
let mem c d = List.exists (fun v -> Cell.equal v.cell c) d

let union d1 d2 =
  match List.find_opt (fun w -> mem w.cell d1) d2 with
  | Some w -> Error (Error.Conflicting_write { cell = w.cell })
  | None -> Ok (d1 @ d2)

let override d1 d2 = List.filter (fun w -> not (mem w.cell d2)) d1 @ d2
let ( let* ) = Result.bind

let rec delta env t =
  match t with
  | Set (r, e) ->
      let* v = Expr.eval_ctx env e in
      Ok
        [
          {
            cell = Memory.register_cell r;
            commit = (fun m -> Memory.set r m v);
          };
        ]
  | Set_each (tbl, e) ->
      let selected =
        match (env : _ Env.t).outcome with Some o -> o.selected | None -> []
      in
      let* writes =
        List.fold_left
          (fun acc (x : _ Candidate_set.entry) ->
            let* acc = acc in
            let* v = Expr.eval env ~id:x.id x.value e in
            Ok
              ({
                 cell = Memory.entry_cell tbl x.id;
                 commit = (fun m -> Memory.set_entry tbl m x.id v);
               }
              :: acc))
          (Ok []) selected
      in
      (* Candidate identities are distinct, so these cells are too. *)
      Ok (List.rev writes)
  | When (c, t) ->
      let* holds = Expr.eval_ctx env c in
      if holds then delta env t else Ok empty
  | All ts ->
      (* Evaluate every part first (errors in order), then union. *)
      let* ds =
        List.fold_left
          (fun acc t ->
            let* acc = acc in
            let* d = delta env t in
            Ok (d :: acc))
          (Ok []) ts
      in
      List.fold_left
        (fun acc d ->
          let* acc = acc in
          union acc d)
        (Ok empty) (List.rev ds)
  | Seq (a, b) ->
      let* da = delta env a in
      let env' = Env.with_memory env (commit (env : _ Env.t).memory da) in
      let* db = delta env' b in
      Ok (override da db)

let apply env t =
  let* d = delta env t in
  Ok (commit (env : _ Env.t).memory d)
