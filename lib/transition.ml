(* Symbolic memory transitions. See transition.mli.

   [apply] works in two phases. First it evaluates every right-hand side
   that applies, against the pre-step environment, producing a list of
   pending writes. Only then are the writes applied to the memory. This is
   what makes the semantics simultaneous: no right-hand side can observe
   another's write. *)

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

let unchanged = All []
let set r e = Set (r, e)
let set_each t e = Set_each (t, e)
let when_ c t = When (c, t)
let all ts = All ts

let rec to_string = function
  | Set (r, e) ->
      Printf.sprintf "%s := %s" (Memory.register_name r) (Expr.to_string e)
  | Set_each (t, e) ->
      Printf.sprintf "%s[selected] := %s" (Memory.table_name t)
        (Expr.to_string e)
  | When (c, t) -> Printf.sprintf "when %s: %s" (Expr.to_string c) (to_string t)
  | All [] -> "unchanged"
  | All ts -> String.concat "; " (List.map to_string ts)

let rec features = function
  | Set (_, e) -> Expr.features e
  | Set_each (_, e) -> Expr.features e
  | When (c, t) -> Expr.features c @ features t
  | All ts -> List.concat_map features ts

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

(* A pending write: the cell it targets (for conflict detection) and how to
   apply it. *)
type 'm write = { cell : string; commit : 'm -> 'm }

let ( let* ) = Result.bind

let rec collect env acc t =
  match t with
  | Set (r, e) ->
      let* v = Expr.eval_ctx env e in
      Ok
        ({ cell = Memory.register_name r; commit = (fun m -> Memory.set r m v) }
        :: acc)
  | Set_each (tbl, e) ->
      let selected =
        match (env : _ Env.t).outcome with Some o -> o.selected | None -> []
      in
      List.fold_left
        (fun acc (x : _ Candidate_set.entry) ->
          let* acc = acc in
          let* v = Expr.eval env ~id:x.id x.value e in
          Ok
            ({
               cell = Printf.sprintf "%s[%s]" (Memory.table_name tbl) x.id;
               commit = (fun m -> Memory.set_entry tbl m x.id v);
             }
            :: acc))
        (Ok acc) selected
  | When (c, t) ->
      let* holds = Expr.eval_ctx env c in
      if holds then collect env acc t else Ok acc
  | All ts ->
      List.fold_left
        (fun acc t ->
          let* acc = acc in
          collect env acc t)
        (Ok acc) ts

let apply env t =
  let* writes = collect env [] t in
  let writes = List.rev writes in
  let rec first_duplicate seen = function
    | [] -> None
    | w :: rest ->
        if List.mem w.cell seen then Some w.cell
        else first_duplicate (w.cell :: seen) rest
  in
  match first_duplicate [] writes with
  | Some cell -> Error (Error.Conflicting_write { cell })
  | None ->
      Ok (List.fold_left (fun m w -> w.commit m) (env : _ Env.t).memory writes)
