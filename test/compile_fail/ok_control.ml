(* expect: compiles. Positive control: proves the harness can see the library. *)
let _ =
  Policy.(
    filter Expr.(ge (field n) (int 0L))
    >>> rank [ asc (Expr.field n) ]
    >>> take 1)

let _ =
  Policy.(
    rank [ asc (Expr.field n) ]
    >>> greedy_pack ~cost:(Expr.field n) ~budget:(Expr.ctx_int 5L))

let _ =
  Policy.(
    if_
      Expr.(ge (snapshot cap_snapshot) (int 1L))
      (rank [] >>> first >>> accept)
      (reject "full"))

let _ =
  Policy.(
    partition Expr.(ge (field n) (int 0L))
    >>> fst_ >>> rank [] >>> first >>> guard Expr.true_)

(* Stateful: a register write from the snapshot or memory, and a
   per-candidate table write from a candidate feature. *)
let schema = Memory.schema "ok_control"

let reg =
  Memory.register ~schema ~name:"r" ~measure:Unitless
    ~get:(fun (m : int64) -> m)
    ~set:(fun _ v -> v)

let tbl =
  Memory.table ~schema ~name:"t" ~measure:Unitless
    ~find:(fun (_ : int64) _ -> None)
    ~set:(fun m _ _ -> m)

let _ =
  Transition.(
    all
      [
        set reg
          Expr.(
            add
              (snapshot (Env.register reg))
              (snapshot (Env.lift_snapshot cap_snapshot)));
        set_each tbl (Expr.field (Env.lift n));
      ])
