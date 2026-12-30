(** Symbolic memory transitions.

    A transition computes a stateful policy's next memory from the environment
    {e after} the decision: snapshot, pre-step memory and outcome.

    {b Simultaneous semantics.} Every right-hand side is evaluated against the
    pre-step memory; then all writes are applied. The order of transitions
    inside {!all} therefore does not matter. Writing the same cell twice in one
    step is {!Error.Conflicting_write}; only writes that actually happen count,
    so exclusive {!when_} branches may target the same cell.

    Errors evaluating a right-hand side stop the step; no write is applied. *)

type ('s, 'm, 'c) env = ('s, 'm, 'c) Env.t

type ('s, 'm, 'c) t = private
  | Set :
      'm Memory.register * (('s, 'm, 'c) env, int64) Expr.ctx
      -> ('s, 'm, 'c) t
  | Set_each :
      'm Memory.table * (('s, 'm, 'c) env, 'c, int64) Expr.t
      -> ('s, 'm, 'c) t
  | When : (('s, 'm, 'c) env, bool) Expr.ctx * ('s, 'm, 'c) t -> ('s, 'm, 'c) t
  | All : ('s, 'm, 'c) t list -> ('s, 'm, 'c) t

val unchanged : ('s, 'm, 'c) t
(** [all []]: memory is left as it was. *)

val set :
  'm Memory.register -> (('s, 'm, 'c) env, int64) Expr.ctx -> ('s, 'm, 'c) t
(** [set r e]: [r := e], with [e] a context expression. *)

val set_each :
  'm Memory.table -> (('s, 'm, 'c) env, 'c, int64) Expr.t -> ('s, 'm, 'c) t
(** [set_each t e]: for every selected candidate [x], [t[x] := e(x)]. *)

val when_ :
  (('s, 'm, 'c) env, bool) Expr.ctx -> ('s, 'm, 'c) t -> ('s, 'm, 'c) t

val all : ('s, 'm, 'c) t list -> ('s, 'm, 'c) t
val to_string : ('s, 'm, 'c) t -> string
val features : ('s, 'm, 'c) t -> Feature.Id.t list

val errors : ('s, 'm, 'c) t -> Error.t list
(** Static checks: each right-hand side's unit must match its cell's unit (a
    literal adopts it), and expressions must pass {!Check.expr}. *)

val apply : ('s, 'm, 'c) env -> ('s, 'm, 'c) t -> ('m, Error.t) result
(** The next memory. The environment must carry an outcome. *)
