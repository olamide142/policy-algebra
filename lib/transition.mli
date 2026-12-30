(** Symbolic memory transitions and their delta semantics
    ([docs/stateful-semantics.md], ADR 0012).

    A transition computes a {e delta}: a finite map from memory cells to new
    values. A cell ({!Cell.t}) is a register, or one entry of a table,
    identified structurally by schema, kind, name and key (ADR 0016). The delta
    is computed from the environment (snapshot, memory, outcome) without
    changing anything. {!apply} then commits it to the memory.

    - [set r e] writes [r]; [set_each t e] writes [t[x]] for every selected
      candidate [x]; [when_ c t] is [t] if [c] holds, otherwise nothing.
    - {b Simultaneous} [all [t1; ...; tn]]: every [ti] reads the same memory;
      the deltas are combined by disjoint union, and a cell written by two of
      them is {!Error.Conflicting_write}. Only writes that happen count, so
      exclusive [when_] branches may share a cell.
    - {b Sequential} [seq t1 t2]: [t2] reads the memory as updated by [t1]'s
      delta; where both write a cell, [t2]'s write wins.

    Right-hand sides are evaluated left to right; the first error stops the
    transition and no write is applied (atomicity). In [all], evaluation errors
    are reported before conflicts.

    Memory accessors are assumed to be lawful lenses: reading a cell returns the
    last value written to it, and writing one cell leaves the others unchanged
    ({!Memory}). *)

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
  | Seq : ('s, 'm, 'c) t * ('s, 'm, 'c) t -> ('s, 'm, 'c) t

val unchanged : ('s, 'm, 'c) t
(** [all []]: the empty delta. *)

val set :
  'm Memory.register -> (('s, 'm, 'c) env, int64) Expr.ctx -> ('s, 'm, 'c) t
(** [set r e]: [r := e], with [e] a context expression. *)

val set_each :
  'm Memory.table -> (('s, 'm, 'c) env, 'c, int64) Expr.t -> ('s, 'm, 'c) t
(** [set_each t e]: for every selected candidate [x], [t[x] := e(x)]. *)

val when_ :
  (('s, 'm, 'c) env, bool) Expr.ctx -> ('s, 'm, 'c) t -> ('s, 'm, 'c) t

val all : ('s, 'm, 'c) t list -> ('s, 'm, 'c) t
(** Simultaneous composition. *)

val seq : ('s, 'm, 'c) t -> ('s, 'm, 'c) t -> ('s, 'm, 'c) t
(** Sequential composition. *)

val to_string : ('s, 'm, 'c) t -> string
(** Simultaneous parts are joined by ["; "], sequential ones by [" then "], with
    parentheses around nested compositions. *)

val features : ('s, 'm, 'c) t -> Feature.Id.t list
val dependencies : ('s, 'm, 'c) t -> (Feature.Id.t * Feature.dependency) list
val streams : ('s, 'm, 'c) t -> string list

(** {1 Static read and write sets}

    Over-approximations at location granularity: a table counts as one location.
    They are what the composition laws' side conditions use (sufficient, not
    necessary). *)

val reads : ('s, 'm, 'c) t -> Cell.footprint
(** Memory locations any right-hand side or condition may read
    ({!Env.footprint}): [Unbounded] if it reads a feature with unknown
    dependencies. *)

val writes : ('s, 'm, 'c) t -> Cell.location list
(** Locations it may write. Sorted, unique. Always known: only declared cells
    can be written. *)

val schemas : ('s, 'm, 'c) t -> Cell.schema list
(** Schemas of the locations it writes. *)

val errors : ('s, 'm, 'c) t -> Error.t list
(** Static checks: each right-hand side's unit must match its cell's unit (a
    literal adopts it), and expressions must pass {!Check.expr}. *)

(** {1 Checked transitions}

    Evaluation requires a checked transition (ADR 0015). *)

type ('s, 'm, 'c) checked

val check : ('s, 'm, 'c) t -> (('s, 'm, 'c) checked, Error.t list) result
(** {!errors}, plus {!Error.Schema_conflict} for two distinct schemas with one
    name. *)

val transition_of : ('s, 'm, 'c) checked -> ('s, 'm, 'c) t

(** {1 Deltas} *)

type 'm delta
(** A finite map from cells to pending writes, in write order. *)

val empty : 'm delta

val delta :
  ('s, 'm, 'c) env -> ('s, 'm, 'c) checked -> ('m delta, Error.t) result
(** The delta of a transition. The environment must carry an outcome. *)

val union : 'm delta -> 'm delta -> ('m delta, Error.t) result
(** Disjoint union ([⊎]): {!Error.Conflicting_write} on the first cell of the
    second delta that the first also writes. Cells are compared with
    {!Cell.equal}. *)

val override : 'm delta -> 'm delta -> 'm delta
(** [override d1 d2] ([d1 ▷ d2]): both deltas' writes, [d2]'s winning where both
    write a cell. *)

val commit : 'm -> 'm delta -> 'm
(** [m ⊕ d]: apply the writes. *)

val cells : 'm delta -> Cell.t list
(** The cells written, in write order. *)

val apply : ('s, 'm, 'c) env -> ('s, 'm, 'c) checked -> ('m, Error.t) result
(** [commit memory (delta env t)]. *)
