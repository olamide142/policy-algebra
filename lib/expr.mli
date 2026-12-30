(** Typed expressions.

    [('s, 'c, 'a) t] evaluates to an ['a] for snapshot ['s] and candidate ['c].
    [('s, 'a) ctx] is a {e context expression}: it reads the snapshot only, so a
    quantity such as a shared budget cannot depend on a candidate.

    The value type ['a] is checked by OCaml. Units are checked by {!Check}: the
    two operands of a comparison must have equal declared units. An integer
    literal has no unit of its own and adopts the unit of whatever it is
    compared with.

    Evaluation order: left operand before right; [and_] and [or_] short-circuit,
    so [and_ false_ e] never evaluates [e] and never reports its errors. The
    types are [private]: inspect them by pattern matching, build them with the
    functions below. *)

type cmp = Lt | Le | Eq | Ge | Gt

type ('s, 'a) ctx = private
  | Ctx_int : int64 -> ('s, int64) ctx
  | Ctx_field : ('s, 'a) Feature.snapshot -> ('s, 'a) ctx

type ('s, 'c, 'a) t = private
  | Int : int64 -> ('s, 'c, int64) t
  | Bool : bool -> ('s, 'c, bool) t
  | Field : ('s, 'c, 'a) Feature.t -> ('s, 'c, 'a) t
  | Ctx : ('s, 'a) ctx -> ('s, 'c, 'a) t
  | Cmp : cmp * ('s, 'c, int64) t * ('s, 'c, int64) t -> ('s, 'c, bool) t
  | And : ('s, 'c, bool) t * ('s, 'c, bool) t -> ('s, 'c, bool) t
  | Or : ('s, 'c, bool) t * ('s, 'c, bool) t -> ('s, 'c, bool) t
  | Not : ('s, 'c, bool) t -> ('s, 'c, bool) t

(** {1 Context expressions} *)

val ctx_int : int64 -> ('s, int64) ctx
val ctx_field : ('s, 'a) Feature.snapshot -> ('s, 'a) ctx

(** {1 Candidate expressions} *)

val int : int64 -> ('s, 'c, int64) t
val bool : bool -> ('s, 'c, bool) t
val true_ : ('s, 'c, bool) t
val false_ : ('s, 'c, bool) t
val field : ('s, 'c, 'a) Feature.t -> ('s, 'c, 'a) t
val ctx : ('s, 'a) ctx -> ('s, 'c, 'a) t

val snapshot : ('s, 'a) Feature.snapshot -> ('s, 'c, 'a) t
(** [snapshot f] is [ctx (ctx_field f)]. *)

val cmp : cmp -> ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t
val lt : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t
val le : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t
val eq : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t
val ge : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t
val gt : ('s, 'c, int64) t -> ('s, 'c, int64) t -> ('s, 'c, bool) t

val in_range :
  lo:('s, 'c, int64) t ->
  hi:('s, 'c, int64) t ->
  ('s, 'c, int64) t ->
  ('s, 'c, bool) t
(** [in_range ~lo ~hi x] is [and_ (le lo x) (le x hi)]. *)

val and_ : ('s, 'c, bool) t -> ('s, 'c, bool) t -> ('s, 'c, bool) t
val or_ : ('s, 'c, bool) t -> ('s, 'c, bool) t -> ('s, 'c, bool) t
val not_ : ('s, 'c, bool) t -> ('s, 'c, bool) t

(** {1 Inspection} *)

val measure : ('s, 'c, 'a) t -> Value.Measure.t option
(** The declared unit of an integer-valued leaf ([Field] or snapshot field);
    [None] for literals (which adopt a unit) and Boolean expressions. *)

val ctx_measure : ('s, 'a) ctx -> Value.Measure.t option
val cmp_to_string : cmp -> string
val to_string : ('s, 'c, 'a) t -> string
val ctx_to_string : ('s, 'a) ctx -> string

val features : ('s, 'c, 'a) t -> Feature.Id.t list
(** Every feature read, in evaluation order, with repetitions. *)

val ctx_features : ('s, 'a) ctx -> Feature.Id.t list

(** {1 Evaluation} *)

val eval_ctx : 's -> ('s, 'a) ctx -> ('a, Error.t) result

val eval : 's -> id:string -> 'c -> ('s, 'c, 'a) t -> ('a, Error.t) result
(** [eval s ~id c e] evaluates [e] for candidate [c], whose identity [id] is
    used only in error reports. *)
