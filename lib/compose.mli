(** Composition of whole stateful policies (ADR 0012, ADR 0015;
    [docs/stateful-semantics.md]).

    Each component decides and proposes a memory delta. Composition fixes what
    later components observe and how deltas combine:

    - [par a b]: both decide on the same input and the same memory [m]; the
      deltas are unioned, and a cell written by both is
      {!Error.Conflicting_write}. The result is [((ya, yb), m ⊕ (δa ⊎ δb))].
    - [seq a b]: [a] steps on [m]; then [b] steps on [m ⊕ δa], reading [a]'s
      writes. The result is [((ya, yb), m ⊕ (δa ▷ δb))].

    Errors propagate: the first error, in component order, is the result, and no
    memory is proposed. The memory returned is a proposal; committing it is the
    caller's decision, as for {!Stateful.step}.

    {b Validation first.} A composition is executed only after {!check} (ADR
    0015): {!step}, {!step_delta} and {!react} take the abstract {!checked}
    type.

    {b Randomness.} Draws are functions of the seed and the stream name. Two
    components drawing from one stream would draw correlated values, so {!check}
    rejects a stream name shared by two components ({!Error.Shared_stream}). See
    ADR 0019 for what this does and does not guarantee. *)

type ('s, 'm, 'c, 'b) t = private
  | Atom : ('s, 'm, 'c, 'b) Stateful.checked -> ('s, 'm, 'c, 'b) t
  | Par : ('s, 'm, 'c, 'b1) t * ('s, 'm, 'c, 'b2) t -> ('s, 'm, 'c, 'b1 * 'b2) t
  | Seq : ('s, 'm, 'c, 'b1) t * ('s, 'm, 'c, 'b2) t -> ('s, 'm, 'c, 'b1 * 'b2) t

val atom : ('s, 'm, 'c, 'b) Stateful.checked -> ('s, 'm, 'c, 'b) t
val par : ('s, 'm, 'c, 'a) t -> ('s, 'm, 'c, 'b) t -> ('s, 'm, 'c, 'a * 'b) t
val seq : ('s, 'm, 'c, 'a) t -> ('s, 'm, 'c, 'b) t -> ('s, 'm, 'c, 'a * 'b) t

val reads : ('s, 'm, 'c, 'b) t -> Cell.footprint
(** [Unbounded] if any component reads a feature of unknown dependencies. *)

val writes : ('s, 'm, 'c, 'b) t -> Cell.footprint

val streams : ('s, 'm, 'c, 'b) t -> string list
(** Streams of every component, with repetitions across components. *)

val non_interfering : ('s, 'm, 'c, 'a) t -> ('s, 'm, 'c, 'b) t -> bool
(** [non_interfering a b]: [b] reads nothing [a] writes and they write disjoint
    locations. [false] whenever [b]'s reads are [Unbounded]: unknown
    dependencies are treated as interfering. Then [seq a b] and [par a b] agree
    (law P3). *)

(** {1 Checked compositions} *)

type ('s, 'm, 'c, 'b) checked

val check :
  ('s, 'm, 'c, 'b) t -> (('s, 'm, 'c, 'b) checked, Error.t list) result
(** {!Error.Shared_stream} for each stream used by more than one component, and
    {!Error.Schema_conflict} for two distinct schemas with one name across
    components. The components themselves are already checked. *)

val composition_of : ('s, 'm, 'c, 'b) checked -> ('s, 'm, 'c, 'b) t

(** {1 Rewriting} *)

val seq_to_par : ('s, 'm, 'c, 'b) t -> ('s, 'm, 'c, 'b) t
(** Replace [seq a b] by [par a b] wherever [non_interfering a b], bottom up.
    Preserves [≡] (law P3). Unknown dependencies block it. *)

(** {1 Execution} *)

val step_delta :
  ('s, 'm, 'c, 'b) checked ->
  memory:'m ->
  's ->
  'c Candidate_set.t ->
  ('b * 'm Transition.delta, Error.t) result

val step :
  ('s, 'm, 'c, 'b) checked ->
  memory:'m ->
  's ->
  'c Candidate_set.t ->
  ('b * 'm, Error.t) result

val react :
  ('s, 'm, 'c, 'b) checked ->
  memory:'m ->
  's ->
  'c Candidate_set.t ->
  ('m, Error.t) result
(** Applies every component's event transition, combined like the decisions'
    transitions: unioned under [par], in order under [seq]. *)
