(** Static arithmetic-safety and range analysis (ADR 0023).

    The first analysis of a general policy-analysis framework: an abstract
    interpretation of expressions and policies over the {!Interval} domain,
    using feature contracts as assumptions. Its specification and soundness
    conditions are in docs/analysis.md.

    {b Verdicts.} An analysis ends in one of three verdicts, and never in a
    stronger one than its evidence supports:
    - {!Proven_safe}: under the {!assumptions}, no evaluation fails with any of
      the {!failure} kinds. Established only by the abstract interpretation (a
      proof obligation discharged for every node), {e never} because a search
      found no counterexample.
    - {!Proven_unsafe}: a concrete assignment of values to features, admitted by
      the assumptions, makes evaluation fail. The witness is checked by the
      library's own evaluator ({!Expr.eval_with}).
    - {!Inconclusive}: neither. The analysis lists every node where a failure
      could not be excluded, with the reason.

    {b Runtime checks are never removed.} The evaluator checks every operation
    regardless of any analysis. {!required_checks} lists the checks that a
    future backend must keep; only checks the analysis proves impossible may
    ever be elided.

    {b Scope.} The failure kinds are those that depend on values: overflow,
    division by zero, missing values, invalid random bounds, and negative costs
    or budgets in packing. Structural errors (units, feature conflicts) are
    {!Check}'s; stateful memory is analysed as unknown (no invariants yet). *)

(** {1 Assumptions} *)

type fact = private {
  range : Interval.t;
      (** The values the feature may take. For a Boolean feature, [0] stands for
          false and [1] for true. *)
  missing : bool;  (** Whether the value may be missing. *)
  origin : string;  (** Where the fact comes from, for explanations. *)
}

type assumptions

val no_assumptions : assumptions
(** Every feature unknown: any value, possibly missing. *)

val of_registry : ?max_candidates:int -> Registry.t -> assumptions
(** Contracts as assumptions: a contract's [range] bounds the feature
    ({!Interval.int64_range} if absent), and [Never_missing] excludes missing
    values. A feature without a contract is unknown. [max_candidates] bounds
    candidate sets, for aggregate sums; without it, sums are inconclusive.

    Soundness requires the contracts to be true (assumption A4 of
    docs/stateful-semantics.md §7) and getters to be deterministic (A3). *)

val assume_feature :
  Feature.Id.t ->
  ?missing:bool ->
  ?range:int64 * int64 ->
  origin:string ->
  assumptions ->
  assumptions
(** Add or replace one feature's fact. Defaults: not missing, any value. *)

val assume_name :
  string ->
  ?missing:bool ->
  ?range:int64 * int64 ->
  origin:string ->
  assumptions ->
  assumptions
(** {!assume_feature} by name (["namespace.name"]), e.g. a memory invariant
    ["memory.pid.integral"]. *)

val with_max_candidates : int -> assumptions -> assumptions

(** {1 Results} *)

type failure =
  | Overflow
  | Division_by_zero
  | Missing_value
  | Invalid_bound
  | Negative_cost
  | Negative_budget

type status =
  | Impossible  (** Proved not to happen at this node. *)
  | Possible of string  (** Not excluded; the reason. *)
  | Certain of string
      (** Happens whenever this node is reached (which itself is not proved). *)

type check = { failure : failure; status : status }

type node = {
  location : string;  (** The policy position, e.g. ["filter 1 / then"]. *)
  expr : string;  (** The node, printed. *)
  value : string;  (** The abstract value of its successful results. *)
  width : int option;
      (** Bits needed for the node's results (rationals: the wider of the
          numerator and the denominator). *)
  intermediate_width : int option;
      (** Bits needed for its exact intermediate (before the overflow check, or
          the wide product of [mul_div] and rational operations). *)
  checks : check list;
  reachable : bool;  (** [false] if the analysis proved it unreachable. *)
}

type witness = (string * string) list
(** Feature name and value ([missing] for an absent value). *)

type verdict =
  | Proven_safe
  | Proven_unsafe of {
      location : string;
      failure : failure;
      message : string;
      witness : witness;
    }
  | Inconclusive of string list

type report = {
  verdict : verdict;
  nodes : node list;  (** In evaluation order. *)
  width : int option;
      (** The widest result or intermediate of any reachable node: a datapath of
          this many bits holds every value the analysed evaluation computes
          exactly, under the assumptions. [None] if nothing is reachable. *)
  result : Interval.t option;
      (** For {!expr} on an integer or rational expression: an interval
          containing every successful result (a rational's is rounded outward to
          integers). [None] for Booleans and for {!policy}. *)
}

(** {1 Analyses} *)

val expr : assumptions -> ('s, 'c, 'a) Expr.t -> report
val policy : assumptions -> ('s, 'a, 'b) Policy.t -> report

val required_checks : report -> (string * string * failure) list
(** Location, node and failure of every check that is not proved impossible. A
    backend may omit a runtime check only if it is not listed here. *)

val failure_to_string : failure -> string
val verdict_to_string : verdict -> string

val explain : report -> string
(** A readable account: the verdict (with the witness, if any), the width, and
    each node with its abstract value, widths and checks. *)

(** {1 Memory invariants}

    A stateful decision reads memory; its analysis needs ranges for memory
    cells, which no contract provides. They are {e invariants}: assume a range
    for each cell ({!assume_feature} on the cell's memory feature,
    ["memory.<schema>.<cell>"]), and {!transition} checks the inductive step,
    that every value a transition writes lies in the assumed range when memory
    and inputs satisfy the assumptions. If the initial memory satisfies them too
    (the base case, the caller's to check), every memory of every run does, so
    the decision's analysis under the same assumptions holds at every step
    (docs/analysis.md §6). *)

type invariant = {
  cell : string;
  written : Interval.t;  (** The values the transition may write. *)
  assumed : Interval.t;  (** The cell's assumed range. *)
  preserved : bool;  (** [written ⊆ assumed]. *)
}

type transition_report = {
  safety : report;  (** Failures of the transition's expressions. *)
  invariants : invariant list;  (** One per write, in evaluation order. *)
  inductive : bool;  (** Every write preserves its cell's assumed range. *)
}

val transition : assumptions -> ('s, 'm, 'c) Transition.t -> transition_report

val stateful :
  assumptions ->
  ('s, 'm, 'c, 'b) Stateful.t ->
  report * transition_report * transition_report
(** The decision, the decision transition and the event transition. *)

val invariant_to_string : invariant -> string

(** {1 Pieces, for tests and later analyses} *)

val witness_lookup : witness -> ('s, 'c) Expr.lookup
(** Feature values read from a witness, by feature name. *)
