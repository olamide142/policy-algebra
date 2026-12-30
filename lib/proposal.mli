(** Proposals: decisions stamped for the propose / validate / commit boundary
    (README section 7.6).

    The core only proposes. A proposal records which snapshot version it was
    computed from, which policy produced it and which features that policy
    reads, so that a runtime can check it against authoritative current state
    before committing anything. The library never commits. *)

type 'b t = private {
  snapshot_version : int64;
  policy : string;  (** {!Inspect.to_string} of the evaluated policy. *)
  reads : string list;  (** {!Inspect.features}, as ["namespace.name"]. *)
  decision : 'b;
  trace : Eval.step list;
}

val make :
  version:('s, int64) Expr.ctx ->
  ('s, 'a, 'b) Check.checked ->
  's ->
  'a ->
  ('b t, Error.t * Eval.step list) result
(** Evaluate the version (a context expression, typically a snapshot feature),
    then the policy with tracing. Either failure is returned with the steps
    completed. *)

val validate : current_version:int64 -> 'b t -> ('b t, Error.t) result
(** [Error (Stale_snapshot _)] unless the proposal was made at
    [current_version]. This is the only freshness check the core can make;
    resource availability must be checked by the runtime that owns it. *)
