(** Structural inspection of symbolic policies. *)

val to_string : ('s, 'a, 'b) Policy.t -> string
(** e.g. ["filter(memory <= 5) >> rank(priority desc) >> take(1)"]. *)

val key_to_string : ('s, 'c) Policy.key -> string

val aggregate_to_string :
  ('a, 'c) Policy.members -> ('s, 'c) Policy.aggregate -> string
(** E.g. ["count(selected)"], ["sum(set, cost)"]. *)

val feature_uses : ('s, 'a, 'b) Policy.t -> Feature.Id.t list
(** Every feature read, in evaluation-structure order, with repetitions. *)

val features : ('s, 'a, 'b) Policy.t -> Feature.Id.t list
(** The required features (read set): first occurrence of each name. This is a
    syntactic over-approximation; a short-circuited branch may not be read on a
    given input. *)

val streams : ('s, 'a, 'b) Policy.t -> string list
(** Random streams drawn from ({!Expr.uniform}), with repetitions. *)

val dependencies :
  ('s, 'a, 'b) Policy.t -> (Feature.Id.t * Feature.dependency) list
(** Every feature read with its dependency class (ADR 0017), in the order of
    {!feature_uses}, with repetitions. *)
