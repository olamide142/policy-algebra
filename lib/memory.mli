(** Declared cells of policy-local memory.

    A stateful policy's memory is the adapter's own type ['m]. The library never
    inspects it except through cells declared here: a {e register} holds one
    [int64]; a {e table} maps candidate identities to [int64]. Each cell has a
    name and a unit, like a feature. Getters and setters must be pure, and
    setters must return a new value rather than mutate.

    {b Lens contract} (assumed, not checked; [docs/stateful-semantics.md]):
    reading a cell after setting it returns the value set; setting one cell
    leaves every other cell unchanged; of two sets to one cell, the last wins.
    Cells are distinct when their names (and, for tables, keys) differ. The
    composition laws depend on this. *)

type 'm register
type 'm table

val register :
  name:string ->
  measure:Value.Measure.t ->
  get:('m -> int64) ->
  set:('m -> int64 -> 'm) ->
  'm register

val table :
  name:string ->
  measure:Value.Measure.t ->
  find:('m -> string -> int64 option) ->
  set:('m -> string -> int64 -> 'm) ->
  'm table

val register_name : 'm register -> string
val register_measure : 'm register -> Value.Measure.t
val get : 'm register -> 'm -> int64
val set : 'm register -> 'm -> int64 -> 'm
val table_name : 'm table -> string
val table_measure : 'm table -> Value.Measure.t
val find : 'm table -> 'm -> string -> int64 option
val set_entry : 'm table -> 'm -> string -> int64 -> 'm
