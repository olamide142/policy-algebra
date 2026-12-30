(** Declared cells of policy-local memory (ADR 0006, ADR 0016).

    A stateful policy's memory is the adapter's own type ['m]. The library never
    inspects it except through cells declared here: a {e register} holds one
    [int64]; a {e table} maps candidate identities to [int64]. Each cell has a
    name and a unit, like a feature.

    {b Schemas own identities.} Every register and table is declared in a
    {!schema}. Its identity is the structured {!Cell.location} (schema, kind,
    name), and a schema refuses a second declaration of a name it already
    declares, of either kind. Two schemas are always distinct, even with the
    same name.

    {b Lens contract} (an external adapter contract: assumed, not checked;
    {!Audit.lenses} can detect violations): getters and setters are pure and
    setters return a new value rather than mutate; reading a cell after setting
    it returns the value set; setting one cell leaves every other declared cell
    unchanged; of two sets to one cell, the last wins. The composition laws
    depend on this ([docs/stateful-semantics.md]). *)

type 'm schema
type 'm register
type 'm table

val schema : string -> 'm schema
(** A new, empty schema. The name is for printing. Raises [Invalid_argument] if
    it is empty or contains ['.']: memory features are named ["schema.name"],
    which must determine the declaration. *)

val schema_id : 'm schema -> Cell.schema

val register :
  schema:'m schema ->
  name:string ->
  measure:Value.Measure.t ->
  get:('m -> int64) ->
  set:('m -> int64 -> 'm) ->
  'm register
(** Raises [Invalid_argument] if [schema] already declares [name] (as a register
    or a table): declarations are made once, at definition time. *)

val table :
  schema:'m schema ->
  name:string ->
  measure:Value.Measure.t ->
  find:('m -> string -> int64 option) ->
  set:('m -> string -> int64 -> 'm) ->
  'm table
(** Raises [Invalid_argument] like {!register}. *)

val register_location : 'm register -> Cell.location
val register_cell : 'm register -> Cell.t
val register_name : 'm register -> string
val register_measure : 'm register -> Value.Measure.t
val get : 'm register -> 'm -> int64
val set : 'm register -> 'm -> int64 -> 'm
val table_location : 'm table -> Cell.location
val entry_cell : 'm table -> string -> Cell.t
val table_name : 'm table -> string
val table_measure : 'm table -> Value.Measure.t
val find : 'm table -> 'm -> string -> int64 option
val set_entry : 'm table -> 'm -> string -> int64 -> 'm
