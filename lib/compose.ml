(* Composition of stateful policies. See compose.mli and
   docs/stateful-semantics.md. Everything is defined on deltas: a component
   never changes memory; the composite combines the deltas, and [step]
   commits once at the end. *)

type ('s, 'm, 'c, 'b) t =
  | Atom : ('s, 'm, 'c, 'b) Stateful.checked -> ('s, 'm, 'c, 'b) t
  | Par : ('s, 'm, 'c, 'b1) t * ('s, 'm, 'c, 'b2) t -> ('s, 'm, 'c, 'b1 * 'b2) t
  | Seq : ('s, 'm, 'c, 'b1) t * ('s, 'm, 'c, 'b2) t -> ('s, 'm, 'c, 'b1 * 'b2) t

let atom c = Atom c
let par a b = Par (a, b)
let seq a b = Seq (a, b)

let rec reads : type s m c b. (s, m, c, b) t -> Cell.footprint = function
  | Atom c -> Stateful.reads (Stateful.policy_of c)
  | Par (a, b) -> Cell.union (reads a) (reads b)
  | Seq (a, b) -> Cell.union (reads a) (reads b)

let rec writes : type s m c b. (s, m, c, b) t -> Cell.footprint = function
  | Atom c -> Stateful.write_footprint (Stateful.policy_of c)
  | Par (a, b) -> Cell.union (writes a) (writes b)
  | Seq (a, b) -> Cell.union (writes a) (writes b)

(* Each atom contributes its streams once (sorted, unique), so a repetition
   in this list means two components share a stream. *)
let rec streams : type s m c b. (s, m, c, b) t -> string list = function
  | Atom c -> Stateful.streams (Stateful.policy_of c)
  | Par (a, b) -> streams a @ streams b
  | Seq (a, b) -> streams a @ streams b

let rec schemas : type s m c b. (s, m, c, b) t -> Cell.schema list = function
  | Atom c -> Stateful.schemas (Stateful.policy_of c)
  | Par (a, b) -> schemas a @ schemas b
  | Seq (a, b) -> schemas a @ schemas b

let non_interfering a b =
  let wa = writes a in
  Cell.disjoint wa (reads b) && Cell.disjoint wa (writes b)

type ('s, 'm, 'c, 'b) checked = ('s, 'm, 'c, 'b) t

let check t =
  let rec shared seen acc = function
    | [] -> List.rev acc
    | s :: rest ->
        if List.mem s seen && not (List.mem s acc) then
          shared seen (s :: acc) rest
        else shared (s :: seen) acc rest
  in
  let stream_errors =
    List.map
      (fun stream -> Error.Shared_stream { stream })
      (shared [] [] (streams t))
  in
  match stream_errors @ Check.schema_conflicts (schemas t) with
  | [] -> Ok t
  | errs -> Error errs

let composition_of t = t

let rec seq_to_par : type s m c b. (s, m, c, b) t -> (s, m, c, b) t = function
  | Atom c -> Atom c
  | Par (a, b) -> Par (seq_to_par a, seq_to_par b)
  | Seq (a, b) ->
      let a = seq_to_par a and b = seq_to_par b in
      if non_interfering a b then Par (a, b) else Seq (a, b)

let ( let* ) = Result.bind

let rec step_delta : type s m c b.
    (s, m, c, b) t ->
    memory:m ->
    s ->
    c Candidate_set.t ->
    (b * m Transition.delta, Error.t) result =
 fun t ~memory snap candidates ->
  match t with
  | Atom c -> Stateful.step_delta c ~memory snap candidates
  | Par (a, b) ->
      let* ya, da = step_delta a ~memory snap candidates in
      let* yb, db = step_delta b ~memory snap candidates in
      let* d = Transition.union da db in
      Ok ((ya, yb), d)
  | Seq (a, b) ->
      let* ya, da = step_delta a ~memory snap candidates in
      let* yb, db =
        step_delta b ~memory:(Transition.commit memory da) snap candidates
      in
      Ok ((ya, yb), Transition.override da db)

let step t ~memory snap candidates =
  let* y, d = step_delta t ~memory snap candidates in
  Ok (y, Transition.commit memory d)

let rec react_delta : type s m c b.
    (s, m, c, b) t ->
    memory:m ->
    s ->
    c Candidate_set.t ->
    (m Transition.delta, Error.t) result =
 fun t ~memory snap events ->
  match t with
  | Atom c -> Stateful.react_delta c ~memory snap events
  | Par (a, b) ->
      let* da = react_delta a ~memory snap events in
      let* db = react_delta b ~memory snap events in
      Transition.union da db
  | Seq (a, b) ->
      let* da = react_delta a ~memory snap events in
      let* db =
        react_delta b ~memory:(Transition.commit memory da) snap events
      in
      Ok (Transition.override da db)

let react t ~memory snap events =
  let* d = react_delta t ~memory snap events in
  Ok (Transition.commit memory d)
