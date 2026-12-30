(* Named policies: each is a composition of generic primitives, with no
   domain knowledge. The README section 3.2 definitions, made executable. *)

open Policy

type ('s, 'c) expr = ('s, 'c, int64) Expr.t
type ('s, 'c) to_one = ('s, 'c Candidate_set.t, 'c Selection.t) Policy.t

let fifo ~sequence = rank [ asc sequence ] >>> first
let lifo ~sequence = rank [ desc sequence ] >>> first
let sjf ~duration ~sequence = rank [ asc duration; asc sequence ] >>> first
let edf ~deadline ~sequence = rank [ asc deadline; asc sequence ] >>> first

let highest_priority ~priority ~sequence =
  rank [ desc priority; asc sequence ] >>> first

let argmin ~key = rank [ asc key ] >>> first
let argmax ~key = rank [ desc key ] >>> first
