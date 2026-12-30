(* Quorum selection with an aggregate guard (ADR 0010).

   Choose the k fastest available replicas, and accept only if there are k:

     filter available >>> rank [asc latency] >>> take k   (ties by id)
     >>> require Of_selection Count Ge k

   Without the guard, [take k] silently returns fewer than k replicas when
   too few are available: the same "quietly degrade" pitfall as README 8.3. *)

open Policy_algebra

type replica = { name : string; available : bool; latency : int64 }

let available =
  Expr.field
    (Feature.candidate ~namespace:"quorum" ~name:"available" ~ty:Value.Bool
       ~measure:Unitless (fun () r -> Some r.available))

let latency =
  Expr.field
    (Feature.candidate ~namespace:"quorum" ~name:"latency" ~ty:Value.Int
       ~measure:(Named "ms") (fun () r -> Some r.latency))

let policy k =
  Policy.(
    filter available
    >>> rank [ asc latency ]
    >>> take k
    >>> require Of_selection Count Ge (Expr.int (Int64.of_int k)))

(* Total latency of a chosen quorum, as a numeric decision. *)
let total_latency k =
  Policy.(
    filter available
    >>> rank [ asc latency ]
    >>> take k >>> sum Of_selection latency)

let replicas rs =
  Result.get_ok
    (Candidate_set.of_list
       ~id:(fun r -> r.name)
       (List.map
          (fun (name, available, latency) -> { name; available; latency })
          rs))
