(* The Kubernetes Horizontal Pod Autoscaler rule, as a decision over candidate
   replica counts (ADR 0007).

   HPA computes desired = ceil(current * metric / target), clamped to
   [min, max]. Here the candidates are the allowed replica counts, and the
   policy ranks them by shortfall, then by size:

     shortfall(r) = max(0, current * metric - r * target)
     rank [asc shortfall; asc replicas] >>> take 1

   Units: current (replica) * metric (millicpu) and r (replica) * target
   (millicpu) are both replica*millicpu, which Check verifies. If some r
   covers the demand, the smallest such r has shortfall 0 and wins; if none
   does, the largest r (least shortfall) wins. Over the contiguous range
   [min, max] this is exactly clamp(ceil(current * metric / target), min, max)
   (law AS1).

   Not modelled: HPA's tolerance band and stabilization window (history of
   recommendations), and multiple metrics. *)

open Policy_algebra

type candidate = { replicas : int64 }
type snapshot = { current : int64; metric : int64; target : int64 }

let replica = Value.Measure.Named "replica"
let millicpu = Value.Measure.Named "millicpu"

let snap name measure get =
  Expr.snapshot
    (Feature.snapshot ~namespace:"hpa" ~name ~ty:Value.Int ~measure (fun s ->
         Some (get s)))

(* Functions, not values: each use gets a fresh, polymorphic expression, so
   the same snapshot features work in candidate expressions (the policy) and
   context expressions ([desired]). A let-bound application would be fixed
   to one candidate type by the value restriction. *)
let current () = snap "current" replica (fun s -> s.current)
let metric () = snap "metric" millicpu (fun s -> s.metric)
let target () = snap "target" millicpu (fun s -> s.target)

let replicas =
  Expr.field
    (Feature.candidate ~namespace:"hpa" ~name:"replicas" ~ty:Value.Int
       ~measure:replica (fun (_ : snapshot) c -> Some c.replicas))

let shortfall =
  Expr.(
    max_ (int 0L)
      (sub (mul (current ()) (metric ())) (mul replicas (target ()))))

let policy = Policy.(rank [ asc shortfall; asc replicas ] >>> first)

(* The closed form, as a context expression, for comparison. *)
let desired () = Expr.(div_ceil (mul (current ()) (metric ())) (target ()))

(* The same rule as a numeric decision (ADR 0009): the replica count itself,
   rather than a selected candidate. Law AS2: it agrees with [policy] over
   the range [lo, hi]. *)
let compute_policy ~lo ~hi =
  Policy.compute Expr.(max_ (int lo) (min_ (int hi) (desired ())))

let range ~min ~max =
  Result.get_ok
    (Candidate_set.of_list
       ~id:(fun c -> Int64.to_string c.replicas)
       (List.init
          (Int64.to_int (Int64.sub max min) + 1)
          (fun i -> { replicas = Int64.add min (Int64.of_int i) })))
