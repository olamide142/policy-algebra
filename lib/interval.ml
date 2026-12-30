(* The interval domain (see interval.mli and docs/analysis.md §3). Endpoints
   are exact wide integers, so the domain itself never overflows; whether a
   64-bit operation overflows is decided by comparing its exact result
   interval with the 64-bit range. *)

type t = Bot | I of Wide.t * Wide.t

let bot = Bot
let w = Wide.of_int64
let min64 = w Int64.min_int
let max64 = w Int64.max_int
let int64_range = I (min64, max64)
let of_wide lo hi = if Wide.compare lo hi > 0 then Bot else I (lo, hi)
let point n = I (w n, w n)
let range lo hi = of_wide (w lo) (w hi)
let is_bot = function Bot -> true | I _ -> false

let equal a b =
  match (a, b) with
  | Bot, Bot -> true
  | I (a, b), I (c, d) -> Wide.equal a c && Wide.equal b d
  | _ -> false

let mem x = function
  | Bot -> false
  | I (lo, hi) -> Wide.compare lo x <= 0 && Wide.compare x hi <= 0

let subset a b =
  match (a, b) with
  | Bot, _ -> true
  | _, Bot -> false
  | I (a, b), I (c, d) -> Wide.compare c a <= 0 && Wide.compare b d <= 0

let join a b =
  match (a, b) with
  | Bot, x | x, Bot -> x
  | I (a, b), I (c, d) -> I (Wide.min a c, Wide.max b d)

let meet a b =
  match (a, b) with
  | Bot, _ | _, Bot -> Bot
  | I (a, b), I (c, d) -> of_wide (Wide.max a c) (Wide.min b d)

let within_int64 t = subset t int64_range
let outside_int64 t = (not (is_bot t)) && is_bot (meet t int64_range)
let clip64 t = meet t int64_range
let contains_zero t = mem Wide.zero t
let is_point_zero t = equal t (I (Wide.zero, Wide.zero))
let lower = function Bot -> None | I (lo, _) -> Some lo
let upper = function Bot -> None | I (_, hi) -> Some hi

(* Wide's contract is magnitudes below 2^127; these bounds stay well inside
   it and are only ever met with 64-bit-sized intervals. *)
let far = Wide.mul64 Int64.max_int Int64.max_int
let at_most x = of_wide (Wide.neg far) x
let at_least x = of_wide x far

let lift2 f a b =
  match (a, b) with Bot, _ | _, Bot -> Bot | I (a, b), I (c, d) -> f a b c d

(* Exact endpoint arithmetic: [lo1 + lo2, hi1 + hi2] and
   [lo1 - hi2, hi1 - lo2]. *)
let add = lift2 (fun a b c d -> I (Wide.add a c, Wide.add b d))
let sub = lift2 (fun a b c d -> I (Wide.sub a d, Wide.sub b c))
let neg = function Bot -> Bot | I (a, b) -> I (Wide.neg b, Wide.neg a)

let hull = function
  | [] -> Bot
  | x :: rest ->
      List.fold_left (fun acc y -> join acc (I (y, y))) (I (x, x)) rest

(* A product is bilinear, so on a box its extremes are at the corners. The
   endpoints are 64-bit (the precondition), so [mul64] is exact. *)
let to64 x =
  match Wide.to_int64 x with
  | Some n -> n
  | None -> invalid_arg "Interval.mul: endpoint outside 64 bits"

let mul =
  lift2 (fun a b c d ->
      let a = to64 a and b = to64 b and c = to64 c and d = to64 d in
      hull [ Wide.mul64 a c; Wide.mul64 a d; Wide.mul64 b c; Wide.mul64 b d ])

let min_ = lift2 (fun a b c d -> I (Wide.min a c, Wide.min b d))
let max_ = lift2 (fun a b c d -> I (Wide.max a c, Wide.max b d))

(* On a box whose divisor range has one sign, x / y is monotone in each
   argument, and every rounding is monotone (non-decreasing), so the extremes
   of r(x / y) are at the corners. A divisor range that contains 0 is split
   into its negative and positive parts; 0 itself is a division by zero,
   reported separately. *)
let div r a b =
  let corners a b c d =
    hull
      [
        Wide.div_round r a c;
        Wide.div_round r a d;
        Wide.div_round r b c;
        Wide.div_round r b d;
      ]
  in
  match a with
  | Bot -> Bot
  | I (a, b') ->
      let parts =
        [ meet b (at_most (Wide.neg Wide.one)); meet b (at_least Wide.one) ]
      in
      List.fold_left
        (fun acc part ->
          match part with Bot -> acc | I (c, d) -> join acc (corners a b' c d))
        Bot parts

let magnitude = function
  | Bot -> None
  | I (a, b) ->
      let abs x = if Wide.sign x < 0 then Wide.neg x else x in
      Some (Wide.max (abs a) (abs b))

(* Signed width is monotone in each direction away from 0, so the widest
   value of an interval is one of its endpoints. *)
let signed_width = function
  | Bot -> None
  | I (a, b) -> Some (max (Wide.signed_width a) (Wide.signed_width b))

let to_string = function
  | Bot -> "unreachable"
  | t when equal t int64_range -> "any int64"
  | I (a, b) when Wide.equal a b -> "{" ^ Wide.to_string a ^ "}"
  | I (a, b) -> Printf.sprintf "[%s, %s]" (Wide.to_string a) (Wide.to_string b)
