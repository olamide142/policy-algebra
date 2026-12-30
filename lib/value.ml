(* Scalar values and units. See value.mli for the guarantees.

   [ty] is a type witness: the constructor [Int] has type [int64 ty], so
   pattern matching on a witness tells the compiler which OCaml type a value
   has. Features carry one so their declared type can be printed and compared
   ([ty_name]) without inspecting values. *)

type _ ty = Int : int64 ty | Bool : bool ty

let ty_name : type a. a ty -> string = function
  | Int -> "int64"
  | Bool -> "bool"

(* Units form a free abelian group: a unit is a finite map from base-unit
   names to nonzero integer exponents. [normalize] computes that map as a
   sorted association list, so structural equality of normal forms is unit
   equality. [Unitless] and [Named] remain as convenient constructors. *)
module Measure = struct
  type t = Unitless | Named of string | Product of (string * int) list

  let normalize m =
    let raw =
      match m with Unitless -> [] | Named u -> [ (u, 1) ] | Product ps -> ps
    in
    let sorted =
      List.stable_sort (fun (a, _) (b, _) -> String.compare a b) raw
    in
    let rec merge = function
      | (a, x) :: (b, y) :: rest when String.equal a b ->
          merge ((a, x + y) :: rest)
      | (a, x) :: rest -> (a, x) :: merge rest
      | [] -> []
    in
    List.filter (fun (_, e) -> e <> 0) (merge sorted)

  let equal a b = normalize a = normalize b

  let of_normal = function
    | [] -> Unitless
    | [ (u, 1) ] -> Named u
    | ps -> Product ps

  let mul a b = of_normal (normalize (Product (normalize a @ normalize b)))
  let div a b = mul a (Product (List.map (fun (u, e) -> (u, -e)) (normalize b)))
  let per = div

  let to_string m =
    let power (u, e) = if e = 1 then u else Printf.sprintf "%s^%d" u e in
    match normalize m with
    | [] -> "unitless"
    | ps -> (
        let num = List.filter (fun (_, e) -> e > 0) ps
        and den =
          List.filter_map
            (fun (u, e) -> if e < 0 then Some (u, -e) else None)
            ps
        in
        let side l = String.concat "*" (List.map power l) in
        match (num, den) with
        | _, [] -> side num
        | [], _ -> "1/" ^ side den
        | _ -> side num ^ "/" ^ side den)
end

(* Signed overflow happens exactly when both operands have the same sign and
   the wrapped result has the other sign. Int64.add wraps silently, so we
   compute it and then test that condition. *)
let checked_add a b =
  let s = Int64.add a b in
  let nonneg x = Int64.compare x 0L >= 0 in
  if nonneg a = nonneg b && nonneg s <> nonneg a then None else Some s

(* Subtraction overflows exactly when the operands have different signs and
   the wrapped result does not have the sign of [a]. *)
let checked_sub a b =
  let d = Int64.sub a b in
  let nonneg x = Int64.compare x 0L >= 0 in
  if nonneg a <> nonneg b && nonneg d <> nonneg a then None else Some d

(* Multiplication overflows unless dividing the wrapped product by one
   operand gives back the other. The test divides, so the operand used as
   divisor must be nonzero, and [min_int * -1] must be caught first because
   Int64.div min_int (-1) itself wraps. *)
let checked_mul a b =
  if a = 0L || b = 0L then Some 0L
  else if (a = -1L && b = Int64.min_int) || (b = -1L && a = Int64.min_int) then
    None
  else
    let p = Int64.mul a b in
    if Int64.div p b = a then Some p else None

(* Int64.div truncates toward zero. Floor and ceiling differ from truncation
   only when the remainder is nonzero; then the exact quotient lies strictly
   between q and q - 1 (signs differ) or q and q + 1 (signs agree). *)
let floor_div a b =
  if b = 0L || (a = Int64.min_int && b = -1L) then None
  else
    let q = Int64.div a b and r = Int64.rem a b in
    if r <> 0L && Int64.compare r 0L < 0 <> (Int64.compare b 0L < 0) then
      Some (Int64.pred q)
    else Some q

(* Explicit randomness (see value.mli for the exact specification). Nothing
   here has state: a draw is a hash of its inputs. *)
let fnv1a s =
  let h = ref 0xcbf29ce484222325L in
  String.iter
    (fun ch ->
      h :=
        Int64.mul (Int64.logxor !h (Int64.of_int (Char.code ch))) 0x100000001b3L)
    s;
  !h

let splitmix64 z =
  let z = Int64.add z 0x9E3779B97F4A7C15L in
  let z =
    Int64.mul
      (Int64.logxor z (Int64.shift_right_logical z 30))
      0xBF58476D1CE4E5B9L
  in
  let z =
    Int64.mul
      (Int64.logxor z (Int64.shift_right_logical z 27))
      0x94D049BB133111EBL
  in
  Int64.logxor z (Int64.shift_right_logical z 31)

let uniform ~seed ~stream ~candidate ~bound =
  if Int64.compare bound 0L <= 0 then None
  else
    let c = match candidate with None -> 0L | Some id -> fnv1a ("c:" ^ id) in
    let key =
      splitmix64
        (Int64.logxor (splitmix64 (Int64.logxor seed (fnv1a stream))) c)
    in
    (* t = 2^64 mod bound, computed as (2^64 - bound) mod bound in unsigned
       arithmetic. Draws below t are rejected; each try succeeds with
       probability above 1/2, so the loop ends after few draws. *)
    let t = Int64.unsigned_rem (Int64.neg bound) bound in
    let rec draw i =
      let x = splitmix64 (Int64.add key i) in
      if Int64.unsigned_compare x t >= 0 then Int64.unsigned_rem x bound
      else draw (Int64.succ i)
    in
    Some (draw 0L)

let ceil_div a b =
  if b = 0L || (a = Int64.min_int && b = -1L) then None
  else
    let q = Int64.div a b and r = Int64.rem a b in
    if r <> 0L && Int64.compare r 0L < 0 = (Int64.compare b 0L < 0) then
      Some (Int64.succ q)
    else Some q

(* Exact rationals and fixed-point rescaling (ADR 0022). Every intermediate
   is computed exactly with [Wide]; only the final, reduced result must fit
   in 64 bits. *)
type rounding = Wide.rounding = Floor | Ceil | Half_even

let rounding_to_string = function
  | Floor -> "floor"
  | Ceil -> "ceil"
  | Half_even -> "round_half_even"

let mul_div rounding a b c =
  if c = 0L then None
  else
    Wide.to_int64 (Wide.div_round rounding (Wide.mul64 a b) (Wide.of_int64 c))

module Q = struct
  (* Invariant: den > 0 and gcd (|num|, den) = 1, so each rational has exactly
     one representation and structural equality is numeric equality. *)
  type t = { num : int64; den : int64 }

  let num q = q.num
  let den q = q.den
  let of_int n = { num = n; den = 1L }
  let zero = of_int 0L
  let one = of_int 1L

  (* Reduce an exact fraction (d <> 0) and check that it fits. *)
  let of_wide n d =
    let g = Wide.gcd n d in
    let n = Wide.div_exact n g and d = Wide.div_exact d g in
    let n, d = if Wide.sign d < 0 then (Wide.neg n, Wide.neg d) else (n, d) in
    match (Wide.to_int64 n, Wide.to_int64 d) with
    | Some num, Some den -> Some { num; den }
    | _ -> None

  let make n d =
    if d = 0L then None else of_wide (Wide.of_int64 n) (Wide.of_int64 d)

  (* Denominators are positive, so cross-multiplication preserves the order;
     the products are exact, so nothing can overflow. *)
  let compare a b =
    Wide.compare (Wide.mul64 a.num b.den) (Wide.mul64 b.num a.den)

  let equal a b = a.num = b.num && a.den = b.den

  let add a b =
    of_wide
      (Wide.add (Wide.mul64 a.num b.den) (Wide.mul64 b.num a.den))
      (Wide.mul64 a.den b.den)

  let sub a b =
    of_wide
      (Wide.sub (Wide.mul64 a.num b.den) (Wide.mul64 b.num a.den))
      (Wide.mul64 a.den b.den)

  let mul a b = of_wide (Wide.mul64 a.num b.num) (Wide.mul64 a.den b.den)

  let div a b =
    if b.num = 0L then None
    else of_wide (Wide.mul64 a.num b.den) (Wide.mul64 a.den b.num)

  let min a b = if compare a b <= 0 then a else b
  let max a b = if compare a b >= 0 then a else b

  (* Cannot fail. With den >= 1, |num/den| <= |num|, and every rounding of
     num/den lies between its floor and its ceiling. If num = 0 the result is
     0. If num > 0, then 0 <= floor <= ceil <= num. If num < 0, then
     num <= floor <= ceil <= 0. Either way the result lies between 0 and num,
     both 64-bit values. *)
  let round mode q =
    match
      Wide.to_int64
        (Wide.div_round mode (Wide.of_int64 q.num) (Wide.of_int64 q.den))
    with
    | Some n -> n
    | None -> assert false

  let to_string q =
    if q.den = 1L then Int64.to_string q.num
    else Printf.sprintf "%Ld/%Ld" q.num q.den
end
