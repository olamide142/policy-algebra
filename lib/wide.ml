(* Exact wide integers for 64-bit intermediate results (ADR 0022).

   A value is a sign and an unsigned 128-bit magnitude [u] held in two int64
   words read as unsigned ([Int64.unsigned_compare] etc.). Zero is always
   non-negative, so the representation is canonical and structural equality
   is numeric equality.

   Everything is written for clarity rather than speed: division is binary
   long division (128 steps) and the gcd is binary (Stein's algorithm). This
   is the reference implementation; a backend may use native 128-bit
   arithmetic and must give the same results. *)

type u = { hi : int64; lo : int64 }
type t = { neg : bool; mag : u }
type rounding = Floor | Ceil | Half_even

let u_zero = { hi = 0L; lo = 0L }
let u_one = { hi = 0L; lo = 1L }
let u_is_zero a = a.hi = 0L && a.lo = 0L
let u_is_even a = Int64.logand a.lo 1L = 0L
let u_of_u64 x = { hi = 0L; lo = x }

let u_compare a b =
  let c = Int64.unsigned_compare a.hi b.hi in
  if c <> 0 then c else Int64.unsigned_compare a.lo b.lo

(* A carry out of the low word happened iff the wrapped sum is below an
   operand (unsigned). *)
let u_add a b =
  let lo = Int64.add a.lo b.lo in
  let carry = if Int64.unsigned_compare lo a.lo < 0 then 1L else 0L in
  { hi = Int64.add (Int64.add a.hi b.hi) carry; lo }

(* Requires a >= b. *)
let u_sub a b =
  let lo = Int64.sub a.lo b.lo in
  let borrow = if Int64.unsigned_compare a.lo b.lo < 0 then 1L else 0L in
  { hi = Int64.sub (Int64.sub a.hi b.hi) borrow; lo }

let u_shl1 a =
  {
    hi =
      Int64.logor (Int64.shift_left a.hi 1) (Int64.shift_right_logical a.lo 63);
    lo = Int64.shift_left a.lo 1;
  }

let u_shr1 a =
  {
    hi = Int64.shift_right_logical a.hi 1;
    lo =
      Int64.logor (Int64.shift_right_logical a.lo 1) (Int64.shift_left a.hi 63);
  }

let u_bit a i =
  let w = if i >= 64 then a.hi else a.lo in
  Int64.logand (Int64.shift_right_logical w (i land 63)) 1L = 1L

(* 64 x 64 -> 128 unsigned multiplication from four 32 x 32 -> 64 partial
   products (Hacker's Delight, mulhu). Each partial product is below 2^64,
   and each intermediate sum below is bounded so that it cannot wrap:
   t <= (2^32 - 1)^2 + (2^32 - 1) < 2^64, and likewise w1. *)
let u_mul64 x y =
  let mask = 0xFFFFFFFFL in
  let x0 = Int64.logand x mask and x1 = Int64.shift_right_logical x 32 in
  let y0 = Int64.logand y mask and y1 = Int64.shift_right_logical y 32 in
  let p00 = Int64.mul x0 y0
  and p01 = Int64.mul x0 y1
  and p10 = Int64.mul x1 y0
  and p11 = Int64.mul x1 y1 in
  let t = Int64.add p10 (Int64.shift_right_logical p00 32) in
  let w1 = Int64.add p01 (Int64.logand t mask) in
  let hi =
    Int64.add p11
      (Int64.add
         (Int64.shift_right_logical t 32)
         (Int64.shift_right_logical w1 32))
  in
  let lo = Int64.logor (Int64.shift_left w1 32) (Int64.logand p00 mask) in
  { hi; lo }

(* Binary long division. The remainder stays below [b] before each shift;
   with [b < 2^127] the shifted remainder fits in 128 bits. *)
let u_divmod a b =
  if u_is_zero b then invalid_arg "Wide: division by zero";
  if Int64.compare b.hi 0L < 0 then invalid_arg "Wide: divisor too large";
  let q = ref u_zero and r = ref u_zero in
  for i = 127 downto 0 do
    r := u_shl1 !r;
    if u_bit a i then r := { !r with lo = Int64.logor !r.lo 1L };
    q := u_shl1 !q;
    if u_compare !r b >= 0 then begin
      r := u_sub !r b;
      q := { !q with lo = Int64.logor !q.lo 1L }
    end
  done;
  (!q, !r)

(* Stein's binary gcd: remove common factors of two, then repeatedly
   subtract the smaller odd number from the larger and strip twos. *)
let u_gcd a b =
  if u_is_zero a then b
  else if u_is_zero b then a
  else
    let rec common a b k =
      if u_is_even a && u_is_even b then common (u_shr1 a) (u_shr1 b) (k + 1)
      else (a, b, k)
    in
    let a, b, k = common a b 0 in
    let rec strip x = if u_is_even x then strip (u_shr1 x) else x in
    let rec loop a b =
      (* a is odd *)
      let b = strip b in
      let a, b = if u_compare a b > 0 then (b, a) else (a, b) in
      let b = u_sub b a in
      if u_is_zero b then a else loop a b
    in
    let g = ref (loop (strip a) b) in
    for _ = 1 to k do
      g := u_shl1 !g
    done;
    !g

let make neg mag = { neg = neg && not (u_is_zero mag); mag }
let zero = { neg = false; mag = u_zero }

(* |min_int| = 2^63 is representable as an unsigned word: Int64.neg min_int
   wraps to min_int, whose bits read unsigned are exactly 2^63. *)
let of_int64 n =
  if Int64.compare n 0L < 0 then make true (u_of_u64 (Int64.neg n))
  else make false (u_of_u64 n)

let to_int64 x =
  if x.mag.hi <> 0L then None
  else if x.neg then
    if Int64.unsigned_compare x.mag.lo Int64.min_int <= 0 then
      Some (Int64.neg x.mag.lo)
    else None
  else if Int64.compare x.mag.lo 0L >= 0 then Some x.mag.lo
  else None

let abs64 n = if Int64.compare n 0L < 0 then Int64.neg n else n

let mul64 a b =
  make
    (Int64.compare a 0L < 0 <> (Int64.compare b 0L < 0))
    (u_mul64 (abs64 a) (abs64 b))

let neg x = make (not x.neg) x.mag
let sign x = if u_is_zero x.mag then 0 else if x.neg then -1 else 1

let add a b =
  if a.neg = b.neg then make a.neg (u_add a.mag b.mag)
  else if u_compare a.mag b.mag >= 0 then make a.neg (u_sub a.mag b.mag)
  else make b.neg (u_sub b.mag a.mag)

let sub a b = add a (neg b)

let compare a b =
  match (a.neg, b.neg) with
  | false, true -> 1
  | true, false -> -1
  | false, false -> u_compare a.mag b.mag
  | true, true -> u_compare b.mag a.mag

let equal a b = compare a b = 0
let gcd a b = make false (u_gcd a.mag b.mag)

let div_exact a b =
  let q, _ = u_divmod a.mag b.mag in
  make (a.neg <> b.neg) q

(* Divide magnitudes, then round. For a non-negative exact quotient q + r/|b|
   floor is q and ceil is q + [r > 0]. For a negative one, the value is
   -(q + r/|b|): floor is -(q + [r > 0]) and ceil is -q. Half-even is
   symmetric, so it rounds the magnitude and restores the sign; it compares
   2r with |b| (2r < 2|b| <= 2^128, and r < 2^127, so 2r fits). *)
let div_round mode a b =
  let q, r = u_divmod a.mag b.mag in
  let negative = a.neg <> b.neg in
  let exact = u_is_zero r in
  let up = u_add q u_one in
  let mag =
    match mode with
    | Floor -> if negative && not exact then up else q
    | Ceil -> if (not negative) && not exact then up else q
    | Half_even ->
        let c = u_compare (u_shl1 r) b.mag in
        if c > 0 || (c = 0 && not (u_is_even q)) then up else q
  in
  make negative mag

let to_string x =
  if u_is_zero x.mag then "0"
  else
    let ten = u_of_u64 10L in
    let buf = Buffer.create 40 in
    let rec digits m acc =
      if u_is_zero m then acc
      else
        let q, r = u_divmod m ten in
        digits q (Char.chr (48 + Int64.to_int r.lo) :: acc)
    in
    if x.neg then Buffer.add_char buf '-';
    List.iter (Buffer.add_char buf) (digits x.mag []);
    Buffer.contents buf

let one = make false u_one
let succ x = add x one
let pred x = sub x one
let min a b = if compare a b <= 0 then a else b
let max a b = if compare a b >= 0 then a else b

(* Number of significant bits of an unsigned word / magnitude. *)
let bits64 w =
  let rec go w n =
    if w = 0L then n else go (Int64.shift_right_logical w 1) (n + 1)
  in
  go w 0

let u_bit_length m = if m.hi <> 0L then 64 + bits64 m.hi else bits64 m.lo

(* The smallest w >= 1 with -2^(w-1) <= x <= 2^(w-1) - 1: a non-negative x
   needs its bit length plus a sign bit; a negative x needs the bit length
   of |x| - 1 plus a sign bit (-2^(w-1) itself fits). *)
let signed_width x =
  if not x.neg then u_bit_length x.mag + 1
  else u_bit_length (u_sub x.mag u_one) + 1
