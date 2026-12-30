(* Scalar values and units. See value.mli for the guarantees.

   [ty] is a type witness: the constructor [Int] has type [int64 ty], so
   pattern matching on a witness tells the compiler which OCaml type a value
   has. Features carry one so their declared type can be printed and compared
   ([ty_name]) without inspecting values. *)

type _ ty = Int : int64 ty | Bool : bool ty

let ty_name : type a. a ty -> string = function
  | Int -> "int64"
  | Bool -> "bool"

module Measure = struct
  type t = Unitless | Named of string

  let equal (a : t) (b : t) =
    match (a, b) with
    | Unitless, Unitless -> true
    | Named x, Named y -> String.equal x y
    | _ -> false

  let to_string = function Unitless -> "unitless" | Named s -> s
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
