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

let checked_add a b =
  let s = Int64.add a b in
  let nonneg x = Int64.compare x 0L >= 0 in
  if nonneg a = nonneg b && nonneg s <> nonneg a then None else Some s
