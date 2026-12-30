(* Typed expressions. See expr.mli for the evaluation-order and unit rules.

   One GADT for all expressions: each constructor states the value type it
   produces (for example [Cmp] always produces [bool]), so an ill-typed
   expression such as a Boolean used as a rank key cannot be built. In the
   interface the type is [private]: other modules can match on it but must
   build it with the functions below.

   Context expressions are not a separate language. They are expressions
   whose candidate type is [scope], a type with no public values. An adapter's
   candidate feature has its own candidate type, never [scope], so it cannot
   appear in a context expression; the type checker enforces snapshot-only
   context expressions. The evaluator calls a context expression with the
   private value [Scope] as its "candidate".

   Functions that recurse over the GADT are annotated [type s c a. ...]
   (locally abstract types). That lets each branch refine ['a] differently
   (to [int64] for [Int], to [bool] for [Cmp]), which an ordinary polymorphic
   annotation does not allow. *)

type cmp = Lt | Le | Eq | Ge | Gt
type arith = Add | Sub | Min | Max | Mul | Div_floor | Div_ceil
type scope = Scope

type ('s, 'c, 'a) t =
  | Int : int64 -> ('s, 'c, int64) t
  | Bool : bool -> ('s, 'c, bool) t
  | Field : ('s, 'c, 'a) Feature.t -> ('s, 'c, 'a) t
  | Snapshot : ('s, 'a) Feature.snapshot -> ('s, 'c, 'a) t
  | Ctx : ('s, scope, 'a) t -> ('s, 'c, 'a) t
  | Arith : arith * ('s, 'c, int64) t * ('s, 'c, int64) t -> ('s, 'c, int64) t
  | Cmp : cmp * ('s, 'c, int64) t * ('s, 'c, int64) t -> ('s, 'c, bool) t
  | And : ('s, 'c, bool) t * ('s, 'c, bool) t -> ('s, 'c, bool) t
  | Or : ('s, 'c, bool) t * ('s, 'c, bool) t -> ('s, 'c, bool) t
  | Not : ('s, 'c, bool) t -> ('s, 'c, bool) t
  | Uniform : {
      seed : ('s, scope, int64) t;
      stream : string;
      bound : ('s, 'c, int64) t;
    }
      -> ('s, 'c, int64) t

type ('s, 'a) ctx = ('s, scope, 'a) t

(* Smart constructors: total, one per constructor, plus derived forms such as
   [in_range]. Validation happens later, in [Check]. *)
let int n = Int n
let bool b = Bool b
let true_ = Bool true
let false_ = Bool false
let field f = Field f
let snapshot f = Snapshot f
let ctx c = Ctx c
let ctx_int n = Int n
let ctx_field f = Snapshot f
let arith op a b = Arith (op, a, b)
let add a b = Arith (Add, a, b)
let sub a b = Arith (Sub, a, b)
let min_ a b = Arith (Min, a, b)
let max_ a b = Arith (Max, a, b)
let mul a b = Arith (Mul, a, b)
let uniform ~seed ~stream bound = Uniform { seed; stream; bound }
let div_floor a b = Arith (Div_floor, a, b)
let div_ceil a b = Arith (Div_ceil, a, b)
let cmp op a b = Cmp (op, a, b)
let lt a b = Cmp (Lt, a, b)
let le a b = Cmp (Le, a, b)
let eq a b = Cmp (Eq, a, b)
let ge a b = Cmp (Ge, a, b)
let gt a b = Cmp (Gt, a, b)
let and_ a b = And (a, b)
let or_ a b = Or (a, b)
let not_ a = Not a
let in_range ~lo ~hi x = And (Cmp (Le, lo, x), Cmp (Le, x, hi))

(* Unit of an expression, for [Check]. [None] means "no unit of its own": a
   literal, or arithmetic on literals only.
   - Additive operators: the result takes the unit of its first operand that
     has one, so a literal adopts its partner's unit; [Check] separately
     requires the two operands to agree.
   - Multiplicative operators: a literal is a dimensionless scalar, so
     [2 * x] has [x]'s unit and [1000 / x] has the inverse of [x]'s unit. *)
let rec measure : type s c a. (s, c, a) t -> Value.Measure.t option = function
  | Field f -> Some (Feature.measure f)
  | Snapshot f -> Some (Feature.snapshot_measure f)
  | Ctx e -> measure e
  | Arith ((Add | Sub | Min | Max), a, b) -> (
      match measure a with Some m -> Some m | None -> measure b)
  | Arith (Mul, a, b) -> (
      match (measure a, measure b) with
      | None, None -> None
      | Some m, None | None, Some m -> Some m
      | Some x, Some y -> Some (Value.Measure.mul x y))
  | Arith ((Div_floor | Div_ceil), a, b) -> (
      match (measure a, measure b) with
      | None, None -> None
      | Some m, None -> Some m
      | None, Some m -> Some (Value.Measure.div Unitless m)
      | Some x, Some y -> Some (Value.Measure.div x y))
  | Uniform { bound; _ } -> measure bound
  | Int _ | Bool _ | Cmp _ | And _ | Or _ | Not _ -> None

let arith_to_string = function
  | Add -> "+"
  | Sub -> "-"
  | Min -> "min"
  | Max -> "max"
  | Mul -> "*"
  | Div_floor -> "/"
  | Div_ceil -> "/^"

let cmp_to_string = function
  | Lt -> "<"
  | Le -> "<="
  | Eq -> "="
  | Ge -> ">="
  | Gt -> ">"

let rec to_string : type s c a. (s, c, a) t -> string = function
  | Int n -> Int64.to_string n
  | Bool b -> string_of_bool b
  | Field f -> Feature.name f
  | Snapshot f -> Feature.snapshot_name f
  | Ctx e -> to_string e
  | Arith (((Add | Sub | Mul) as op), a, b) ->
      Printf.sprintf "(%s %s %s)" (to_string a) (arith_to_string op)
        (to_string b)
  | Arith (Div_floor, a, b) ->
      Printf.sprintf "floor(%s / %s)" (to_string a) (to_string b)
  | Arith (Div_ceil, a, b) ->
      Printf.sprintf "ceil(%s / %s)" (to_string a) (to_string b)
  | Arith (((Min | Max) as op), a, b) ->
      Printf.sprintf "%s(%s, %s)" (arith_to_string op) (to_string a)
        (to_string b)
  | Cmp (op, a, b) ->
      Printf.sprintf "%s %s %s" (to_string a) (cmp_to_string op) (to_string b)
  | And (a, b) -> Printf.sprintf "(%s && %s)" (to_string a) (to_string b)
  | Or (a, b) -> Printf.sprintf "(%s || %s)" (to_string a) (to_string b)
  | Not a -> Printf.sprintf "not(%s)" (to_string a)
  | Uniform { seed; stream; bound } ->
      Printf.sprintf "uniform[%s](%s; seed %s)" stream (to_string bound)
        (to_string seed)

(* Every feature read, in evaluation order, with repetitions. [Check] uses the
   repetitions to detect one name declared with different metadata. *)
let rec dependencies : type s c a.
    (s, c, a) t -> (Feature.Id.t * Feature.dependency) list = function
  | Int _ | Bool _ -> []
  | Field f -> [ (Feature.id f, Feature.dependency f) ]
  | Snapshot f -> [ (Feature.snapshot_id f, Feature.snapshot_dependency f) ]
  | Ctx e -> dependencies e
  | Arith (_, a, b) -> dependencies a @ dependencies b
  | Cmp (_, a, b) -> dependencies a @ dependencies b
  | And (a, b) -> dependencies a @ dependencies b
  | Or (a, b) -> dependencies a @ dependencies b
  | Not a -> dependencies a
  | Uniform { seed; bound; _ } -> dependencies seed @ dependencies bound

let rec features : type s c a. (s, c, a) t -> Feature.Id.t list = function
  | Int _ | Bool _ -> []
  | Field f -> [ Feature.id f ]
  | Snapshot f -> [ Feature.snapshot_id f ]
  | Ctx e -> features e
  | Arith (_, a, b) -> features a @ features b
  | Cmp (_, a, b) -> features a @ features b
  | And (a, b) -> features a @ features b
  | Or (a, b) -> features a @ features b
  | Not a -> features a
  | Uniform { seed; bound; _ } -> features seed @ features bound

let rec streams : type s c a. (s, c, a) t -> string list = function
  | Int _ | Bool _ | Field _ | Snapshot _ -> []
  | Ctx e -> streams e
  | Arith (_, a, b) -> streams a @ streams b
  | Cmp (_, a, b) -> streams a @ streams b
  | And (a, b) -> streams a @ streams b
  | Or (a, b) -> streams a @ streams b
  | Not a -> streams a
  | Uniform { seed; stream; bound } -> (stream :: streams seed) @ streams bound

type ('s, 'u) feature_map = {
  candidate : 'c 'a. ('s, 'c, 'a) Feature.t -> ('u, 'c, 'a) Feature.t;
  snapshot : 'a. ('s, 'a) Feature.snapshot -> ('u, 'a) Feature.snapshot;
}

(* Structure-preserving: only the features change. *)
let rec map_features : type s u c a.
    (s, u) feature_map -> (s, c, a) t -> (u, c, a) t =
 fun f -> function
  | Int n -> Int n
  | Bool b -> Bool b
  | Field k -> Field (f.candidate k)
  | Snapshot k -> Snapshot (f.snapshot k)
  | Ctx e -> Ctx (map_features f e)
  | Arith (op, a, b) -> Arith (op, map_features f a, map_features f b)
  | Cmp (op, a, b) -> Cmp (op, map_features f a, map_features f b)
  | And (a, b) -> And (map_features f a, map_features f b)
  | Or (a, b) -> Or (map_features f a, map_features f b)
  | Not a -> Not (map_features f a)
  | Uniform { seed; stream; bound } ->
      Uniform
        { seed = map_features f seed; stream; bound = map_features f bound }

let map_snapshot g e =
  map_features
    {
      candidate = (fun k -> Feature.contramap g k);
      snapshot = (fun k -> Feature.contramap_snapshot g k);
    }
    e

(* Comparisons go through Int64.compare; nothing is subtracted, so no
   comparison can overflow. *)
let compare_with op x y =
  let c = Int64.compare x y in
  match op with
  | Lt -> c < 0
  | Le -> c <= 0
  | Eq -> c = 0
  | Ge -> c >= 0
  | Gt -> c > 0

(* Checked arithmetic. [None] means signed 64-bit overflow. *)
(* [Error `Zero] is a zero divisor; [Error `Overflow] any other failure. The
   divisor is tested first, so [x / 0] is always a division error. *)
let compute op x y =
  let overflow = function Some v -> Ok v | None -> Error `Overflow in
  match op with
  | Add -> overflow (Value.checked_add x y)
  | Sub -> overflow (Value.checked_sub x y)
  | Mul -> overflow (Value.checked_mul x y)
  | (Div_floor | Div_ceil) when y = 0L -> Error `Zero
  | Div_floor -> overflow (Value.floor_div x y)
  | Div_ceil -> overflow (Value.ceil_div x y)
  | Min -> Ok (if Int64.compare x y <= 0 then x else y)
  | Max -> Ok (if Int64.compare x y >= 0 then x else y)

(* The evaluator. [candidate] is the candidate's id for error reports, or
   [None] when evaluating a context expression. Left operand before right;
   [And] and [Or] short-circuit, so the right operand is not evaluated, and
   its errors are not reported, when the left one decides the result. The
   filter laws depend on this order (docs/algebra-laws.md, F3). A lifted
   context expression ([Ctx]) is evaluated with the [Scope] value, so its
   errors also report no candidate. *)
let rec eval_in : type s c a.
    s -> string option -> c -> (s, c, a) t -> (a, Error.t) result =
 fun snap candidate cand e ->
  match e with
  | Int n -> Ok n
  | Bool b -> Ok b
  | Field f -> (
      match Feature.get f snap cand with
      | Some v -> Ok v
      | None ->
          Error
            (Error.Missing_feature
               { feature = Feature.Id.to_string (Feature.id f); candidate }))
  | Snapshot f -> (
      match Feature.get_snapshot f snap with
      | Some v -> Ok v
      | None ->
          Error
            (Error.Missing_feature
               {
                 feature = Feature.Id.to_string (Feature.snapshot_id f);
                 candidate = None;
               }))
  | Ctx inner -> eval_in snap None Scope inner
  | Arith (op, a, b) -> (
      match eval_in snap candidate cand a with
      | Error err -> Error err
      | Ok x -> (
          match eval_in snap candidate cand b with
          | Error err -> Error err
          | Ok y -> (
              match compute op x y with
              | Ok v -> Ok v
              | Error `Zero ->
                  Error
                    (Error.Division_by_zero { expr = to_string e; candidate })
              | Error `Overflow ->
                  Error (Error.Overflow { expr = to_string e; candidate }))))
  | Cmp (op, a, b) -> (
      match eval_in snap candidate cand a with
      | Error err -> Error err
      | Ok x -> (
          match eval_in snap candidate cand b with
          | Error err -> Error err
          | Ok y -> Ok (compare_with op x y)))
  | And (a, b) -> (
      match eval_in snap candidate cand a with
      | Error err -> Error err
      | Ok false -> Ok false
      | Ok true -> eval_in snap candidate cand b)
  | Or (a, b) -> (
      match eval_in snap candidate cand a with
      | Error err -> Error err
      | Ok true -> Ok true
      | Ok false -> eval_in snap candidate cand b)
  | Not a -> Result.map not (eval_in snap candidate cand a)
  (* Seed first (a context expression), then the bound. The candidate's
     identity, if any, makes draws for different candidates independent. *)
  | Uniform { seed; stream; bound } -> (
      match eval_in snap None Scope seed with
      | Error err -> Error err
      | Ok s -> (
          match eval_in snap candidate cand bound with
          | Error err -> Error err
          | Ok b -> (
              match Value.uniform ~seed:s ~stream ~candidate ~bound:b with
              | Some v -> Ok v
              | None ->
                  Error
                    (Error.Invalid_bound
                       { expr = to_string e; candidate; bound = b }))))

let eval snap ~id cand e = eval_in snap (Some id) cand e
let eval_ctx snap e = eval_in snap None Scope e
