(* Typed expressions. See expr.mli for the evaluation-order and unit rules.

   Both expression types are GADTs: each constructor states the value type it
   produces (for example [Cmp] always produces [bool]), so an ill-typed
   expression such as a Boolean used as a rank key cannot be built. In the
   interface the types are [private]: other modules can match on them but
   must build them with the functions below.

   Functions that recurse over these types are annotated
   [type s c a. ... -> ...] (locally abstract types). That lets each branch
   refine ['a] differently (to [int64] for [Int], to [bool] for [Cmp]), which
   an ordinary polymorphic annotation does not allow. *)

type cmp = Lt | Le | Eq | Ge | Gt

type ('s, 'a) ctx =
  | Ctx_int : int64 -> ('s, int64) ctx
  | Ctx_field : ('s, 'a) Feature.snapshot -> ('s, 'a) ctx

type ('s, 'c, 'a) t =
  | Int : int64 -> ('s, 'c, int64) t
  | Bool : bool -> ('s, 'c, bool) t
  | Field : ('s, 'c, 'a) Feature.t -> ('s, 'c, 'a) t
  | Ctx : ('s, 'a) ctx -> ('s, 'c, 'a) t
  | Cmp : cmp * ('s, 'c, int64) t * ('s, 'c, int64) t -> ('s, 'c, bool) t
  | And : ('s, 'c, bool) t * ('s, 'c, bool) t -> ('s, 'c, bool) t
  | Or : ('s, 'c, bool) t * ('s, 'c, bool) t -> ('s, 'c, bool) t
  | Not : ('s, 'c, bool) t -> ('s, 'c, bool) t

(* Smart constructors: total, one per constructor, plus derived forms such as
   [in_range]. Validation happens later, in [Check]. *)
let ctx_int n = Ctx_int n
let ctx_field f = Ctx_field f
let int n = Int n
let bool b = Bool b
let true_ = Bool true
let false_ = Bool false
let field f = Field f
let ctx c = Ctx c
let snapshot f = Ctx (Ctx_field f)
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

(* Unit of an expression, for [Check]. Literals return [None]: they have no
   unit of their own and adopt the unit of whatever they are compared with.
   Boolean expressions have no unit either. *)
let ctx_measure : type s a. (s, a) ctx -> Value.Measure.t option = function
  | Ctx_int _ -> None
  | Ctx_field f -> Some (Feature.snapshot_measure f)

let measure : type s c a. (s, c, a) t -> Value.Measure.t option = function
  | Field f -> Some (Feature.measure f)
  | Ctx c -> ctx_measure c
  | Int _ | Bool _ | Cmp _ | And _ | Or _ | Not _ -> None

let cmp_to_string = function
  | Lt -> "<"
  | Le -> "<="
  | Eq -> "="
  | Ge -> ">="
  | Gt -> ">"

let ctx_to_string : type s a. (s, a) ctx -> string = function
  | Ctx_int n -> Int64.to_string n
  | Ctx_field f -> Feature.snapshot_name f

let rec to_string : type s c a. (s, c, a) t -> string = function
  | Int n -> Int64.to_string n
  | Bool b -> string_of_bool b
  | Field f -> Feature.name f
  | Ctx c -> ctx_to_string c
  | Cmp (op, a, b) ->
      Printf.sprintf "%s %s %s" (to_string a) (cmp_to_string op) (to_string b)
  | And (a, b) -> Printf.sprintf "(%s && %s)" (to_string a) (to_string b)
  | Or (a, b) -> Printf.sprintf "(%s || %s)" (to_string a) (to_string b)
  | Not a -> Printf.sprintf "not(%s)" (to_string a)

let ctx_features : type s a. (s, a) ctx -> Feature.Id.t list = function
  | Ctx_int _ -> []
  | Ctx_field f -> [ Feature.snapshot_id f ]

(* Every feature read, in evaluation order, with repetitions. [Check] uses the
   repetitions to detect one name declared with different metadata. *)
let rec features : type s c a. (s, c, a) t -> Feature.Id.t list = function
  | Int _ | Bool _ -> []
  | Field f -> [ Feature.id f ]
  | Ctx c -> ctx_features c
  | Cmp (_, a, b) -> features a @ features b
  | And (a, b) -> features a @ features b
  | Or (a, b) -> features a @ features b
  | Not a -> features a

let eval_ctx : type s a. s -> (s, a) ctx -> (a, Error.t) result =
 fun snap -> function
  | Ctx_int n -> Ok n
  | Ctx_field f -> (
      match Feature.get_snapshot f snap with
      | Some v -> Ok v
      | None ->
          Error
            (Error.Missing_feature
               {
                 feature = Feature.Id.to_string (Feature.snapshot_id f);
                 candidate = None;
               }))

(* Comparisons go through Int64.compare; nothing is subtracted, so no
   comparison can overflow. *)
let apply op x y =
  let c = Int64.compare x y in
  match op with
  | Lt -> c < 0
  | Le -> c <= 0
  | Eq -> c = 0
  | Ge -> c >= 0
  | Gt -> c > 0

(* Left operand before right. [And] and [Or] short-circuit, so the right
   operand is not evaluated, and its errors are not reported, when the left
   one decides the result. The filter laws depend on this order (see
   docs/algebra-laws.md, F3). [id] is used only in error messages. *)
let rec eval : type s c a.
    s -> id:string -> c -> (s, c, a) t -> (a, Error.t) result =
 fun snap ~id cand e ->
  match e with
  | Int n -> Ok n
  | Bool b -> Ok b
  | Field f -> (
      match Feature.get f snap cand with
      | Some v -> Ok v
      | None ->
          Error
            (Error.Missing_feature
               {
                 feature = Feature.Id.to_string (Feature.id f);
                 candidate = Some id;
               }))
  | Ctx c -> eval_ctx snap c
  | Cmp (op, a, b) -> (
      match eval snap ~id cand a with
      | Error err -> Error err
      | Ok x -> (
          match eval snap ~id cand b with
          | Error err -> Error err
          | Ok y -> Ok (apply op x y)))
  | And (a, b) -> (
      match eval snap ~id cand a with
      | Error err -> Error err
      | Ok false -> Ok false
      | Ok true -> eval snap ~id cand b)
  | Or (a, b) -> (
      match eval snap ~id cand a with
      | Error err -> Error err
      | Ok true -> Ok true
      | Ok false -> eval snap ~id cand b)
  | Not a -> Result.map not (eval snap ~id cand a)
