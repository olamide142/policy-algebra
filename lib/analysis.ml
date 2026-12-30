(* Static arithmetic-safety and range analysis (ADR 0023; specification in
   docs/analysis.md). An abstract interpretation over Interval:

   - [abs] computes, for an expression and an abstract environment (the
     possible values of each feature), an abstract value that contains every
     value a successful evaluation can produce, and records one [node] per
     operation that can fail, with the status of each failure;
   - [assume] refines an environment by a Boolean expression's outcome: what
     must hold for evaluation to have produced that outcome;
   - [walk] follows a policy, refining the environment through filters and
     conditionals, and records each expression [site] with the conditions
     that lead to it;
   - [search] looks for a concrete witness at each site that may fail, and
     checks it with Expr.eval_with, the library's own evaluator.

   The verdict is Proven_safe only if every reachable node's checks are
   Impossible; Proven_unsafe only with a checked witness; otherwise
   Inconclusive. *)

module SM = Map.Make (String)

type fact = { range : Interval.t; missing : bool; origin : string }

type assumptions = {
  facts : fact SM.t;
  registry : Registry.t option;
  max_candidates : int option;
}

let key id = Feature.Id.to_string id

let unknown =
  {
    range = Interval.int64_range;
    missing = true;
    origin = "no contract (any value, may be missing)";
  }

let no_assumptions =
  { facts = SM.empty; registry = None; max_candidates = None }

let of_contract (c : Contract.t) =
  {
    range =
      (match c.range with
      | Some (lo, hi) -> Interval.range lo hi
      | None -> Interval.int64_range);
    missing = c.missing = Contract.May_be_missing;
    origin = "contract " ^ Contract.name c;
  }

let of_registry ?max_candidates r =
  { facts = SM.empty; registry = Some r; max_candidates }

let assume_feature id ?(missing = false) ?range ~origin a =
  let range =
    match range with
    | Some (lo, hi) -> Interval.range lo hi
    | None -> Interval.int64_range
  in
  { a with facts = SM.add (key id) { range; missing; origin } a.facts }

let assume_name name ?(missing = false) ?range ~origin a =
  let range =
    match range with
    | Some (lo, hi) -> Interval.range lo hi
    | None -> Interval.int64_range
  in
  { a with facts = SM.add name { range; missing; origin } a.facts }

let with_max_candidates n a = { a with max_candidates = Some n }

let base_fact a id =
  match SM.find_opt (key id) a.facts with
  | Some f -> f
  | None -> (
      match a.registry with
      | None -> unknown
      | Some r -> (
          match Registry.find r (key id) with
          | Some c -> of_contract c
          | None -> unknown))

(* ---- Abstract environments ---- *)

(* [Env m] maps a feature to its refined fact; features not in [m] have
   their assumed fact. [Unreachable] is the bottom element: no evaluation
   reaches this point. *)
type env = Unreachable | Env of (Feature.Id.t * fact) SM.t

let top_env = Env SM.empty

let lookup a env id =
  match env with
  | Unreachable ->
      { range = Interval.bot; missing = false; origin = "unreachable" }
  | Env m -> (
      match SM.find_opt (key id) m with
      | Some (_, f) -> f
      | None -> base_fact a id)

(* An empty range rules out every present value. The point is unreachable
   only if the feature cannot be missing either: a fact with an empty range
   that may be missing still admits the valuation where the feature is
   missing. Deciding on both fields makes [update] sound for every fact, not
   only for the facts today's callers build (Lean: [inEnv_update], no side
   condition). *)
let update env id f =
  match env with
  | Unreachable -> Unreachable
  | Env m ->
      if Interval.is_bot f.range && not f.missing then Unreachable
      else Env (SM.add (key id) (id, f) m)

let join_fact x y =
  {
    range = Interval.join x.range y.range;
    missing = x.missing || y.missing;
    origin =
      (if String.equal x.origin y.origin then x.origin else "join of branches");
  }

let join_env a e1 e2 =
  match (e1, e2) with
  | Unreachable, e | e, Unreachable -> e
  | Env m1, Env m2 ->
      Env
        (SM.merge
           (fun _ x y ->
             match (x, y) with
             | Some (id, f), Some (_, g) -> Some (id, join_fact f g)
             | Some (id, f), None | None, Some (id, f) ->
                 Some (id, join_fact f (base_fact a id))
             | None, None -> None)
           m1 m2)

(* ---- Abstract values ---- *)

type babs = { t : bool; f : bool }

(* A rational is abstracted by an integer interval containing its value
   (rounded outward), and intervals for its numerator and denominator in
   lowest terms. *)
type qabs = { value : Interval.t; num : Interval.t; den : Interval.t }

type _ abs =
  | A_int : Interval.t -> int64 abs
  | A_bool : babs -> bool abs
  | A_rat : qabs -> Value.Q.t abs

let int_of : int64 abs -> Interval.t = function
  | A_int i -> i
  | _ -> assert false

let bool_of : bool abs -> babs = function A_bool b -> b | _ -> assert false
let rat_of : Value.Q.t abs -> qabs = function A_rat q -> q | _ -> assert false
let no_bool = { t = false; f = false }

let babs_to_string b =
  match (b.t, b.f) with
  | true, true -> "true or false"
  | true, false -> "true"
  | false, true -> "false"
  | false, false -> "unreachable"

(* ---- Results ---- *)

type failure =
  | Overflow
  | Division_by_zero
  | Missing_value
  | Invalid_bound
  | Negative_cost
  | Negative_budget

type status = Impossible | Possible of string | Certain of string
type check = { failure : failure; status : status }

type node = {
  location : string;
  expr : string;
  value : string;
  width : int option;
  intermediate_width : int option;
  checks : check list;
  reachable : bool;
}

type witness = (string * string) list

type verdict =
  | Proven_safe
  | Proven_unsafe of {
      location : string;
      failure : failure;
      message : string;
      witness : witness;
    }
  | Inconclusive of string list

type report = {
  verdict : verdict;
  nodes : node list;
  width : int option;
  result : Interval.t option;
}

let failure_to_string = function
  | Overflow -> "overflow"
  | Division_by_zero -> "division by zero"
  | Missing_value -> "missing value"
  | Invalid_bound -> "invalid random bound"
  | Negative_cost -> "negative cost"
  | Negative_budget -> "negative budget"

(* ---- Checks ---- *)

let overflow_check exact =
  if Interval.within_int64 exact then Impossible
  else if Interval.outside_int64 exact then
    Certain
      (Printf.sprintf "the exact result %s is outside int64"
         (Interval.to_string exact))
  else
    Possible
      (Printf.sprintf "the exact result range %s exceeds int64"
         (Interval.to_string exact))

let zero_check d =
  if not (Interval.contains_zero d) then Impossible
  else if Interval.is_point_zero d then Certain "the divisor is always 0"
  else
    Possible
      (Printf.sprintf "the divisor range %s contains 0" (Interval.to_string d))

let max64 = Wide.of_int64 Int64.max_int

(* Sufficient for a rational result to be representable: the unreduced
   numerator and denominator have magnitude at most max_int. Reduction only
   shrinks them, so the reduced pair fits too. *)
let rational_check n d =
  let fits i =
    match Interval.magnitude i with
    | None -> true
    | Some m -> Wide.compare m max64 <= 0
  in
  if fits n && fits d then Impossible
  else
    Possible
      (Printf.sprintf
         "the unreduced result %s / %s may not fit; reducing it may or may not \
          bring it into range"
         (Interval.to_string n) (Interval.to_string d))

let nonneg_check what i =
  match Interval.lower i with
  | None -> Impossible
  | Some lo when Wide.sign lo >= 0 -> Impossible
  | Some _ -> (
      match Interval.upper i with
      | Some hi when Wide.sign hi < 0 ->
          Certain (Printf.sprintf "the %s is always negative" what)
      | _ ->
          Possible
            (Printf.sprintf "the %s range %s includes negative values" what
               (Interval.to_string i)))

let width2 a b =
  match (Interval.signed_width a, Interval.signed_width b) with
  | Some x, Some y -> Some (max x y)
  | x, None | None, x -> x

(* ---- Comparison ---- *)

(* Sound for exact intervals and for outward-rounded rational hulls alike:
   "may be true" fails only when the endpoints exclude it. *)
let cmp_abs op x y =
  match (x, y) with
  | Interval.Bot, _ | _, Interval.Bot -> no_bool
  | I (a, b), I (c, d) -> (
      let lt p q = Wide.compare p q < 0 and le p q = Wide.compare p q <= 0 in
      match op with
      | Expr.Lt -> { t = lt a d; f = le c b }
      | Le -> { t = le a d; f = lt c b }
      | Gt -> { t = lt c b; f = le a d }
      | Ge -> { t = le c b; f = lt a d }
      | Eq ->
          {
            t = not (Interval.is_bot (Interval.meet x y));
            f = not (Wide.equal a b && Wide.equal c d && Wide.equal a c);
          })

let negate : Expr.cmp -> Expr.cmp option = function
  | Lt -> Some Ge
  | Le -> Some Gt
  | Gt -> Some Le
  | Ge -> Some Lt
  | Eq -> None

let flip : Expr.cmp -> Expr.cmp = function
  | Lt -> Gt
  | Le -> Ge
  | Gt -> Lt
  | Ge -> Le
  | Eq -> Eq

(* The values of [x] for which [x op y] can hold, for some y in [y]. *)
let bound_for (op : Expr.cmp) y =
  match y with
  | Interval.Bot -> Interval.bot
  | I (c, d) -> (
      match op with
      | Lt -> Interval.at_most (Wide.pred d)
      | Le -> Interval.at_most d
      | Gt -> Interval.at_least (Wide.succ c)
      | Ge -> Interval.at_least c
      | Eq -> y)

(* ---- The abstract interpreter ---- *)

(* [widen] records the width of a value that has no node of its own (a
   literal, a min or max, a rounding, the cross products of a rational
   comparison), so that the reported datapath width covers every value the
   evaluation computes. *)
type cx = {
  a : assumptions;
  loc : string;
  record : (node -> unit) option;
  widen : int option -> unit;
}

let emit cx env ~expr ~value ~width ~iw checks =
  match cx.record with
  | None -> ()
  | Some r ->
      let reachable = env <> Unreachable in
      r
        {
          location = cx.loc;
          expr;
          value;
          width;
          intermediate_width = iw;
          checks =
            (if reachable then checks
             else List.map (fun c -> { c with status = Impossible }) checks);
          reachable;
        }

let feature_abs : type a. a Value.ty -> fact -> a abs =
 fun ty f ->
  match ty with
  | Value.Int -> A_int (Interval.clip64 f.range)
  | Value.Bool ->
      A_bool
        {
          t = Interval.mem Wide.one f.range;
          f = Interval.mem Wide.zero f.range;
        }

let read_feature : type a. cx -> env -> Feature.Id.t -> a Value.ty -> a abs =
 fun cx env id ty ->
  let f = lookup cx.a env id in
  let v = feature_abs ty f in
  let value =
    match v with
    | A_int i -> Interval.to_string i ^ " (" ^ f.origin ^ ")"
    | A_bool b -> babs_to_string b ^ " (" ^ f.origin ^ ")"
    | A_rat _ -> ""
  in
  emit cx env ~expr:(key id) ~value
    ~width:(match v with A_int i -> Interval.signed_width i | _ -> Some 1)
    ~iw:None
    [
      {
        failure = Missing_value;
        status = (if f.missing then Possible f.origin else Impossible);
      };
    ];
  v

let q_of_int i =
  {
    value = i;
    num = i;
    den = (if Interval.is_bot i then Interval.bot else Interval.point 1L);
  }

let around_zero = function
  | Interval.Bot -> Interval.bot
  | I (lo, hi) ->
      Interval.of_wide (Wide.min lo Wide.zero) (Wide.max hi Wide.zero)

(* Bounds on a reduced fraction from its unreduced numerator and
   denominator: reduction keeps the sign and shrinks the magnitude, and the
   denominator is positive. *)
let reduced_num n = Interval.clip64 (around_zero n)

let reduced_den d =
  match Interval.magnitude d with
  | None -> Interval.bot
  | Some m -> Interval.clip64 (Interval.of_wide Wide.one m)

let symmetric n =
  match Interval.magnitude n with
  | None -> Interval.bot
  | Some m -> Interval.clip64 (Interval.of_wide (Wide.neg m) m)

let qabs_bot = { value = Interval.bot; num = Interval.bot; den = Interval.bot }

let rat_op (op : Expr.rat_op) (x : qabs) (y : qabs) :
    qabs * check list * int option =
  if Interval.is_bot x.value || Interval.is_bot y.value then (qabs_bot, [], None)
  else
    let open Interval in
    match op with
    | Radd | Rsub ->
        let comb = if op = Radd then add else sub in
        let n = comb (mul x.num y.den) (mul y.num x.den)
        and d = mul x.den y.den in
        let num = reduced_num n in
        ( {
            value = meet (clip64 (comb x.value y.value)) (around_zero num);
            num;
            den = reduced_den d;
          },
          [ { failure = Overflow; status = rational_check n d } ],
          width2 n d )
    | Rmul ->
        let n = mul x.num y.num and d = mul x.den y.den in
        let num = reduced_num n in
        ( {
            value = meet (clip64 (mul x.value y.value)) (around_zero num);
            num;
            den = reduced_den d;
          },
          [ { failure = Overflow; status = rational_check n d } ],
          width2 n d )
    | Rdiv ->
        let zero = { failure = Division_by_zero; status = zero_check y.num } in
        if is_point_zero y.num then (qabs_bot, [ zero ], None)
        else
          let n = mul x.num y.den and d = mul x.den y.num in
          let num = symmetric n in
          let by_hull =
            if contains_zero y.value then int64_range
            else
              match
                ( lower (div Floor x.value y.value),
                  upper (div Ceil x.value y.value) )
              with
              | Some lo, Some hi -> clip64 (of_wide lo hi)
              | _ -> int64_range
          in
          ( { value = meet by_hull (around_zero num); num; den = reduced_den d },
            [ zero; { failure = Overflow; status = rational_check n d } ],
            width2 n d )
    | Rmin ->
        ( {
            value = min_ x.value y.value;
            num = join x.num y.num;
            den = join x.den y.den;
          },
          [],
          None )
    | Rmax ->
        ( {
            value = max_ x.value y.value;
            num = join x.num y.num;
            den = join x.den y.den;
          },
          [],
          None )

let rec abs : type s c a. cx -> env -> (s, c, a) Expr.t -> a abs =
 fun cx env e ->
  let unreachable = env = Unreachable in
  match e with
  | Expr.Int n ->
      let v = if unreachable then Interval.bot else Interval.point n in
      cx.widen (Interval.signed_width v);
      A_int v
  | Bool b -> A_bool (if unreachable then no_bool else { t = b; f = not b })
  | Field f -> read_feature cx env (Feature.id f) (Feature.ty f)
  | Snapshot f ->
      read_feature cx env (Feature.snapshot_id f) (Feature.snapshot_ty f)
  | Ctx inner -> abs cx env inner
  | Arith (op, l, r) ->
      let x = int_of (abs cx env l) in
      let y = int_of (abs cx env r) in
      let exact, checks =
        match op with
        | Add ->
            let v = Interval.add x y in
            (v, [ { failure = Overflow; status = overflow_check v } ])
        | Sub ->
            let v = Interval.sub x y in
            (v, [ { failure = Overflow; status = overflow_check v } ])
        | Mul ->
            let v = Interval.mul x y in
            (v, [ { failure = Overflow; status = overflow_check v } ])
        | Min -> (Interval.min_ x y, [])
        | Max -> (Interval.max_ x y, [])
        | Div_floor | Div_ceil ->
            let v = Interval.div (if op = Div_floor then Floor else Ceil) x y in
            ( v,
              [
                { failure = Division_by_zero; status = zero_check y };
                { failure = Overflow; status = overflow_check v };
              ] )
      in
      let v = Interval.clip64 exact in
      cx.widen (Interval.signed_width v);
      if checks <> [] then
        emit cx env ~expr:(Expr.to_string e) ~value:(Interval.to_string v)
          ~width:(Interval.signed_width v)
          ~iw:(Interval.signed_width exact)
          checks;
      A_int v
  | Cmp (op, l, r) ->
      let x = int_of (abs cx env l) in
      let y = int_of (abs cx env r) in
      A_bool (cmp_abs op x y)
  | And (l, r) ->
      let x = bool_of (abs cx env l) in
      let y = bool_of (abs cx (assume cx.a env l true) r) in
      A_bool { t = x.t && y.t; f = x.f || (x.t && y.f) }
  | Or (l, r) ->
      let x = bool_of (abs cx env l) in
      let y = bool_of (abs cx (assume cx.a env l false) r) in
      A_bool { t = x.t || (x.f && y.t); f = x.f && y.f }
  | Not inner ->
      let x = bool_of (abs cx env inner) in
      A_bool { t = x.f; f = x.t }
  | Uniform { seed; bound; _ } ->
      ignore (abs cx env seed);
      let b = int_of (abs cx env bound) in
      let status = nonneg_check "bound" (Interval.sub b (Interval.point 1L)) in
      let status =
        match status with
        | Impossible -> Impossible
        | Possible _ ->
            Possible
              (Printf.sprintf "the bound range %s includes values <= 0"
                 (Interval.to_string b))
        | Certain _ -> Certain "the bound is always <= 0"
      in
      let v =
        match Interval.upper (Interval.meet b (Interval.at_least Wide.one)) with
        | Some hi -> Interval.of_wide Wide.zero (Wide.pred hi)
        | None -> Interval.bot
      in
      emit cx env ~expr:(Expr.to_string e) ~value:(Interval.to_string v)
        ~width:(Interval.signed_width v) ~iw:None
        [ { failure = Invalid_bound; status } ];
      A_int v
  | Of_int inner -> A_rat (q_of_int (int_of (abs cx env inner)))
  | Rat_arith (op, l, r) ->
      let x = rat_of (abs cx env l) in
      let y = rat_of (abs cx env r) in
      let q, checks, iw = rat_op op x y in
      cx.widen (width2 q.num q.den);
      cx.widen iw;
      if checks <> [] then
        emit cx env ~expr:(Expr.to_string e)
          ~value:
            (Printf.sprintf "%s (numerator %s, denominator %s)"
               (Interval.to_string q.value)
               (Interval.to_string q.num) (Interval.to_string q.den))
          ~width:(width2 q.num q.den) ~iw checks;
      A_rat q
  | Rat_cmp (op, l, r) ->
      let x = rat_of (abs cx env l) in
      let y = rat_of (abs cx env r) in
      (* Compared exactly by cross-multiplication: n1 * d2 against n2 * d1. *)
      cx.widen (width2 (Interval.mul x.num y.den) (Interval.mul y.num x.den));
      A_bool (cmp_abs op x.value y.value)
  | Round (_, q) ->
      let x = rat_of (abs cx env q) in
      cx.widen (Interval.signed_width x.value);
      A_int x.value
  | Mul_div (rounding, l, m, r) ->
      let x = int_of (abs cx env l) in
      let y = int_of (abs cx env m) in
      let z = int_of (abs cx env r) in
      let p = Interval.mul x y in
      let exact = Interval.div rounding p z in
      let v = Interval.clip64 exact in
      emit cx env ~expr:(Expr.to_string e) ~value:(Interval.to_string v)
        ~width:(Interval.signed_width v) ~iw:(width2 p exact)
        [
          { failure = Division_by_zero; status = zero_check z };
          { failure = Overflow; status = overflow_check exact };
        ];
      A_int v

(* What must hold of the features for [e] to have evaluated to [truth]. Sound:
   every evaluation that reaches [e] in [env] and produces [truth] does so
   from feature values in the result. Assumes deterministic getters (A3): a
   feature read again later has the same value. *)
and assume : type s c. assumptions -> env -> (s, c, bool) Expr.t -> bool -> env
    =
 fun a env e truth ->
  let cx = { a; loc = ""; record = None; widen = ignore } in
  if env = Unreachable then Unreachable
  else
    match e with
    | Expr.Bool b -> if b = truth then env else Unreachable
    | Not x -> assume a env x (not truth)
    | And (x, y) ->
        if truth then assume a (assume a env x true) y true
        else
          join_env a (assume a env x false)
            (assume a (assume a env x true) y false)
    | Or (x, y) ->
        if truth then
          join_env a (assume a env x true)
            (assume a (assume a env x false) y true)
        else assume a (assume a env x false) y false
    | Ctx x -> assume a env x truth
    | Field f -> bool_leaf a env (Feature.id f) truth
    | Snapshot f -> bool_leaf a env (Feature.snapshot_id f) truth
    | Cmp (op, l, r) -> (
        (* Both operands were evaluated, so every feature they read was
           present. *)
        let env = present a env (Expr.dependencies l @ Expr.dependencies r) in
        let x = int_of (abs cx env l) and y = int_of (abs cx env r) in
        let b = cmp_abs op x y in
        if (truth && not b.t) || ((not truth) && not b.f) then Unreachable
        else
          let op = if truth then Some op else negate op in
          match op with
          | None -> env
          | Some op ->
              let cond = Expr.to_string e in
              let env = refine_leaf a env l (bound_for op y) cond in
              refine_leaf a env r (bound_for (flip op) x) cond)
    | Rat_cmp (op, l, r) ->
        let env = present a env (Expr.dependencies l @ Expr.dependencies r) in
        let x = rat_of (abs cx env l) and y = rat_of (abs cx env r) in
        let b = cmp_abs op x.value y.value in
        if (truth && not b.t) || ((not truth) && not b.f) then Unreachable
        else env
    | _ -> env

and present a env deps =
  List.fold_left
    (fun env (id, _) ->
      let f = lookup a env id in
      if f.missing then update env id { f with missing = false } else env)
    env deps

and bool_leaf a env id truth =
  let f = lookup a env id in
  update env id
    {
      range = Interval.meet f.range (Interval.point (if truth then 1L else 0L));
      missing = false;
      origin = f.origin;
    }

and refine_leaf : type s c.
    assumptions -> env -> (s, c, int64) Expr.t -> Interval.t -> string -> env =
 fun a env e bound cond ->
  let leaf : Feature.Id.t option =
    let rec go : type c. (s, c, int64) Expr.t -> Feature.Id.t option = function
      | Expr.Field f -> Some (Feature.id f)
      | Snapshot f -> Some (Feature.snapshot_id f)
      | Ctx inner -> go inner
      | _ -> None
    in
    go e
  in
  match leaf with
  | None -> env
  | Some id ->
      let f = lookup a env id in
      let range = Interval.meet f.range bound in
      if Interval.equal range f.range then env
      else
        update env id
          { f with range; origin = f.origin ^ "; refined by " ^ cond }

(* ---- Policies ---- *)

type 's cond = Cond : ('s, 'c, bool) Expr.t * bool -> 's cond

type 's site =
  | Site : {
      location : string;
      expr : ('s, 'c, 'a) Expr.t;
      post : 'a -> (failure * string) option;
      path : 's cond list option;
      env : env;
    }
      -> 's site

type 's state = {
  st_a : assumptions;
  mutable nodes : node list;
  mutable sites : 's site list;
  mutable extra_width : int option;
}

let no_post _ = None

let max_width a b =
  match (a, b) with None, w | w, None -> w | Some x, Some y -> Some (max x y)

(* Only reachable values count. *)
let widen st env w =
  if env <> Unreachable then st.extra_width <- max_width st.extra_width w

let site : type s c a.
    s state ->
    env ->
    s cond list option ->
    string ->
    ?post:(a -> (failure * string) option) ->
    (s, c, a) Expr.t ->
    a abs =
 fun st env path location ?(post = no_post) e ->
  let cx =
    {
      a = st.st_a;
      loc = location;
      record = Some (fun n -> st.nodes <- n :: st.nodes);
      widen = widen st env;
    }
  in
  let v = abs cx env e in
  st.sites <- Site { location; expr = e; post; path; env } :: st.sites;
  v

let implicit st env ~location ~expr ~value ~width check =
  let cx =
    {
      a = st.st_a;
      loc = location;
      record = Some (fun n -> st.nodes <- n :: st.nodes);
      widen = widen st env;
    }
  in
  emit cx env ~expr ~value ~width ~iw:width [ check ]

(* A non-negative amount (a cost or a budget): the evaluator fails if the
   value is negative. *)
let nonneg_site st env path location failure what e =
  let v =
    int_of
      (site st env path location
         ~post:(fun v ->
           if Int64.compare v 0L < 0 then
             Some (failure, Printf.sprintf "%s %Ld < 0" what v)
           else None)
         e)
  in
  implicit st env ~location
    ~expr:(Expr.to_string e ^ " >= 0")
    ~value:(Interval.to_string v) ~width:(Interval.signed_width v)
    { failure; status = nonneg_check what v }

let members_path : type a c s.
    (a, c) Policy.members -> s cond list option -> s cond list option =
 fun m path ->
  match m with
  | Policy.Of_set | Of_ranked | Of_selection -> path
  | Of_allocation | Of_packing -> None

(* [env] holds of the members; [cenv] of the snapshot, for the default of
   [min_of] / [max_of], which is a context expression. *)
let aggregate : type s c.
    s state ->
    env ->
    env ->
    s cond list option ->
    string ->
    (s, c) Policy.aggregate ->
    unit =
 fun st env cenv path location agg ->
  match agg with
  | Policy.Count -> ()
  | Sum e ->
      let x = int_of (site st env path location e) in
      let total, status =
        match st.st_a.max_candidates with
        | _ when Interval.equal x (Interval.point 0L) || Interval.is_bot x ->
            (Interval.clip64 x, Impossible)
        | None ->
            ( Interval.int64_range,
              Possible
                "the number of candidates is unbounded (no max_candidates)" )
        | Some n ->
            (* A partial sum of k <= n values in [lo, hi] lies in
               [k lo, k hi], so in x * [0, n]. *)
            let s = Interval.mul x (Interval.range 0L (Int64.of_int n)) in
            (Interval.clip64 s, overflow_check s)
      in
      implicit st env ~location
        ~expr:("sum " ^ Expr.to_string e)
        ~value:(Interval.to_string total)
        ~width:(Interval.signed_width total)
        { failure = Overflow; status }
  | Min_or (e, d) | Max_or (e, d) ->
      ignore (site st env path location e);
      ignore (site st cenv path (location ^ " default") d)

let keys_sites : type s c.
    s state ->
    env ->
    s cond list option ->
    string ->
    (s, c) Policy.key list ->
    unit =
 fun st env path name keys ->
  List.iteri
    (fun i (k : _ Policy.key) ->
      let q =
        rat_of (site st env path (Printf.sprintf "%s %d" name (i + 1)) k.expr)
      in
      (* Ranked compares two keys by cross-multiplication. *)
      widen st env (Interval.signed_width (Interval.mul q.num q.den)))
    keys

(* Two environments (ADR 0025):
   - [env] holds of every candidate that reaches this stage. A filter refines
     it, since a candidate past [filter p] satisfied [p].
   - [cenv] holds of the snapshot. Context expressions (budgets, pack limits,
     [compute], [if_] conditions, [min_of]/[max_of] defaults, [require]
     thresholds) are analysed under it. A filter does not refine it: a context
     expression is evaluated whether or not any candidate passed the filter.
   One environment for both was unsound (counterexample C18, test AN20):
   [filter (cap <= 10) >>> compute (cap + (max_int - 10))] was proven safe and
   overflows when no candidate is left. An [if_] condition is a context
   expression; it refines both environments, since a candidate's snapshot
   features are the snapshot's. *)
let rec walk : type s a b.
    s state ->
    env ->
    env ->
    s cond list option ->
    string ->
    (s, a, b) Policy.t ->
    env * env * s cond list option =
 fun st env cenv path loc p ->
  let at name = if loc = "" then name else loc ^ " / " ^ name in
  let add c = Option.map (fun ps -> ps @ [ c ]) path in
  match p with
  | Policy.Id | Fst | Snd | Accept | Reject _ -> (env, cenv, path)
  | Take k -> (env, cenv, if k >= 1 then path else None)
  | Then (p, q) ->
      let env, cenv, path = walk st env cenv path loc p in
      walk st env cenv path loc q
  | Filter e ->
      ignore (site st env path (at "filter") e);
      (assume st.st_a env e true, cenv, add (Cond (e, true)))
  | Rank keys ->
      keys_sites st env path (at "rank key") keys;
      (env, cenv, path)
  | Best keys ->
      keys_sites st env path (at "best key") keys;
      (env, cenv, path)
  | Greedy_pack { cost; budget } ->
      nonneg_site st cenv path (at "greedy_pack budget") Negative_budget
        "budget" budget;
      nonneg_site st env path (at "greedy_pack cost") Negative_cost "cost" cost;
      (env, cenv, None)
  | Pack resources ->
      List.iter
        (fun (r : _ Policy.resource) ->
          nonneg_site st cenv path
            (at ("pack limit " ^ r.resource))
            Negative_budget "limit" r.limit;
          nonneg_site st env path
            (at ("pack demand " ^ r.resource))
            Negative_cost "demand" r.demand)
        resources;
      (env, cenv, None)
  | If (c, then_, else_) -> (
      ignore (site st cenv path (at "if condition") c);
      let e1, c1, p1 =
        walk st
          (assume st.st_a env c true)
          (assume st.st_a cenv c true)
          (add (Cond (c, true)))
          (at "then") then_
      in
      let e2, c2, p2 =
        walk st
          (assume st.st_a env c false)
          (assume st.st_a cenv c false)
          (add (Cond (c, false)))
          (at "else") else_
      in
      ( join_env st.st_a e1 e2,
        join_env st.st_a c1 c2,
        match p1 with Some _ -> p1 | None -> p2 ))
  | Both (x, y) ->
      let e1, c1, _ = walk st env cenv path (at "both 1") x in
      let e2, c2, _ = walk st env cenv path (at "both 2") y in
      (join_env st.st_a e1 e2, join_env st.st_a c1 c2, None)
  | Guard e ->
      ignore (site st env path (at "guard") e);
      (env, cenv, path)
  | Compute e ->
      ignore (site st cenv path (at "compute") e);
      (env, cenv, path)
  | Aggregate (m, agg) ->
      aggregate st env cenv (members_path m path) (at "aggregate") agg;
      (env, cenv, path)
  | Require (m, agg, _, threshold) ->
      aggregate st env cenv (members_path m path) (at "require") agg;
      ignore (site st cenv path (at "require threshold") threshold);
      (env, cenv, path)

(* ---- Witnesses ---- *)

let witness_lookup (w : witness) : ('s, 'c) Expr.lookup =
  let get : type a. Feature.Id.t -> a Value.ty -> a option =
   fun id ty ->
    match List.assoc_opt (key id) w with
    | None | Some "missing" -> None
    | Some s -> (
        match ty with
        | Value.Int -> Int64.of_string_opt s
        | Value.Bool -> bool_of_string_opt s)
  in
  {
    field = (fun f -> get (Feature.id f) (Feature.ty f));
    snapshot = (fun f -> get (Feature.snapshot_id f) (Feature.snapshot_ty f));
    scope_field = (fun f -> get (Feature.id f) (Feature.ty f));
  }

(* Candidate values for one feature: the ends of its range and a few
   boundary values inside it, then "missing" if allowed. *)
let candidates a env ((id : Feature.Id.t), _) =
  let f = lookup a env id in
  let present =
    if String.equal id.ty "bool" then
      List.filter_map
        (fun (v, s) ->
          if Interval.mem (Wide.of_int64 v) f.range then Some s else None)
        [ (1L, "true"); (0L, "false") ]
    else
      match Interval.clip64 f.range with
      | Bot -> []
      | I (lo, hi) ->
          let mid = Wide.div_round Floor (Wide.add lo hi) (Wide.of_int64 2L) in
          let pts =
            [
              lo;
              hi;
              Wide.zero;
              Wide.one;
              Wide.neg Wide.one;
              Wide.succ lo;
              Wide.pred hi;
              mid;
            ]
          in
          List.sort_uniq String.compare
            (List.filter_map
               (fun x ->
                 if Interval.mem x f.range then
                   Option.map Int64.to_string (Wide.to_int64 x)
                 else None)
               pts)
          |> fun l ->
          (* keep the range ends first *)
          let ends =
            List.filter_map
              (fun x -> Option.map Int64.to_string (Wide.to_int64 x))
              [ lo; hi ]
          in
          List.sort_uniq String.compare ends
          @ List.filter (fun s -> not (List.mem s ends)) l
  in
  (key id, present @ if f.missing then [ "missing" ] else [])

let budget = 4096

(* Shrink the candidate lists, longest first, until the product is small. *)
let rec trim lists =
  let size =
    List.fold_left (fun acc (_, l) -> acc * max 1 (List.length l)) 1 lists
  in
  if size <= budget then lists
  else
    let longest =
      List.fold_left (fun m (_, l) -> max m (List.length l)) 0 lists
    in
    let cut = ref false in
    trim
      (List.map
         (fun (k, l) ->
           if (not !cut) && List.length l = longest && longest > 1 then (
             cut := true;
             (k, List.filteri (fun i _ -> i < longest - 1) l))
           else (k, l))
         lists)

let rec product = function
  | [] -> [ [] ]
  | (k, vs) :: rest ->
      let tails = product rest in
      List.concat_map (fun v -> List.map (fun t -> (k, v) :: t) tails) vs

let classify (e : Error.t) =
  match e with
  | Overflow _ -> Some Overflow
  | Division_by_zero _ -> Some Division_by_zero
  | Missing_feature _ -> Some Missing_value
  | Invalid_bound _ -> Some Invalid_bound
  | _ -> None

let cond_deps : type s. s cond -> (Feature.Id.t * Feature.dependency) list =
  function
  | Cond (e, _) -> Expr.dependencies e

let search : type s. assumptions -> s site -> verdict option =
 fun a (Site s) ->
  match s.path with
  | None -> None
  | Some _ when s.env = Unreachable -> None
  | Some conds ->
      let deps = Expr.dependencies s.expr @ List.concat_map cond_deps conds in
      let seen = Hashtbl.create 8 in
      let deps =
        List.filter
          (fun (id, _) ->
            if Hashtbl.mem seen (key id) then false
            else (
              Hashtbl.add seen (key id) ();
              true))
          deps
      in
      let lists = trim (List.map (candidates a s.env) deps) in
      let holds w =
        List.for_all
          (fun (Cond (e, b)) ->
            Expr.eval_with (witness_lookup w) ~id:(Some "witness") e = Ok b)
          conds
      in
      List.find_map
        (fun w ->
          if not (holds w) then None
          else
            match
              Expr.eval_with (witness_lookup w) ~id:(Some "witness") s.expr
            with
            | Error err -> (
                match classify err with
                | Some failure ->
                    Some
                      (Proven_unsafe
                         {
                           location = s.location;
                           failure;
                           message = Error.to_string err;
                           witness = w;
                         })
                | None -> None)
            | Ok v -> (
                match s.post v with
                | Some (failure, message) ->
                    Some
                      (Proven_unsafe
                         {
                           location = s.location;
                           failure;
                           message;
                           witness = w;
                         })
                | None -> None))
        (product lists)

(* ---- Verdicts and reports ---- *)

let open_checks nodes =
  List.concat_map
    (fun n ->
      if not n.reachable then []
      else
        List.filter_map
          (fun c ->
            match c.status with
            | Impossible -> None
            | Possible why | Certain why -> Some (n, c, why))
          n.checks)
    nodes

let finish ?result st =
  let nodes = List.rev st.nodes and sites = List.rev st.sites in
  let width =
    List.fold_left
      (fun acc n ->
        if not n.reachable then acc
        else List.fold_left max_width acc [ n.width; n.intermediate_width ])
      st.extra_width nodes
  in
  let open_ = open_checks nodes in
  let verdict =
    if open_ = [] then Proven_safe
    else
      let failing_locations = List.map (fun (n, _, _) -> n.location) open_ in
      match
        List.find_map
          (fun (Site s as site) ->
            if List.mem s.location failing_locations then search st.st_a site
            else None)
          sites
      with
      | Some v -> v
      | None ->
          Inconclusive
            (List.map
               (fun (n, c, why) ->
                 Printf.sprintf "%s: %s: %s %s (%s)" n.location n.expr
                   (failure_to_string c.failure)
                   (match c.status with
                   | Certain _ -> "whenever reached"
                   | _ -> "possible")
                   why)
               open_)
  in
  { verdict; nodes; width; result }

let range_of : type a. a abs -> Interval.t option = function
  | A_int i -> Some i
  | A_rat q -> Some q.value
  | A_bool _ -> None

let expr a e =
  let st = { st_a = a; nodes = []; sites = []; extra_width = None } in
  let v = site st top_env (Some []) "expr" e in
  finish ?result:(range_of v) st

let policy a p =
  let st = { st_a = a; nodes = []; sites = []; extra_width = None } in
  ignore (walk st top_env top_env (Some []) "" p);
  finish st

let required_checks (r : report) =
  List.map
    (fun (n, c, _) -> (n.location, n.expr, c.failure))
    (open_checks r.nodes)

let verdict_to_string = function
  | Proven_safe -> "proven safe"
  | Proven_unsafe { location; failure; message; witness } ->
      Printf.sprintf "proven unsafe: %s at %s (%s) with %s"
        (failure_to_string failure)
        location message
        (String.concat ", " (List.map (fun (k, v) -> k ^ " = " ^ v) witness))
  | Inconclusive reasons ->
      Printf.sprintf "inconclusive (%d open checks)" (List.length reasons)

let status_to_string = function
  | Impossible -> "impossible"
  | Possible why -> "possible: " ^ why
  | Certain why -> "whenever reached: " ^ why

let explain (r : report) =
  let b = Buffer.create 256 in
  let line fmt =
    Printf.ksprintf
      (fun s ->
        Buffer.add_string b s;
        Buffer.add_char b '\n')
      fmt
  in
  line "verdict: %s" (verdict_to_string r.verdict);
  (match r.verdict with
  | Inconclusive reasons -> List.iter (line "  open: %s") reasons
  | _ -> ());
  line "width: %s"
    (match r.width with
    | Some w -> Printf.sprintf "%d bits" w
    | None -> "nothing reachable");
  List.iter
    (fun n ->
      line "%s: %s  in %s%s%s%s" n.location n.expr n.value
        (match n.width with
        | Some w -> Printf.sprintf "  [%d bits" w
        | None -> "  [")
        (match n.intermediate_width with
        | Some w when Some w <> n.width -> Printf.sprintf ", intermediate %d" w
        | _ -> "")
        (if n.reachable then "]" else "] unreachable");
      List.iter
        (fun c ->
          line "    %s: %s"
            (failure_to_string c.failure)
            (status_to_string c.status))
        n.checks)
    r.nodes;
  Buffer.contents b

(* ---- Memory invariants (ADR 0023 §5) ---- *)

type invariant = {
  cell : string;
  written : Interval.t;
  assumed : Interval.t;
  preserved : bool;
}

type transition_report = {
  safety : report;
  invariants : invariant list;
  inductive : bool;
}

let register_id r = Feature.snapshot_id (Env.register r)
let table_id t = Feature.id (Env.table t ~id:(fun _ -> "") ~default:None)

(* Walk a transition as the evaluator does (seq reads the memory its first
   part proposed), recording each written cell's range. After a write the
   cell's fact is the join of its old fact and the written range: the write
   may not happen (when_), and the old value stays otherwise. *)
let rec walk_transition : type s m c.
    (s, m, c) Env.t state ->
    env ->
    (s, m, c) Env.t cond list option ->
    string ->
    (s, m, c) Transition.t ->
    invariant list ref ->
    env =
 fun st env path loc t acc ->
  let write id cell e_range =
    let f = lookup st.st_a env id in
    let assumed = (base_fact st.st_a id).range in
    if env <> Unreachable then
      acc :=
        {
          cell;
          written = e_range;
          assumed;
          preserved = Interval.subset e_range assumed;
        }
        :: !acc;
    update env id { f with range = Interval.join f.range e_range }
  in
  match t with
  | Transition.Set (r, e) ->
      let v =
        int_of (site st env path (loc ^ "set " ^ Memory.register_name r) e)
      in
      write (register_id r) (Memory.register_name r) v
  | Set_each (tb, e) ->
      let v =
        int_of (site st env None (loc ^ "set_each " ^ Memory.table_name tb) e)
      in
      write (table_id tb) (Memory.table_name tb) v
  | When (c, t) ->
      ignore (site st env path (loc ^ "when") c);
      let inner =
        walk_transition st
          (assume st.st_a env c true)
          (Option.map (fun ps -> ps @ [ Cond (c, true) ]) path)
          loc t acc
      in
      join_env st.st_a env inner
  | All ts ->
      (* Every part reads the same memory; the result has every write. *)
      List.fold_left
        (fun out t ->
          let after = walk_transition st env path loc t acc in
          match (out, after) with
          | Unreachable, _ | _, Unreachable -> Unreachable
          | Env _, Env m ->
              SM.fold
                (fun _ (id, f) out ->
                  update out id (join_fact (lookup st.st_a out id) f))
                m out)
        env ts
  | Seq (a, b) ->
      let env = walk_transition st env path loc a acc in
      walk_transition st env None loc b acc

let transition a t =
  let st = { st_a = a; nodes = []; sites = []; extra_width = None } in
  let acc = ref [] in
  ignore (walk_transition st top_env (Some []) "" t acc);
  let invariants = List.rev !acc in
  {
    safety = finish st;
    invariants;
    inductive = List.for_all (fun i -> i.preserved) invariants;
  }

let stateful a (p : _ Stateful.t) =
  (policy a p.decide, transition a p.transition, transition a p.on_event)

let invariant_to_string i =
  Printf.sprintf "%s: writes %s, assumed %s: %s" i.cell
    (Interval.to_string i.written)
    (Interval.to_string i.assumed)
    (if i.preserved then "preserved" else "not shown")
