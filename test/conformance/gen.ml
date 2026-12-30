(* Conformance case generator (docs/formal/conformance.md).

   Usage: gen.exe [--seed N] [--count N] > cases.json

   Runs the OCaml implementation on seeded cases and writes JSON. The Lean
   model (formal/Conformance.lean, `lake exe conformance`) recomputes every
   case from its inputs and compares. With the same seed and count, the output
   is byte-for-byte the same.

   Case kinds:
   - "arith": a checked 64-bit operation (Value.checked_*, floor_div,
     ceil_div) on boundary and random operands;
   - "muldiv": Value.mul_div with each rounding;
   - "rat": a rational operation (Value.Q) on reduced operands;
   - "round": Value.Q.round with each rounding;
   - "expr": a random integer, Boolean or rational expression over features
     [a] and [b], with facts (ranges, possibly missing) and a valuation: the
     evaluator's result and the analysis's checks, result interval and width;
   - "trans": a random transition over registers [a], [b], [c]: the memory
     after it, or its error;
   - "policy": a random typed policy (filters, ranking, take, best, greedy
     and multi-resource packing, if_, both, fst/snd, guard, accept, reject,
     compute, aggregates, require) over candidates with integer and Boolean
     features, possibly missing: its output or its error;
   - "stateful": a random composition (par, seq) of stateful policies whose
     decision and event transitions write registers and a table: the
     decision and memory after a step, and the memory after an event;
   - "uniform": Value.uniform (and its hashes) on boundary seeds, streams,
     candidates and bounds, for bit-exact replay.

   Integers are written as decimal strings: analysis bounds can exceed 64 bits.
   Random draws inside expressions (Expr.uniform) are excluded there: the
   Lean expression model abstracts the draw. The draw function itself is
   compared bit for bit by the "uniform" cases. *)

open Policy_algebra
module G = QCheck.Gen
module A = Analysis

let i64 n = `String (Int64.to_string n)
let wide w = `String (Wide.to_string w)

(* ---------- Operands ---------- *)

let boundary =
  [
    Int64.min_int;
    Int64.succ Int64.min_int;
    -0x100000000L;
    -0x80000000L;
    -1000L;
    -3L;
    -2L;
    -1L;
    0L;
    1L;
    2L;
    3L;
    7L;
    1000L;
    0x7FFFFFFFL;
    0x80000000L;
    0x100000000L;
    0x3FFFFFFFFFFFFFFFL;
    0x4000000000000000L;
    Int64.pred Int64.max_int;
    Int64.max_int;
  ]

let operand =
  G.oneof_weighted
    [
      (3, G.oneof_list boundary);
      (3, G.map Int64.of_int (G.int_range (-50) 50));
      (2, G.map Int64.of_int G.int);
      (1, G.int64);
    ]

let arith_name = function
  | Expr.Add -> "add"
  | Sub -> "sub"
  | Min -> "min"
  | Max -> "max"
  | Mul -> "mul"
  | Div_floor -> "div_floor"
  | Div_ceil -> "div_ceil"

let rat_name = function
  | Expr.Radd -> "add"
  | Rsub -> "sub"
  | Rmul -> "mul"
  | Rdiv -> "div"
  | Rmin -> "min"
  | Rmax -> "max"

let rounding_name = function
  | Value.Floor -> "floor"
  | Ceil -> "ceil"
  | Half_even -> "half_even"

let cmp_name = function
  | Expr.Lt -> "lt"
  | Le -> "le"
  | Eq -> "eq"
  | Ge -> "ge"
  | Gt -> "gt"

let arith_ops = Expr.[ Add; Sub; Min; Max; Mul; Div_floor; Div_ceil ]
let rat_ops = Expr.[ Radd; Rsub; Rmul; Rdiv; Rmin; Rmax ]
let roundings = Value.[ Floor; Ceil; Half_even ]

let apply_arith op x y =
  match op with
  | Expr.Add -> Value.checked_add x y
  | Sub -> Value.checked_sub x y
  | Min -> Some (min x y)
  | Max -> Some (max x y)
  | Mul -> Value.checked_mul x y
  | Div_floor -> Value.floor_div x y
  | Div_ceil -> Value.ceil_div x y

(* A failing checked operation is [None]; the model distinguishes a zero
   divisor (tested first) from overflow, so the generator does too. *)
let int_result op y = function
  | Some v -> `Assoc [ ("ok", i64 v) ]
  | None ->
      let k =
        match op with
        | (Expr.Div_floor | Div_ceil) when y = 0L -> "div_zero"
        | _ -> "overflow"
      in
      `Assoc [ ("err", `String k) ]

let q_json q = `List [ i64 (Value.Q.num q); i64 (Value.Q.den q) ]

let rational =
  G.map2
    (fun n d -> (n, d))
    operand
    (G.oneof_weighted
       [
         (3, G.oneof_list [ 1L; 2L; 3L; 7L; 1000L; Int64.max_int; -1L ]);
         (2, operand);
       ])

let rec gen_q st =
  let n, d = rational st in
  match Value.Q.make n d with Some q -> q | None -> gen_q st

(* ---------- Expressions ---------- *)

type ie =
  | A_
  | B_
  | Lit of int64
  | Op of Expr.arith * ie * ie
  | Md of Value.rounding * ie * ie * ie
  | Rnd of Value.rounding * qe

and qe = Of of ie | Ratio of ie * ie | Qop of Expr.rat_op * qe * qe

type be =
  | Blit of bool
  | Cmp of Expr.cmp * ie * ie
  | And of be * be
  | Or of be * be
  | Not of be
  | Rcmp of Expr.cmp * qe * qe

type snap = unit
type item = { a : int64 option; b : int64 option }

let feature name get =
  Feature.candidate ~purity:Pure ~namespace:"conf" ~name ~ty:Value.Int
    ~measure:Value.Measure.Unitless (fun (_ : snap) (it : item) -> get it)

let fa = feature "a" (fun it -> it.a)
let fb = feature "b" (fun it -> it.b)

let rec to_i : ie -> (snap, item, int64) Expr.t = function
  | A_ -> Expr.field fa
  | B_ -> Expr.field fb
  | Lit n -> Expr.int n
  | Op (op, x, y) -> Expr.arith op (to_i x) (to_i y)
  | Md (r, x, y, z) -> Expr.mul_div ~rounding:r (to_i x) (to_i y) (to_i z)
  | Rnd (r, q) -> Expr.Rat.round ~rounding:r (to_q q)

and to_q = function
  | Of x -> Expr.Rat.of_int (to_i x)
  | Ratio (x, y) -> Expr.Rat.ratio (to_i x) (to_i y)
  | Qop (op, x, y) -> Expr.Rat.arith op (to_q x) (to_q y)

let rec to_b = function
  | Blit b -> Expr.bool b
  | Cmp (op, x, y) -> Expr.cmp op (to_i x) (to_i y)
  | And (x, y) -> Expr.and_ (to_b x) (to_b y)
  | Or (x, y) -> Expr.or_ (to_b x) (to_b y)
  | Not x -> Expr.not_ (to_b x)
  | Rcmp (op, x, y) -> Expr.Rat.cmp op (to_q x) (to_q y)

(* JSON trees, in the shape formal/Conformance.lean reads. *)
let rec ie_json = function
  | A_ -> `List [ `String "feat"; `String "a" ]
  | B_ -> `List [ `String "feat"; `String "b" ]
  | Lit n -> `List [ `String "lit"; i64 n ]
  | Op (op, x, y) ->
      `List [ `String "arith"; `String (arith_name op); ie_json x; ie_json y ]
  | Md (r, x, y, z) ->
      `List
        [
          `String "muldiv";
          `String (rounding_name r);
          ie_json x;
          ie_json y;
          ie_json z;
        ]
  | Rnd (r, q) ->
      `List [ `String "round"; `String (rounding_name r); qe_json q ]

(* [ratio x y] is [div (of_int x) (of_int y)] (Expr.Rat.ratio). *)
and qe_json = function
  | Of x -> `List [ `String "of_int"; ie_json x ]
  | Ratio (x, y) ->
      `List
        [
          `String "arith";
          `String "div";
          `List [ `String "of_int"; ie_json x ];
          `List [ `String "of_int"; ie_json y ];
        ]
  | Qop (op, x, y) ->
      `List [ `String "arith"; `String (rat_name op); qe_json x; qe_json y ]

let rec be_json = function
  | Blit b -> `List [ `String "lit"; `Bool b ]
  | Cmp (op, x, y) ->
      `List [ `String "cmp"; `String (cmp_name op); ie_json x; ie_json y ]
  | And (x, y) -> `List [ `String "and"; be_json x; be_json y ]
  | Or (x, y) -> `List [ `String "or"; be_json x; be_json y ]
  | Not x -> `List [ `String "not"; be_json x ]
  | Rcmp (op, x, y) ->
      `List [ `String "rat_cmp"; `String (cmp_name op); qe_json x; qe_json y ]

let lit =
  G.oneof_weighted
    [
      (4, G.map Int64.of_int (G.int_range (-20) 20)); (1, G.oneof_list boundary);
    ]

let gen_ie =
  G.sized_size (G.int_range 0 4)
  @@ G.fix (fun self n ->
      let leaf =
        G.oneof_weighted
          [
            (3, G.return A_); (3, G.return B_); (2, G.map (fun n -> Lit n) lit);
          ]
      in
      if n = 0 then leaf
      else
        let sub = self (n - 1) in
        let qgen =
          G.oneof
            [
              G.map (fun x -> Of x) sub;
              G.map2 (fun x y -> Ratio (x, y)) sub sub;
              G.map3
                (fun op x y -> Qop (op, Of x, Ratio (y, x)))
                (G.oneof_list rat_ops) sub sub;
            ]
        in
        G.oneof_weighted
          [
            (1, leaf);
            ( 5,
              G.map3
                (fun op x y -> Op (op, x, y))
                (G.oneof_list arith_ops) sub sub );
            ( 1,
              G.map3
                (fun r (x, y) z -> Md (r, x, y, z))
                (G.oneof_list roundings) (G.pair sub sub) sub );
            (2, G.map2 (fun r q -> Rnd (r, q)) (G.oneof_list roundings) qgen);
          ])

let gen_qe =
  G.oneof
    [
      G.map (fun x -> Of x) gen_ie;
      G.map2 (fun x y -> Ratio (x, y)) gen_ie gen_ie;
      G.map3
        (fun op (x, y) (z, w) -> Qop (op, Ratio (x, y), Ratio (z, w)))
        (G.oneof_list rat_ops) (G.pair gen_ie gen_ie) (G.pair gen_ie gen_ie);
    ]

let gen_be =
  G.sized_size (G.int_range 0 3)
  @@ G.fix (fun self n ->
      let leaf =
        G.oneof_weighted
          [
            (1, G.map (fun b -> Blit b) G.bool);
            ( 4,
              G.map3
                (fun op x y -> Cmp (op, x, y))
                (G.oneof_list Expr.[ Lt; Le; Eq; Ge; Gt ])
                gen_ie gen_ie );
            ( 1,
              G.map3
                (fun op x y -> Rcmp (op, x, y))
                (G.oneof_list Expr.[ Lt; Le; Eq; Ge; Gt ])
                gen_qe gen_qe );
          ]
      in
      if n = 0 then leaf
      else
        G.oneof_weighted
          [
            (2, leaf);
            (1, G.map2 (fun x y -> And (x, y)) (self (n - 1)) (self (n - 1)));
            (1, G.map2 (fun x y -> Or (x, y)) (self (n - 1)) (self (n - 1)));
            (1, G.map (fun x -> Not x) (self (n - 1)));
          ])

let edge =
  G.oneof_weighted
    [
      (4, G.map Int64.of_int (G.int_range (-30) 30));
      (2, G.oneof_list boundary);
      (1, G.map Int64.of_int G.int);
    ]

let range =
  G.map
    (fun (x, y) -> if Int64.compare x y <= 0 then (x, y) else (y, x))
    (G.pair edge edge)

(* A fact (range, may be missing) and a value admitted by it. *)
let fact_and_value =
  G.(
    range >>= fun (lo, hi) ->
    bool >>= fun missing ->
    let in_range =
      oneof
        [
          return lo;
          return hi;
          map
            (fun k ->
              (* lo + k mod (hi - lo + 1), without overflow *)
              let span = Int64.sub hi lo in
              if Int64.compare span 0L < 0 || span = Int64.max_int then lo
              else
                Int64.add lo
                  (Int64.rem (Int64.logand k Int64.max_int) (Int64.succ span)))
            int64;
        ]
    in
    (if missing then
       oneof_weighted [ (1, return None); (3, map Option.some in_range) ]
     else map Option.some in_range)
    >|= fun v -> ((lo, hi, missing), v))

let failure_name = function
  | A.Overflow -> "overflow"
  | Division_by_zero -> "div_zero"
  | Missing_value -> "missing"
  | Invalid_bound -> "invalid_bound"
  | Negative_cost -> "negative_cost"
  | Negative_budget -> "negative_budget"

let status_name = function
  | A.Impossible -> "impossible"
  | Possible _ -> "possible"
  | Certain _ -> "certain"

let error_json (e : Error.t) =
  let k =
    match e with
    | Overflow _ -> "overflow"
    | Division_by_zero _ -> "div_zero"
    | Missing_feature { feature; _ } -> "missing:" ^ feature
    | Invalid_bound _ -> "invalid_bound"
    | e -> "other:" ^ Error.to_string e
  in
  `Assoc [ ("err", `String k) ]

let interval_json = function
  | None -> `Null
  | Some t -> (
      match (Interval.lower t, Interval.upper t) with
      | Some lo, Some hi -> `List [ wide lo; wide hi ]
      | _ -> `String "bot")

let report_json (r : A.report) =
  `Assoc
    [
      ( "checks",
        `List
          (List.concat_map
             (fun (n : A.node) ->
               List.map
                 (fun (c : A.check) ->
                   `List
                     [
                       `String (failure_name c.failure);
                       `String (status_name c.status);
                     ])
                 n.checks)
             r.nodes) );
      ("result", interval_json r.result);
      ("width", match r.width with None -> `Null | Some w -> `Int w);
    ]

type any_expr = I of ie | B of be | Q of qe

let expr_case st =
  let e =
    G.oneof_weighted
      [
        (4, G.map (fun x -> I x) gen_ie);
        (2, G.map (fun x -> B x) gen_be);
        (1, G.map (fun x -> Q x) gen_qe);
      ]
      st
  in
  let (la, ha, ma), va = fact_and_value st in
  let (lb, hb, mb), vb = fact_and_value st in
  let assumptions =
    A.no_assumptions
    |> A.assume_feature (Feature.id fa) ~missing:ma ~range:(la, ha)
         ~origin:"conformance"
    |> A.assume_feature (Feature.id fb) ~missing:mb ~range:(lb, hb)
         ~origin:"conformance"
  in
  let it = { a = va; b = vb } in
  let eval_json r ok = match r with Ok v -> ok v | Error e -> error_json e in
  let kind, tree, result, report =
    match e with
    | I x ->
        let ex = to_i x in
        ( "int",
          ie_json x,
          eval_json (Expr.eval () ~id:"c" it ex) (fun v ->
              `Assoc [ ("ok", i64 v) ]),
          A.expr assumptions ex )
    | B x ->
        let ex = to_b x in
        ( "bool",
          be_json x,
          eval_json (Expr.eval () ~id:"c" it ex) (fun v ->
              `Assoc [ ("ok", `Bool v) ]),
          A.expr assumptions ex )
    | Q x ->
        let ex = to_q x in
        ( "rat",
          qe_json x,
          eval_json (Expr.eval () ~id:"c" it ex) (fun v ->
              `Assoc [ ("ok", q_json v) ]),
          A.expr assumptions ex )
  in
  let fact lo hi m v =
    `Assoc
      [
        ("lo", i64 lo);
        ("hi", i64 hi);
        ("missing", `Bool m);
        ("value", match v with None -> `Null | Some v -> i64 v);
      ]
  in
  `Assoc
    [
      ("kind", `String "expr");
      ("type", `String kind);
      ("expr", tree);
      ("a", fact la ha ma va);
      ("b", fact lb hb mb vb);
      ("eval", result);
      ("analysis", report_json report);
    ]

(* ---------- Transitions ---------- *)

type mem = { ra : int64; rb : int64; rc : int64 }
type reg = Ra | Rb | Rc

type te =
  | Tlit of int64
  | Tread of reg
  | Tw  (** a snapshot feature that is always missing *)
  | Tadd of te * te

type tc = Tlt of te * te | Tge of te * te
type tr = Set of reg * te | When of tc * tr | All of tr list | Seq of tr * tr

let schema = Memory.schema "conformance"

let register name get set =
  Memory.register ~schema ~name ~measure:Value.Measure.Unitless ~get ~set

let reg_a = register "a" (fun m -> m.ra) (fun m v -> { m with ra = v })
let reg_b = register "b" (fun m -> m.rb) (fun m v -> { m with rb = v })
let reg_c = register "c" (fun m -> m.rc) (fun m v -> { m with rc = v })
let reg_of = function Ra -> reg_a | Rb -> reg_b | Rc -> reg_c
let reg_name = function Ra -> "a" | Rb -> "b" | Rc -> "c"

let fw =
  Expr.snapshot
    (Env.lift_snapshot
       (Feature.snapshot ~purity:Pure ~namespace:"conf" ~name:"w" ~ty:Value.Int
          ~measure:Value.Measure.Unitless (fun () -> None)))

let rec build_te = function
  | Tlit n -> Expr.int n
  | Tread r -> Expr.snapshot (Env.register (reg_of r))
  | Tw -> fw
  | Tadd (x, y) -> Expr.add (build_te x) (build_te y)

let build_tc = function
  | Tlt (x, y) -> Expr.lt (build_te x) (build_te y)
  | Tge (x, y) -> Expr.ge (build_te x) (build_te y)

let rec build = function
  | Set (r, e) -> Transition.set (reg_of r) (build_te e)
  | When (c, t) -> Transition.when_ (build_tc c) (build t)
  | All ts -> Transition.all (List.map build ts)
  | Seq (x, y) -> Transition.seq (build x) (build y)

let rec te_json = function
  | Tlit n -> `List [ `String "lit"; i64 n ]
  | Tread r -> `List [ `String "feat"; `String (reg_name r) ]
  | Tw -> `List [ `String "feat"; `String "w" ]
  | Tadd (x, y) ->
      `List [ `String "arith"; `String "add"; te_json x; te_json y ]

let tc_json = function
  | Tlt (x, y) -> `List [ `String "cmp"; `String "lt"; te_json x; te_json y ]
  | Tge (x, y) -> `List [ `String "cmp"; `String "ge"; te_json x; te_json y ]

let rec tr_json = function
  | Set (r, e) -> `List [ `String "set"; `String (reg_name r); te_json e ]
  | When (c, t) -> `List [ `String "when"; tc_json c; tr_json t ]
  | All ts -> `List (`String "all" :: List.map tr_json ts)
  | Seq (x, y) -> `List [ `String "seq"; tr_json x; tr_json y ]

let gen_reg = G.oneof_list [ Ra; Rb; Rc ]

let gen_te =
  G.sized_size (G.int_range 0 2)
  @@ G.fix (fun self n ->
      let leaf =
        G.oneof_weighted
          [
            ( 3,
              G.map
                (fun n -> Tlit n)
                (G.oneof_weighted
                   [
                     (4, G.map Int64.of_int (G.int_range (-9) 9));
                     (1, G.oneof_list [ Int64.max_int; Int64.min_int ]);
                   ]) );
            (4, G.map (fun r -> Tread r) gen_reg);
            (1, G.return Tw);
          ]
      in
      if n = 0 then leaf
      else
        G.oneof_weighted
          [
            (2, leaf);
            (1, G.map2 (fun x y -> Tadd (x, y)) (self (n - 1)) (self (n - 1)));
          ])

let gen_tc =
  G.oneof
    [
      G.map2 (fun x y -> Tlt (x, y)) gen_te gen_te;
      G.map2 (fun x y -> Tge (x, y)) gen_te gen_te;
    ]

let gen_tr =
  G.sized_size (G.int_range 0 3)
  @@ G.fix (fun self n ->
      let leaf = G.map2 (fun r e -> Set (r, e)) gen_reg gen_te in
      if n = 0 then leaf
      else
        G.oneof_weighted
          [
            (2, leaf);
            (1, G.map2 (fun c t -> When (c, t)) gen_tc (self (n - 1)));
            ( 1,
              G.map
                (fun ts -> All ts)
                (G.list_size (G.int_range 0 3) (self (n - 1))) );
            (1, G.map2 (fun x y -> Seq (x, y)) (self (n - 1)) (self (n - 1)));
          ])

let trans_case st =
  let t = gen_tr st in
  let m0 =
    {
      ra = Int64.of_int (G.int_range (-5) 5 st);
      rb = Int64.of_int (G.int_range (-5) 5 st);
      rc = Int64.of_int (G.int_range (-5) 5 st);
    }
  in
  let mem_json m =
    `Assoc [ ("a", i64 m.ra); ("b", i64 m.rb); ("c", i64 m.rc) ]
  in
  let result =
    match Transition.check (build t) with
    | Error es ->
        `Assoc
          [
            ( "err",
              `String
                ("unchecked:" ^ String.concat "; " (List.map Error.to_string es))
            );
          ]
    | Ok c -> (
        match
          Transition.apply
            (Env.after (Env.before () m0) (Outcome.of_number 0L))
            c
        with
        | Ok m -> `Assoc [ ("ok", mem_json m) ]
        | Error (Conflicting_write { cell }) ->
            let name =
              List.find
                (fun r -> Cell.equal (Memory.register_cell (reg_of r)) cell)
                [ Ra; Rb; Rc ]
            in
            `Assoc [ ("err", `String ("conflict:" ^ reg_name name)) ]
        | Error e -> error_json e)
  in
  `Assoc
    [
      ("kind", `String "trans");
      ("trans", tr_json t);
      ("memory", mem_json m0);
      ("result", result);
    ]

(* ---------- Operations ---------- *)

let arith_case st =
  let op = G.oneof_list arith_ops st in
  let x = operand st and y = operand st in
  `Assoc
    [
      ("kind", `String "arith");
      ("op", `String (arith_name op));
      ("x", i64 x);
      ("y", i64 y);
      ("result", int_result op y (apply_arith op x y));
    ]

let muldiv_case st =
  let r = G.oneof_list roundings st in
  let x = operand st and y = operand st and z = operand st in
  let result =
    match Value.mul_div r x y z with
    | Some v -> `Assoc [ ("ok", i64 v) ]
    | None ->
        `Assoc [ ("err", `String (if z = 0L then "div_zero" else "overflow")) ]
  in
  `Assoc
    [
      ("kind", `String "muldiv");
      ("rounding", `String (rounding_name r));
      ("x", i64 x);
      ("y", i64 y);
      ("z", i64 z);
      ("result", result);
    ]

let rat_case st =
  let op = G.oneof_list rat_ops st in
  let x = gen_q st and y = gen_q st in
  let r =
    match op with
    | Expr.Radd -> Value.Q.add x y
    | Rsub -> Value.Q.sub x y
    | Rmul -> Value.Q.mul x y
    | Rdiv -> Value.Q.div x y
    | Rmin -> Some (Value.Q.min x y)
    | Rmax -> Some (Value.Q.max x y)
  in
  let result =
    match r with
    | Some q -> `Assoc [ ("ok", q_json q) ]
    | None ->
        `Assoc
          [
            ( "err",
              `String
                (if op = Rdiv && Value.Q.equal y Value.Q.zero then "div_zero"
                 else "overflow") );
          ]
  in
  `Assoc
    [
      ("kind", `String "rat");
      ("op", `String (rat_name op));
      ("x", q_json x);
      ("y", q_json y);
      ("compare", `Int (Value.Q.compare x y));
      ("result", result);
    ]

let round_case st =
  let q = gen_q st in
  `Assoc
    [
      ("kind", `String "round");
      ("q", q_json q);
      ( "results",
        `Assoc
          (List.map
             (fun r -> (rounding_name r, i64 (Value.Q.round r q)))
             roundings) );
    ]

(* ---------- Policies ---------- *)

(* Candidates carry integer features [a], [b] and a Boolean feature [f]; the
   snapshot carries an integer [s] and a Boolean [g]. Each may be missing.
   Candidate expressions read all five; context expressions (budgets,
   limits, [compute], [if_] conditions, [min_of] defaults, [require]
   thresholds) read only [s] and [g]. *)
type pitem = { pa : int64 option; pb : int64 option; pf : bool option }
type psnap = { ss : int64 option; sg : bool option }

let pint name get =
  Feature.candidate ~purity:Pure ~namespace:"conf" ~name ~ty:Value.Int
    ~measure:Value.Measure.Unitless (fun (_ : psnap) (it : pitem) -> get it)

let p_a = pint "a" (fun it -> it.pa)
let p_b = pint "b" (fun it -> it.pb)

let p_f =
  Feature.candidate ~purity:Pure ~namespace:"conf" ~name:"f" ~ty:Value.Bool
    ~measure:Value.Measure.Unitless (fun (_ : psnap) (it : pitem) -> it.pf)

let p_s =
  Feature.snapshot ~purity:Pure ~namespace:"conf" ~name:"s" ~ty:Value.Int
    ~measure:Value.Measure.Unitless (fun (s : psnap) -> s.ss)

let p_g =
  Feature.snapshot ~purity:Pure ~namespace:"conf" ~name:"g" ~ty:Value.Bool
    ~measure:Value.Measure.Unitless (fun (s : psnap) -> s.sg)

type pe = PA | PB | PS | PLit of int64 | POp of Expr.arith * pe * pe

type pbe =
  | PBlit of bool
  | PF
  | PG
  | PCmp of Expr.cmp * pe * pe
  | PAnd of pbe * pbe
  | POr of pbe * pbe
  | PNot of pbe

let rec cand_e : pe -> (psnap, pitem, int64) Expr.t = function
  | PA -> Expr.field p_a
  | PB -> Expr.field p_b
  | PS -> Expr.snapshot p_s
  | PLit n -> Expr.int n
  | POp (op, x, y) -> Expr.arith op (cand_e x) (cand_e y)

(* Context expressions never contain [PA], [PB] or [PF] (the generators
   below do not produce them there). *)
let rec ctx_e : pe -> (psnap, int64) Expr.ctx = function
  | PS -> Expr.ctx_field p_s
  | PLit n -> Expr.ctx_int n
  | POp (op, x, y) -> Expr.arith op (ctx_e x) (ctx_e y)
  | PA | PB -> invalid_arg "ctx_e: candidate feature in a context expression"

let rec cand_b : pbe -> (psnap, pitem, bool) Expr.t = function
  | PBlit b -> Expr.bool b
  | PF -> Expr.field p_f
  | PG -> Expr.snapshot p_g
  | PCmp (op, x, y) -> Expr.cmp op (cand_e x) (cand_e y)
  | PAnd (x, y) -> Expr.and_ (cand_b x) (cand_b y)
  | POr (x, y) -> Expr.or_ (cand_b x) (cand_b y)
  | PNot x -> Expr.not_ (cand_b x)

let rec ctx_b : pbe -> (psnap, bool) Expr.ctx = function
  | PBlit b -> Expr.bool b
  | PG -> Expr.ctx_field p_g
  | PCmp (op, x, y) -> Expr.cmp op (ctx_e x) (ctx_e y)
  | PAnd (x, y) -> Expr.and_ (ctx_b x) (ctx_b y)
  | POr (x, y) -> Expr.or_ (ctx_b x) (ctx_b y)
  | PNot x -> Expr.not_ (ctx_b x)
  | PF -> invalid_arg "ctx_b: candidate feature in a context expression"

let rec pe_json = function
  | PA -> `List [ `String "feat"; `String "a" ]
  | PB -> `List [ `String "feat"; `String "b" ]
  | PS -> `List [ `String "feat"; `String "s" ]
  | PLit n -> `List [ `String "lit"; i64 n ]
  | POp (op, x, y) ->
      `List [ `String "arith"; `String (arith_name op); pe_json x; pe_json y ]

let rec pb_json = function
  | PBlit b -> `List [ `String "lit"; `Bool b ]
  | PF -> `List [ `String "feat"; `String "f" ]
  | PG -> `List [ `String "feat"; `String "g" ]
  | PCmp (op, x, y) ->
      `List [ `String "cmp"; `String (cmp_name op); pe_json x; pe_json y ]
  | PAnd (x, y) -> `List [ `String "and"; pb_json x; pb_json y ]
  | POr (x, y) -> `List [ `String "or"; pb_json x; pb_json y ]
  | PNot x -> `List [ `String "not"; pb_json x ]

let small_lit =
  G.oneof_weighted
    [
      (6, G.map Int64.of_int (G.int_range (-3) 8));
      (1, G.oneof_list [ Int64.max_int; Int64.min_int ]);
    ]

let gen_pe ~cand =
  G.sized_size (G.int_range 0 2)
  @@ G.fix (fun self n ->
      let leaves =
        (if cand then [ (3, G.return PA); (2, G.return PB) ] else [])
        @ [ (2, G.return PS); (3, G.map (fun n -> PLit n) small_lit) ]
      in
      let leaf = G.oneof_weighted leaves in
      if n = 0 then leaf
      else
        G.oneof_weighted
          [
            (2, leaf);
            ( 1,
              G.map3
                (fun op x y -> POp (op, x, y))
                (G.oneof_list arith_ops)
                (self (n - 1))
                (self (n - 1)) );
          ])

let gen_pb ~cand =
  G.sized_size (G.int_range 0 2)
  @@ G.fix (fun self n ->
      let leaf =
        G.oneof_weighted
          ((if cand then [ (2, G.return PF) ] else [])
          @ [
              (1, G.map (fun b -> PBlit b) G.bool);
              (1, G.return PG);
              ( 4,
                G.map3
                  (fun op x y -> PCmp (op, x, y))
                  (G.oneof_list Expr.[ Lt; Le; Eq; Ge; Gt ])
                  (gen_pe ~cand) (gen_pe ~cand) );
            ])
      in
      if n = 0 then leaf
      else
        G.oneof_weighted
          [
            (3, leaf);
            (1, G.map2 (fun x y -> PAnd (x, y)) (self (n - 1)) (self (n - 1)));
            (1, G.map2 (fun x y -> POr (x, y)) (self (n - 1)) (self (n - 1)));
            (1, G.map (fun x -> PNot x) (self (n - 1)));
          ])

let pj tag args = `List (`String tag :: args)

type 'b gp = (psnap, pitem Candidate_set.t, 'b) Policy.t * Yojson.Safe.t

let then_ (p, pj1) (q, qj) = (Policy.( >>> ) p q, pj "seq" [ pj1; qj ])

let gen_keys st =
  List.init (G.int_range 1 2 st) (fun _ ->
      let e = gen_pe ~cand:true st in
      let up = G.bool st in
      ( (if up then Policy.asc (cand_e e) else Policy.desc (cand_e e)),
        `List
          [
            `String (if up then "asc" else "desc");
            `List [ `String "of_int"; pe_json e ];
          ] ))

let keys_json ks = `List (List.map snd ks)

let rec gen_setp n st : pitem Candidate_set.t gp =
  match if n = 0 then 0 else G.int_range 0 4 st with
  | 0 -> (Policy.id, pj "id" [])
  | 1 | 2 ->
      let b = gen_pb ~cand:true st in
      (Policy.filter (cand_b b), pj "filter" [ pb_json b ])
  | 3 -> then_ (gen_setp (n - 1) st) (gen_setp (n - 1) st)
  | _ ->
      let c = gen_pb ~cand:false st in
      let p, pj1 = gen_setp (n - 1) st and q, qj = gen_setp (n - 1) st in
      (Policy.if_ (ctx_b c) p q, pj "if" [ pb_json c; pj1; qj ])

let gen_ranked st : pitem Ranked.t gp =
  let ks = gen_keys st in
  then_ (gen_setp 2 st)
    (Policy.rank (List.map fst ks), pj "rank" [ keys_json ks ])

let rec gen_sel n st : pitem Selection.t gp =
  match G.int_range 0 (if n = 0 then 1 else 2) st with
  | 0 ->
      let k = G.int_range 0 4 st in
      then_ (gen_ranked st) (Policy.take k, pj "take" [ `Int k ])
  | 1 ->
      let ks = gen_keys st in
      then_ (gen_setp 2 st)
        (Policy.best (List.map fst ks), pj "best" [ keys_json ks ])
  | _ ->
      let c = gen_pb ~cand:false st in
      let p, pj1 = gen_sel (n - 1) st and q, qj = gen_sel (n - 1) st in
      (Policy.if_ (ctx_b c) p q, pj "if" [ pb_json c; pj1; qj ])

let gen_alloc st : pitem Allocation.t gp =
  let cost = gen_pe ~cand:true st and budget = gen_pe ~cand:false st in
  then_ (gen_ranked st)
    ( Policy.greedy_pack ~cost:(cand_e cost) ~budget:(ctx_e budget),
      pj "greedy" [ pe_json cost; pe_json budget ] )

let gen_packing st : pitem Packing.t gp =
  let rs =
    List.init (G.int_range 1 2 st) (fun i ->
        let d = gen_pe ~cand:true st and l = gen_pe ~cand:false st in
        let name = "r" ^ string_of_int i in
        ( Policy.resource name ~cost:(cand_e d) ~budget:(ctx_e l),
          `List [ `String name; pe_json d; pe_json l ] ))
  in
  then_ (gen_ranked st)
    (Policy.pack (List.map fst rs), pj "pack" [ `List (List.map snd rs) ])

let gen_agg st =
  match G.int_range 0 3 st with
  | 0 -> (Policy.Count, `List [ `String "count" ])
  | 1 ->
      let e = gen_pe ~cand:true st in
      (Policy.Sum (cand_e e), `List [ `String "sum"; pe_json e ])
  | k ->
      let e = gen_pe ~cand:true st and d = gen_pe ~cand:false st in
      if k = 2 then
        ( Policy.Min_or (cand_e e, ctx_e d),
          `List [ `String "min_or"; pe_json e; pe_json d ] )
      else
        ( Policy.Max_or (cand_e e, ctx_e d),
          `List [ `String "max_or"; pe_json e; pe_json d ] )

let aggregate_on (type a) (m : (a, pitem) Policy.members) mname ((p, j) : a gp)
    st : int64 gp =
  let g, gj = gen_agg st in
  let node : (psnap, a, int64) Policy.t =
    match g with
    | Policy.Count -> Policy.count m
    | Sum e -> Policy.sum m e
    | Min_or (e, d) -> Policy.min_of m e ~if_empty:d
    | Max_or (e, d) -> Policy.max_of m e ~if_empty:d
  in
  then_ (p, j) (node, pj "aggregate" [ `String mname; gj ])

let gen_int st : int64 gp =
  match G.int_range 0 5 st with
  | 0 ->
      let e = gen_pe ~cand:false st in
      (Policy.compute (ctx_e e), pj "compute" [ pe_json e ])
  | 1 -> aggregate_on Policy.Of_set "set" (gen_setp 2 st) st
  | 2 -> aggregate_on Policy.Of_ranked "ranked" (gen_ranked st) st
  | 3 -> aggregate_on Policy.Of_selection "sel" (gen_sel 1 st) st
  | 4 -> aggregate_on Policy.Of_allocation "alloc" (gen_alloc st) st
  | _ -> aggregate_on Policy.Of_packing "packing" (gen_packing st) st

let require_on (type a) (m : (a, pitem) Policy.members) mname ((p, j) : a gp) st
    : a Verdict.t gp =
  let g, gj = gen_agg st in
  let op = G.oneof_list Expr.[ Lt; Le; Eq; Ge; Gt ] st in
  let k = gen_pe ~cand:false st in
  then_ (p, j)
    ( Policy.require m g op (ctx_e k),
      pj "require" [ `String mname; gj; `String (cmp_name op); pe_json k ] )

(* Verdicts over a selection. [reject] always has the verdict type of its
   input, which is how the Lean reader types it. *)
let rec gen_verdict n st : pitem Selection.t Verdict.t gp =
  match G.int_range 0 (if n = 0 then 3 else 4) st with
  | 0 ->
      let b = gen_pb ~cand:true st in
      then_ (gen_sel 1 st) (Policy.guard (cand_b b), pj "guard" [ pb_json b ])
  | 1 -> then_ (gen_sel 1 st) (Policy.accept, pj "accept" [])
  | 2 ->
      let r = G.oneof_list [ "no"; "stop" ] st in
      then_ (gen_sel 1 st) (Policy.reject r, pj "reject" [ `String r ])
  | 3 -> require_on Policy.Of_selection "sel" (gen_sel 1 st) st
  | _ ->
      let c = gen_pb ~cand:false st in
      let p, pj1 = gen_verdict (n - 1) st and q, qj = gen_verdict (n - 1) st in
      (Policy.if_ (ctx_b c) p q, pj "if" [ pb_json c; pj1; qj ])

(* Encoding outputs, in the shape the Lean checker renders. *)
let ids_json ids = `List (List.map (fun s -> `String s) ids)
let enc_set s = ids_json (Candidate_set.ids s)
let enc_ranked r = ids_json (Ranked.ids r)
let enc_sel s = ids_json (Selection.ids s)

let enc_alloc a =
  `Assoc
    [
      ("budget", i64 (Allocation.budget a));
      ("remaining", i64 (Allocation.remaining a));
      ("selected", ids_json (Allocation.ids a));
      ( "decisions",
        `List
          (List.map
             (fun (id, d) ->
               match d with
               | Allocation.Selected { cost } ->
                   `List [ `String id; `String "selected"; i64 cost ]
               | Skipped { cost; remaining } ->
                   `List
                     [ `String id; `String "skipped"; i64 cost; i64 remaining ])
             (Allocation.decisions a)) );
    ]

let enc_packing a =
  let rs = Packing.resources a in
  `Assoc
    [
      ("names", ids_json (List.map (fun (r : Packing.resource) -> r.name) rs));
      ( "budgets",
        `List (List.map (fun (r : Packing.resource) -> i64 r.budget) rs) );
      ( "remaining",
        `List (List.map (fun (r : Packing.resource) -> i64 r.remaining) rs) );
      ("selected", ids_json (Packing.ids a));
      ( "decisions",
        `List
          (List.map
             (fun (id, d) ->
               match d with
               | Packing.Selected { costs } ->
                   `List
                     [
                       `String id;
                       `String "selected";
                       `List (List.map i64 costs);
                     ]
               | Skipped { costs; blocking } ->
                   `List
                     [
                       `String id;
                       `String "skipped";
                       `List (List.map i64 costs);
                       ids_json blocking;
                     ])
             (Packing.decisions a)) );
    ]

let starts_with p s =
  String.length s >= String.length p && String.sub s 0 (String.length p) = p

let enc_verdict enc = function
  | Verdict.Accepted v -> `Assoc [ ("accepted", enc v) ]
  | Rejected { reason; violations } ->
      let r =
        if starts_with "guard(" reason then "guard"
        else if starts_with "require(" reason then "require"
        else "reject:" ^ reason
      in
      `Assoc [ ("rejected", `String r); ("violations", ids_json violations) ]

let perr_json (e : Error.t) =
  match e with
  | Negative_budget b ->
      `Assoc [ ("err", `String ("negative_budget:" ^ Int64.to_string b)) ]
  | Negative_cost { candidate; cost } ->
      `Assoc
        [
          ( "err",
            `String ("negative_cost:" ^ candidate ^ ":" ^ Int64.to_string cost)
          );
        ]
  | Invalid_parameter { node; _ } ->
      `Assoc [ ("err", `String ("invalid:" ^ node)) ]
  | e -> error_json e

type packed = P : 'b gp * ('b -> Yojson.Safe.t) -> packed

let gen_policy st =
  match G.int_range 0 9 st with
  | 0 -> P (gen_setp 3 st, enc_set)
  | 1 -> P (gen_ranked st, enc_ranked)
  | 2 -> P (gen_sel 2 st, enc_sel)
  | 3 -> P (gen_alloc st, enc_alloc)
  | 4 -> P (gen_packing st, enc_packing)
  | 5 -> P (gen_int st, fun n -> i64 n)
  | 6 -> P (gen_verdict 2 st, enc_verdict enc_sel)
  | 7 ->
      P (require_on Policy.Of_set "set" (gen_setp 2 st) st, enc_verdict enc_set)
  | 8 ->
      let p, pj1 = gen_sel 1 st and q, qj = gen_int st in
      P
        ( (Policy.both p q, pj "both" [ pj1; qj ]),
          fun (x, n) -> `List [ enc_sel x; i64 n ] )
  | _ ->
      let p, pj1 = gen_alloc st and q, qj = gen_verdict 1 st in
      let fst_ = G.bool st in
      if fst_ then
        P
          ( then_
              (Policy.both p q, pj "both" [ pj1; qj ])
              (Policy.fst_, pj "fst" []),
            enc_alloc )
      else
        P
          ( then_
              (Policy.both p q, pj "both" [ pj1; qj ])
              (Policy.snd_, pj "snd" []),
            enc_verdict enc_sel )

let opt_int st =
  if G.int_range 0 9 st = 0 then None
  else
    Some
      (G.oneof_weighted
         [
           (8, G.map Int64.of_int (G.int_range (-3) 8));
           (1, G.oneof_list boundary);
         ]
         st)

let opt_bool st = if G.int_range 0 9 st = 0 then None else Some (G.bool st)
let int_opt_json = function None -> `Null | Some v -> i64 v
let bool_opt_json = function None -> `Null | Some b -> `Bool b

(* Policies that Check.policy rejects (a constant negative budget, for
   instance) are drawn again: conformance compares evaluation, and the static
   check is not part of the model beyond [Pol.WF]. *)
let rec gen_checked_policy st =
  let (P ((p, _), _) as g) = gen_policy st in
  match Check.policy p with Ok _ -> g | Error _ -> gen_checked_policy st

let policy_case st =
  let (P ((p, tree), enc)) = gen_checked_policy st in
  let pool = [ "p"; "q"; "r"; "s"; "t" ] in
  let n = G.int_range 0 4 st in
  let ids = List.filteri (fun i _ -> i < n) (G.shuffle_list pool st) in
  let items =
    List.map
      (fun id -> (id, { pa = opt_int st; pb = opt_int st; pf = opt_bool st }))
      ids
  in
  let snap = { ss = opt_int st; sg = opt_bool st } in
  let cset =
    match
      Candidate_set.of_entries
        (List.map (fun (id, v) -> { Candidate_set.id; value = v }) items)
    with
    | Ok s -> s
    | Error _ -> assert false
  in
  let result =
    match Check.policy p with
    | Error es ->
        `Assoc
          [
            ( "err",
              `String
                ("unchecked:" ^ String.concat "; " (List.map Error.to_string es))
            );
          ]
    | Ok c -> (
        match Eval.run c snap cset with
        | Ok v -> `Assoc [ ("ok", enc v) ]
        | Error e -> perr_json e)
  in
  `Assoc
    [
      ("kind", `String "policy");
      ("policy", tree);
      ( "candidates",
        `List
          (List.map
             (fun (id, it) ->
               `Assoc
                 [
                   ("id", `String id);
                   ("a", int_opt_json it.pa);
                   ("b", int_opt_json it.pb);
                   ("f", bool_opt_json it.pf);
                 ])
             items) );
      ( "snapshot",
        `Assoc [ ("s", int_opt_json snap.ss); ("g", bool_opt_json snap.sg) ] );
      ("result", result);
    ]

(* ---------- Random draws (bit-exact replay) ---------- *)

let uniform_case st =
  let seed =
    G.oneof_weighted
      [
        (2, G.oneof_list boundary);
        (3, G.int64);
        (2, G.map Int64.of_int (G.int_range 0 100));
      ]
      st
  in
  let stream =
    G.oneof_list
      [
        "";
        "s";
        "explore";
        "ab/cd";
        "caf\xc3\xa9";
        "\xe2\x82\xac10";
        "long-stream-name-0123456789";
      ]
      st
  in
  let candidate =
    G.oneof_weighted
      [
        (1, G.return None);
        ( 3,
          G.map Option.some
            (G.oneof_list [ ""; "x"; "p"; "cand-42"; "\xc3\xa9" ]) );
      ]
      st
  in
  let bound =
    G.oneof_weighted
      [
        (2, G.oneof_list [ -5L; -1L; 0L; 1L; 2L; 3L; 7L; 10L; 1000L ]);
        ( 2,
          G.oneof_list
            [
              0x4000000000000000L;
              0x4000000000000001L;
              0x5555555555555556L;
              Int64.max_int;
              Int64.pred Int64.max_int;
              0x100000001L;
            ] );
        (2, G.map (fun n -> Int64.succ (Int64.logand n Int64.max_int)) G.int64);
      ]
      st
  in
  `Assoc
    [
      ("kind", `String "uniform");
      ("seed", i64 seed);
      ("stream", `String stream);
      ("candidate", match candidate with None -> `Null | Some c -> `String c);
      ("bound", i64 bound);
      ("hashes", `List [ i64 (Value.fnv1a stream); i64 (Value.splitmix64 seed) ]);
      ( "result",
        match Value.uniform ~seed ~stream ~candidate ~bound with
        | None -> `Null
        | Some v -> i64 v );
    ]

(* ---------- Stateful compositions, tables and events ---------- *)

(* Memory: registers [a], [b], [c] and a table [t] keyed by candidate id.
   Each atom decides with a filter over the candidates (reading memory),
   observes the retained set, and has a decision transition and an event
   transition over the registers and the table. *)
type smem = { ma : int64; mb : int64; mc : int64; tbl : (string * int64) list }

let sschema = Memory.schema "sconf"

let sreg name get set =
  Memory.register ~schema:sschema ~name ~measure:Value.Measure.Unitless ~get
    ~set

let s_a = sreg "a" (fun m -> m.ma) (fun m v -> { m with ma = v })
let s_b = sreg "b" (fun m -> m.mb) (fun m v -> { m with mb = v })
let s_c = sreg "c" (fun m -> m.mc) (fun m v -> { m with mc = v })

let s_t =
  Memory.table ~schema:sschema ~name:"t" ~measure:Value.Measure.Unitless
    ~find:(fun m id -> List.assoc_opt id m.tbl)
    ~set:(fun m id v -> { m with tbl = (id, v) :: List.remove_assoc id m.tbl })

let sreg_of = function Ra -> s_a | Rb -> s_b | Rc -> s_c

let q_a =
  Feature.candidate ~purity:Pure ~namespace:"conf" ~name:"a" ~ty:Value.Int
    ~measure:Value.Measure.Unitless (fun () (it : pitem) -> it.pa)

type senv = (unit, smem, pitem) Env.t
type ste = SLit of int64 | SReg of reg | SCa | SAdd of ste * ste
type stc = Ste of Expr.cmp * ste * ste

type str =
  | SSet of reg * ste
  | SEach of ste
  | SWhen of stc * str
  | SAll of str list
  | SSeq of str * str

let rec ste_cand : ste -> (senv, pitem, int64) Expr.t = function
  | SLit n -> Expr.int n
  | SReg r -> Expr.snapshot (Env.register (sreg_of r))
  | SCa -> Expr.field (Env.lift q_a)
  | SAdd (x, y) -> Expr.add (ste_cand x) (ste_cand y)

let rec ste_ctx : ste -> (senv, int64) Expr.ctx = function
  | SLit n -> Expr.ctx_int n
  | SReg r -> Expr.ctx_field (Env.register (sreg_of r))
  | SAdd (x, y) -> Expr.add (ste_ctx x) (ste_ctx y)
  | SCa -> invalid_arg "ste_ctx: candidate feature in a context expression"

let rec sbuild = function
  | SSet (r, e) -> Transition.set (sreg_of r) (ste_ctx e)
  | SEach e -> Transition.set_each s_t (ste_cand e)
  | SWhen (Ste (op, x, y), t) ->
      Transition.when_ (Expr.cmp op (ste_ctx x) (ste_ctx y)) (sbuild t)
  | SAll ts -> Transition.all (List.map sbuild ts)
  | SSeq (x, y) -> Transition.seq (sbuild x) (sbuild y)

let rec ste_json = function
  | SLit n -> `List [ `String "lit"; i64 n ]
  | SReg r -> `List [ `String "feat"; `String ("reg:" ^ reg_name r) ]
  | SCa -> `List [ `String "feat"; `String "a" ]
  | SAdd (x, y) ->
      `List [ `String "arith"; `String "add"; ste_json x; ste_json y ]

let stc_json (Ste (op, x, y)) =
  `List [ `String "cmp"; `String (cmp_name op); ste_json x; ste_json y ]

let rec str_json = function
  | SSet (r, e) -> `List [ `String "set"; `String (reg_name r); ste_json e ]
  | SEach e -> `List [ `String "set_each"; `String "t"; ste_json e ]
  | SWhen (c, t) -> `List [ `String "when"; stc_json c; str_json t ]
  | SAll ts -> `List (`String "all" :: List.map str_json ts)
  | SSeq (x, y) -> `List [ `String "seq"; str_json x; str_json y ]

let gen_ste ~cand =
  G.sized_size (G.int_range 0 2)
  @@ G.fix (fun self n ->
      let leaf =
        G.oneof_weighted
          ([
             ( 3,
               G.map
                 (fun n -> SLit n)
                 (G.oneof_weighted
                    [
                      (6, G.map Int64.of_int (G.int_range (-5) 5));
                      (1, G.oneof_list [ Int64.max_int; Int64.min_int ]);
                    ]) );
             (3, G.map (fun r -> SReg r) gen_reg);
           ]
          @ if cand then [ (3, G.return SCa) ] else [])
      in
      if n = 0 then leaf
      else
        G.oneof_weighted
          [
            (2, leaf);
            (1, G.map2 (fun x y -> SAdd (x, y)) (self (n - 1)) (self (n - 1)));
          ])

let gen_stc =
  G.map3
    (fun op x y -> Ste (op, x, y))
    (G.oneof_list Expr.[ Lt; Le; Eq; Ge; Gt ])
    (gen_ste ~cand:false) (gen_ste ~cand:false)

let gen_str =
  G.sized_size (G.int_range 0 2)
  @@ G.fix (fun self n ->
      let leaf =
        G.oneof_weighted
          [
            (3, G.map2 (fun r e -> SSet (r, e)) gen_reg (gen_ste ~cand:false));
            (2, G.map (fun e -> SEach e) (gen_ste ~cand:true));
          ]
      in
      if n = 0 then leaf
      else
        G.oneof_weighted
          [
            (2, leaf);
            (1, G.map2 (fun c t -> SWhen (c, t)) gen_stc (self (n - 1)));
            ( 1,
              G.map
                (fun ts -> SAll ts)
                (G.list_size (G.int_range 0 2) (self (n - 1))) );
            (1, G.map2 (fun x y -> SSeq (x, y)) (self (n - 1)) (self (n - 1)));
          ])

type ctree =
  | C :
      (unit, smem, pitem, 'b) Compose.t * Yojson.Safe.t * ('b -> Yojson.Safe.t)
      -> ctree
  | Bad of string

let gen_atom st =
  let op = G.oneof_list Expr.[ Lt; Le; Eq; Ge; Gt ] st in
  let rhs = gen_ste ~cand:false st in
  let tr = gen_str st and ev = gen_str st in
  let decide =
    Policy.filter (Expr.cmp op (Expr.field (Env.lift q_a)) (ste_cand rhs))
  in
  let json =
    `List
      [
        `String "atom";
        `List
          [
            `String "cmp";
            `String (cmp_name op);
            `List [ `String "feat"; `String "a" ];
            ste_json rhs;
          ];
        str_json tr;
        str_json ev;
      ]
  in
  match
    Stateful.check
      (Stateful.on_event (sbuild ev)
         (Stateful.make ~decide ~observe:Outcome.of_set ~transition:(sbuild tr)))
  with
  | Ok c -> C (Compose.atom c, json, enc_set)
  | Error es -> Bad (String.concat "; " (List.map Error.to_string es))

let rec gen_ctree n st =
  if n = 0 || G.int_range 0 2 st = 0 then gen_atom st
  else
    let par = G.bool st in
    match (gen_ctree (n - 1) st, gen_ctree (n - 1) st) with
    | C (a, ja, ea), C (b, jb, eb) ->
        let enc (x, y) = `List [ ea x; eb y ] in
        if par then C (Compose.par a b, `List [ `String "par"; ja; jb ], enc)
        else C (Compose.seq a b, `List [ `String "seq"; ja; jb ], enc)
    | Bad m, _ | _, Bad m -> Bad m

let smem_json pool m =
  `Assoc
    [
      ("a", i64 m.ma);
      ("b", i64 m.mb);
      ("c", i64 m.mc);
      ( "t",
        `Assoc
          (List.map
             (fun id ->
               ( id,
                 match List.assoc_opt id m.tbl with
                 | None -> `Null
                 | Some v -> i64 v ))
             pool) );
    ]

let stateful_case st =
  let pool = [ "p"; "q"; "r" ] in
  let tree = gen_ctree 2 st in
  let items =
    List.map (fun id -> (id, { pa = opt_int st; pb = None; pf = None })) pool
  in
  let subset () =
    List.filter (fun _ -> G.int_range 0 2 st > 0) items
    |> List.map (fun (id, v) -> { Candidate_set.id; value = v })
  in
  let set_of es =
    match Candidate_set.of_entries es with Ok s -> s | Error _ -> assert false
  in
  let cands = subset () and events = subset () in
  let m0 =
    {
      ma = Int64.of_int (G.int_range (-5) 5 st);
      mb = Int64.of_int (G.int_range (-5) 5 st);
      mc = Int64.of_int (G.int_range (-5) 5 st);
      tbl =
        List.filter_map
          (fun id ->
            if G.bool st then Some (id, Int64.of_int (G.int_range (-5) 5 st))
            else None)
          pool;
    }
  in
  let cell_name c =
    match
      List.find_opt
        (fun r -> Cell.equal (Memory.register_cell (sreg_of r)) c)
        [ Ra; Rb; Rc ]
    with
    | Some r -> reg_name r
    | None -> (
        match
          List.find_opt (fun id -> Cell.equal (Memory.entry_cell s_t id) c) pool
        with
        | Some id -> "t/" ^ id
        | None -> "?" ^ Cell.to_string c)
  in
  let terr = function
    | Error.Conflicting_write { cell } ->
        `Assoc [ ("err", `String ("conflict:" ^ cell_name cell)) ]
    | e -> error_json e
  in
  let tree_json, step, react =
    match tree with
    | Bad m ->
        let e = `Assoc [ ("err", `String ("unchecked:" ^ m)) ] in
        (`Null, e, e)
    | C (c, j, enc) -> (
        match Compose.check c with
        | Error es ->
            let e =
              `Assoc
                [
                  ( "err",
                    `String
                      ("unchecked:"
                      ^ String.concat "; " (List.map Error.to_string es)) );
                ]
            in
            (j, e, e)
        | Ok k ->
            let step =
              match Compose.step k ~memory:m0 () (set_of cands) with
              | Ok (d, m) ->
                  `Assoc
                    [
                      ( "ok",
                        `Assoc
                          [ ("decision", enc d); ("memory", smem_json pool m) ]
                      );
                    ]
              | Error e -> terr e
            in
            let react =
              match Compose.react k ~memory:m0 () (set_of events) with
              | Ok m -> `Assoc [ ("ok", smem_json pool m) ]
              | Error e -> terr e
            in
            (j, step, react))
  in
  let ids es =
    ids_json (List.map (fun (e : _ Candidate_set.entry) -> e.id) es)
  in
  `Assoc
    [
      ("kind", `String "stateful");
      ("tree", tree_json);
      ( "candidates",
        `List
          (List.map
             (fun (id, it) ->
               `Assoc [ ("id", `String id); ("a", int_opt_json it.pa) ])
             items) );
      ("decide", ids cands);
      ("events", ids events);
      ("memory", smem_json pool m0);
      ("step", step);
      ("react", react);
    ]

(* Every boundary pair, for each integer operation, deterministically. *)
let boundary_cases () =
  List.concat_map
    (fun op ->
      List.concat_map
        (fun x ->
          List.map
            (fun y ->
              `Assoc
                [
                  ("kind", `String "arith");
                  ("op", `String (arith_name op));
                  ("x", i64 x);
                  ("y", i64 y);
                  ("result", int_result op y (apply_arith op x y));
                ])
            boundary)
        boundary)
    arith_ops

let () =
  let seed = ref 42 and count = ref 500 in
  Arg.parse
    [
      ("--seed", Arg.Set_int seed, "N random seed (default 42)");
      ("--count", Arg.Set_int count, "N random cases of each kind (default 500)");
    ]
    (fun _ -> ())
    "gen.exe [--seed N] [--count N]";
  let st = Random.State.make [| !seed |] in
  let many f = List.init !count (fun _ -> f st) in
  let cases =
    boundary_cases () @ many arith_case @ many muldiv_case @ many rat_case
    @ many round_case @ many expr_case @ many trans_case @ many policy_case
    @ many stateful_case @ many uniform_case
  in
  Yojson.Safe.to_channel stdout
    (`Assoc
       [ ("seed", `Int !seed); ("count", `Int !count); ("cases", `List cases) ]);
  print_newline ()
