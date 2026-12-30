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
     after it, or its error.

   Integers are written as decimal strings: analysis bounds can exceed 64 bits.
   Random draws (Expr.uniform) are excluded: the Lean model abstracts them. *)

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
    @ many round_case @ many expr_case @ many trans_case
  in
  Yojson.Safe.to_channel stdout
    (`Assoc
       [ ("seed", `Int !seed); ("count", `Int !count); ("cases", `List cases) ]);
  print_newline ()
