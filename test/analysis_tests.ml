(* Static range and arithmetic-safety analysis (ADR 0023, docs/analysis.md).

   Properties, each against concrete evaluation:
   - AN-S (soundness): every concrete result lies in the analysed range;
     every concrete failure is at a node whose check was not proved
     impossible; a Proven_safe expression never fails;
   - AN-W (witnesses): a Proven_unsafe witness, replayed through the
     ordinary evaluator with real feature getters, fails as claimed;
   - AN-B (bit widths): every exact intermediate of a concrete evaluation,
     computed by the independent decimal oracle, fits in the reported width,
     and the oracle agrees with the evaluator;
   - AN-P (refinement): for filter-then-rank policies, Proven_safe policies
     run without failure on concrete candidate sets in the assumed ranges.

   Unit tests AN1-AN15 pin verdicts, ranges, widths and explanations.
   Limitations L1-L5 are inconclusive or contract-relative verdicts the
   analysis cannot do better on, by design. *)

open Policy_algebra
open Fixtures
module G = QCheck.Gen
module A = Analysis
module Big = Rational_tests.Big
module Pid = Policy_algebra_examples.Pid

let ida = Feature.id fa
let idb = Feature.id fb
let idmaybe = Feature.id fmaybe
let idcap = Feature.snapshot_id fcap

let facts ?(missing = false) l =
  List.fold_left
    (fun acc (id, range) ->
      A.assume_feature id ~missing ~range ~origin:"test" acc)
    A.no_assumptions l

let kind (r : A.report) =
  match r.verdict with
  | Proven_safe -> "safe"
  | Proven_unsafe { failure; _ } -> "unsafe: " ^ A.failure_to_string failure
  | Inconclusive _ -> "inconclusive"

let verdict = Alcotest.string

(* A witness names only the features the failing evaluation reads; any
   in-range value will do for the others. *)
let witness_item ?(da = 0L) ?(db = 0L) w =
  let get k d =
    match List.assoc_opt k w with
    | Some v -> Option.value (Int64.of_string_opt v) ~default:d
    | None -> d
  in
  item ~a:(get "test.a" da) ~b:(get "test.b" db) "witness"

let classify = function
  | Error.Overflow { expr; _ } -> Some (A.Overflow, expr)
  | Division_by_zero { expr; _ } -> Some (A.Division_by_zero, expr)
  | Invalid_bound { expr; _ } -> Some (A.Invalid_bound, expr)
  | Missing_feature { feature; _ } -> Some (A.Missing_value, feature)
  | _ -> None

let t name f = Alcotest.test_case name `Quick f
let max64 = Int64.max_int

(* ---- Unit tests ---- *)

let unit_tests =
  [
    t "AN1 a + b over [0, 100] is safe, in [0, 200], 9 bits" (fun () ->
        let r =
          A.expr (facts [ (ida, (0L, 100L)); (idb, (0L, 100L)) ]) Expr.(add a b)
        in
        Alcotest.check verdict "verdict" "safe" (kind r);
        Alcotest.(check (option string))
          "range" (Some "[0, 200]")
          (Option.map Interval.to_string r.result);
        Alcotest.(check (option int)) "width" (Some 9) r.width);
    t "AN2 without contracts, a + b is proven unsafe (overflow witness)"
      (fun () ->
        let r = A.expr A.no_assumptions Expr.(add a b) in
        Alcotest.check verdict "verdict" "unsafe: overflow" (kind r);
        match r.verdict with
        | Proven_unsafe { witness; _ } ->
            Alcotest.(check bool)
              "witness replays" true
              (match
                 Expr.eval snap0 ~id:"w" (witness_item witness) Expr.(add a b)
               with
              | Error (Error.Overflow _) -> true
              | _ -> false)
        | _ -> ());
    t "AN3 a zero divisor in the contract range is proven unsafe" (fun () ->
        let r =
          A.expr
            (facts [ (ida, (0L, 10L)); (idb, (0L, 10L)) ])
            Expr.(div_floor a b)
        in
        Alcotest.check verdict "verdict" "unsafe: division by zero" (kind r);
        match r.verdict with
        | Proven_unsafe { witness; _ } ->
            Alcotest.(check (option string))
              "b = 0" (Some "0")
              (List.assoc_opt "test.b" witness)
        | _ -> ());
    t "AN4 a product beyond int64 is proven unsafe" (fun () ->
        let big = 0x4000000000000000L in
        let r =
          A.expr (facts [ (ida, (0L, big)); (idb, (0L, big)) ]) Expr.(mul a b)
        in
        Alcotest.check verdict "verdict" "unsafe: overflow" (kind r));
    t "AN5 a filter refines the divisor's range (branch sensitivity)" (fun () ->
        let a_ = facts [ (ida, (0L, 10L)); (idb, (0L, 10L)) ] in
        let key = Policy.(rank [ asc Expr.(div_floor a b) ] >>> take 1) in
        Alcotest.check verdict "unguarded" "unsafe: division by zero"
          (kind (A.policy a_ key));
        let guarded = Policy.(filter Expr.(gt b (int 0L)) >>> key) in
        Alcotest.check verdict "guarded" "safe" (kind (A.policy a_ guarded)));
    t "AN6 a conditional refines its branches" (fun () ->
        let p =
          Policy.(
            if_
              Expr.(gt cap (ctx_int 0L))
              (compute Expr.(div_floor (ctx_int 100L) cap))
              (compute (Expr.ctx_int 0L)))
        in
        Alcotest.check verdict "verdict" "safe"
          (kind (A.policy (facts [ (idcap, (0L, 1000L)) ]) p));
        let swapped =
          Policy.(
            if_
              Expr.(gt cap (ctx_int 0L))
              (compute (Expr.ctx_int 0L))
              (compute Expr.(div_floor (ctx_int 100L) cap)))
        in
        Alcotest.check verdict "the else branch has cap = 0"
          "unsafe: division by zero"
          (kind (A.policy (facts [ (idcap, (0L, 1000L)) ]) swapped)));
    t "AN7 short-circuit: an unreachable operand cannot fail" (fun () ->
        let e = Expr.(and_ false_ (eq (div_floor a (int 0L)) (int 0L))) in
        let r = A.expr (facts [ (ida, (0L, 10L)) ]) e in
        Alcotest.check verdict "verdict" "safe" (kind r);
        Alcotest.(check bool)
          "division node unreachable" true
          (List.exists
             (fun (n : A.node) -> (not n.reachable) && String.length n.expr > 5)
             r.nodes));
    t "AN8 a value read by a filter is known present afterwards" (fun () ->
        let p =
          Policy.(
            filter Expr.(gt maybe (int 0L)) >>> rank [ asc maybe ] >>> take 1)
        in
        let r = A.policy (facts ~missing:true [ (idmaybe, (0L, 10L)) ]) p in
        Alcotest.check verdict "verdict" "unsafe: missing value" (kind r);
        let checks = A.required_checks r in
        Alcotest.(check bool)
          "filter keeps its missing check" true
          (List.mem ("filter", "test.maybe", A.Missing_value) checks);
        Alcotest.(check bool)
          "the rank key needs none" false
          (List.exists (fun (l, _, _) -> l = "rank key 1") checks));
    t "AN9 random bounds" (fun () ->
        let e = Expr.uniform ~seed:(Expr.ctx_int 1L) ~stream:"s" a in
        Alcotest.check verdict "bound may be 0" "unsafe: invalid random bound"
          (kind (A.expr (facts [ (ida, (0L, 5L)) ]) e));
        let r = A.expr (facts [ (ida, (1L, 5L)) ]) e in
        Alcotest.check verdict "positive bound" "safe" (kind r);
        Alcotest.(check (option string))
          "range" (Some "[0, 4]")
          (Option.map Interval.to_string r.result));
    t "AN10 mul_div: intermediate and result widths" (fun () ->
        let e = Expr.(mul_div ~rounding:Half_even a b (int 1000L)) in
        let ok =
          facts [ (ida, (0L, 1_000_000_000L)); (idb, (0L, 1_000_000_000L)) ]
        in
        let r = A.expr ok e in
        Alcotest.check verdict "verdict" "safe" (kind r);
        let n =
          List.find
            (fun (n : A.node) ->
              n.location = "expr"
              && n.intermediate_width <> None
              && n.expr <> "test.a" && n.expr <> "test.b")
            r.nodes
        in
        Alcotest.(check (option int))
          "product 10^18 needs 61 bits" (Some 61) n.intermediate_width;
        Alcotest.(check (option int))
          "result 10^15 needs 51 bits" (Some 51) n.width;
        Alcotest.(check (option int)) "datapath" (Some 61) r.width;
        let big =
          facts
            [ (ida, (0L, 1_000_000_000_000L)); (idb, (0L, 1_000_000_000_000L)) ]
        in
        Alcotest.check verdict "10^24 / 1000 overflows" "unsafe: overflow"
          (kind (A.expr big e)));
    t "AN11 rational keys: small operands are safe" (fun () ->
        let r =
          A.policy
            (facts [ (ida, (0L, 100L)); (idb, (1L, 100L)) ])
            Policy.(rank [ asc_rat (Expr.Rat.ratio a b) ] >>> take 1)
        in
        Alcotest.check verdict "verdict" "safe" (kind r));
    t "AN12 explanations name the verdict, width and refinement" (fun () ->
        let r =
          A.policy
            (facts [ (ida, (0L, 10L)); (idb, (0L, 10L)) ])
            Policy.(
              filter Expr.(gt b (int 0L))
              >>> rank [ asc Expr.(div_floor a b) ]
              >>> take 1)
        in
        let s = A.explain r in
        let has sub =
          let n = String.length sub and m = String.length s in
          let rec go i = i + n <= m && (String.sub s i n = sub || go (i + 1)) in
          go 0
        in
        List.iter
          (fun sub ->
            if not (has sub) then Alcotest.failf "%S not in:\n%s" sub s)
          [
            "verdict: proven safe";
            "width: 5 bits";
            "refined by b > 0";
            "division by zero: impossible";
          ]);
    t "AN13 sums need a bound on the number of candidates" (fun () ->
        let p = Policy.sum Policy.Of_set a in
        let base = facts [ (ida, (0L, 100L)) ] in
        Alcotest.check verdict "unbounded" "inconclusive"
          (kind (A.policy base p));
        Alcotest.check verdict "at most 1000 candidates" "safe"
          (kind (A.policy (A.with_max_candidates 1000 base) p));
        Alcotest.check verdict "too many large values" "inconclusive"
          (kind
             (A.policy
                (A.with_max_candidates 4
                   (facts [ (ida, (0L, 0x3000000000000000L)) ]))
                p)));
    t "AN14 packing: a possibly negative budget is proven unsafe" (fun () ->
        let p = Policy.(rank [ asc a ] >>> greedy_pack ~cost:a ~budget:cap) in
        let r = A.policy (facts [ (ida, (0L, 10L)); (idcap, (-5L, 10L)) ]) p in
        Alcotest.check verdict "verdict" "unsafe: negative budget" (kind r);
        Alcotest.check verdict "non-negative budget" "safe"
          (kind (A.policy (facts [ (ida, (0L, 10L)); (idcap, (0L, 10L)) ]) p)));
    t "AN15 contracts from a registry are the assumptions" (fun () ->
        let reg =
          match
            Registry.of_list
              [
                Contract.candidate ~missing:Never_missing ~range:(0L, 100L) fa;
                Contract.candidate ~missing:Never_missing ~range:(1L, 100L) fb;
              ]
          with
          | Ok r -> r
          | Error _ -> Alcotest.fail "registry"
        in
        Alcotest.check verdict "verdict" "safe"
          (kind (A.expr (A.of_registry reg) Expr.(div_floor (mul a b) b)));
        Alcotest.check verdict "a feature without a contract"
          "unsafe: missing value"
          (kind (A.expr (A.of_registry reg) Expr.(add a cost))));
    t "AN16 rational comparisons count their cross products" (fun () ->
        (* Numerators and denominators up to 2^40: n1 * d2 reaches 2^80,
           which needs 81 bits and a sign bit. *)
        let p40 = 0x10000000000L in
        let r =
          A.expr
            (facts [ (ida, (1L, p40)); (idb, (1L, p40)) ])
            Expr.Rat.(lt (ratio a b) (ratio b a))
        in
        Alcotest.check verdict "verdict" "safe" (kind r);
        Alcotest.(check (option int)) "width" (Some 82) r.width);
    t "AN17 refinement is exact at the boundary, for both outcomes" (fun () ->
        (* filter (cond) >>> rank [1 / (a - k)], a in [-10, 10]: safe iff
           the condition excludes a = k. *)
        let a_ = facts [ (ida, (-10L, 10L)) ] in
        let run cond k =
          kind
            (A.policy a_
               Policy.(
                 filter cond
                 >>> rank [ asc Expr.(div_floor (int 1L) (sub a (int k))) ]
                 >>> take 1))
        in
        let safe = "safe" and unsafe = "unsafe: division by zero" in
        List.iter
          (fun (name, cond, k, want) ->
            Alcotest.check verdict name want (run cond k))
          Expr.
            [
              ("a < 0, divisor a", lt a (int 0L), 0L, safe);
              ("a < 0, divisor a + 1", lt a (int 0L), -1L, unsafe);
              ("a <= 0, divisor a - 1", le a (int 0L), 1L, safe);
              ("a <= 0, divisor a", le a (int 0L), 0L, unsafe);
              ("a > 0, divisor a", gt a (int 0L), 0L, safe);
              ("a > 0, divisor a - 1", gt a (int 0L), 1L, unsafe);
              ("a >= 0, divisor a + 1", ge a (int 0L), -1L, safe);
              ("a >= 0, divisor a", ge a (int 0L), 0L, unsafe);
              ("not (a < 0), divisor a", not_ (lt a (int 0L)), 0L, unsafe);
              ("not (a < 0), divisor a + 1", not_ (lt a (int 0L)), -1L, safe);
              ("not (a <= 0), divisor a", not_ (le a (int 0L)), 0L, safe);
              ("not (a <= 0), divisor a - 1", not_ (le a (int 0L)), 1L, unsafe);
              ("not (a > 0), divisor a", not_ (gt a (int 0L)), 0L, unsafe);
              ("not (a > 0), divisor a - 1", not_ (gt a (int 0L)), 1L, safe);
              ("not (a >= 0), divisor a", not_ (ge a (int 0L)), 0L, safe);
              ("not (a >= 0), divisor a + 1", not_ (ge a (int 0L)), -1L, unsafe);
              ("0 < a (operand on the right)", lt (int 0L) a, 0L, safe);
              ("a = 3, divisor a - 3", eq a (int 3L), 3L, unsafe);
              ("a = 3, divisor a", eq a (int 3L), 0L, safe);
              ("not (a = 3) keeps a = 0", not_ (eq a (int 3L)), 0L, unsafe);
            ]);
    t "AN18 PID: safe under memory invariants that the transition preserves"
      (fun () ->
        let named l =
          List.fold_left
            (fun acc (n, r) -> A.assume_name n ~range:r ~origin:"pid test" acc)
            A.no_assumptions l
        in
        let inputs =
          [
            ("pid.setpoint", (0L, 1000L));
            ("pid.measurement", (0L, 1000L));
            ("pid.dt", (1L, 100L));
            ("pid.kp_milli", (0L, 10000L));
            ("pid.ki_milli", (0L, 10000L));
            ("pid.kd_milli", (0L, 10000L));
          ]
        in
        let invariants =
          [
            ("memory.pid.integral", (-500L, 500L));
            ("memory.pid.prev_error", (-1000L, 1000L));
          ]
        in
        let p = Pid.policy ~u_min:(-300L) ~u_max:300L ~i_max:500L in
        let decide, step, _ = A.stateful (named (inputs @ invariants)) p in
        if decide.verdict <> A.Proven_safe then Alcotest.fail (A.explain decide);
        Alcotest.(check bool) "invariants are inductive" true step.inductive;
        Alcotest.(check bool)
          "fits a 32-bit datapath" true
          (match decide.width with Some w -> w <= 32 | None -> false);
        let decide_unknown, _, _ = A.stateful (named inputs) p in
        Alcotest.(check bool)
          "without invariants it is not proved" true
          (decide_unknown.verdict <> A.Proven_safe);
        let _, too_tight, _ =
          A.stateful
            (named
               (inputs
               @ [
                   ("memory.pid.integral", (-100L, 100L));
                   ("memory.pid.prev_error", (-1000L, 1000L));
                 ]))
            p
        in
        Alcotest.(check bool)
          "a range the clamp does not keep is not inductive" false
          too_tight.inductive);
    t "AN19 DRF: shares are safe; the usage invariant is relational (L6)"
      (fun () ->
        let named l =
          List.fold_left
            (fun acc (n, r) -> A.assume_name n ~range:r ~origin:"drf test" acc)
            A.no_assumptions l
        in
        let a_ =
          named
            [
              ("drf.cpu_capacity", (1L, 1_000_000L));
              ("drf.mem_capacity", (1L, 1_000_000L));
              ("drf.cpu_free", (0L, 1_000_000L));
              ("drf.mem_free", (0L, 1_000_000L));
              ("drf.cpu_demand", (1L, 100L));
              ("drf.mem_demand", (1L, 100L));
              ("memory.drf.cpu_used", (0L, 1_000_000L));
              ("memory.drf.mem_used", (0L, 1_000_000L));
            ]
        in
        let decide, step, _ = A.stateful a_ Rational_tests.Drf.policy in
        if decide.verdict <> A.Proven_safe then Alcotest.fail (A.explain decide);
        (* used + demand <= capacity holds in every run (the filter checks
           the free capacity), but intervals cannot express the relation
           between one user's usage and the cluster's free capacity. *)
        Alcotest.(check bool) "not shown inductive" false step.inductive;
        Alcotest.(check (list string))
          "which cells" [ "cpu_used"; "mem_used" ]
          (List.filter_map
             (fun (i : A.invariant) ->
               if i.preserved then None else Some i.cell)
             step.invariants));
    t "AN20 filters do not refine context expressions (C18)" (fun () ->
        (* A context expression is evaluated whether or not a candidate
           passed the filter, so the filter's refinement of a snapshot
           feature must not reach it. Exhaustively: whenever the analysis
           says "safe", no snapshot in the assumed range and no candidate
           set (here the empty one, which skips every filter) fails. *)
        let capc : (snap, item, int64) Expr.t = Expr.snapshot fcap in
        let a_ = facts [ (idcap, (0L, 10L)) ] in
        let no_items = set_exn [] in
        let context_sites =
          [
            ( "compute",
              fun f ->
                Policy.(f >>> compute Expr.(div_floor (ctx_int 100L) cap)) );
            ( "min_of default",
              fun f ->
                Policy.(
                  f
                  >>> min_of Of_set a
                        ~if_empty:Expr.(div_floor (ctx_int 100L) cap)) );
          ]
        in
        List.iter
          (fun (name, wrap) ->
            List.iter
              (fun op ->
                for k = -2 to 12 do
                  let p =
                    wrap
                      Policy.(
                        filter (Expr.cmp op capc (Expr.int (Int64.of_int k))))
                  in
                  if (A.policy a_ p).verdict = A.Proven_safe then
                    for v = 0 to 10 do
                      match
                        Eval.check_and_run p
                          { cap = Some (Int64.of_int v) }
                          no_items
                      with
                      | Ok _ -> ()
                      | Error _ ->
                          Alcotest.failf
                            "%s, filter op %d: proven safe, fails at cap = %d"
                            name k v
                    done
                done)
              Expr.[ Lt; Le; Gt; Ge; Eq ])
          context_sites;
        (* The policy of C18 itself is not proven safe. *)
        let p =
          Policy.(
            filter Expr.(ge capc (int 1L))
            >>> compute Expr.(div_floor (ctx_int 100L) cap))
        in
        Alcotest.(check bool)
          "C18 not proven safe" true
          ((A.policy a_ p).verdict <> A.Proven_safe));
    (* ---- Limitations ---- *)
    t "L1 relational facts are lost: b - a > 0 after a < b" (fun () ->
        let p =
          Policy.(
            filter Expr.(lt a b)
            >>> rank [ asc Expr.(div_floor (int 1L) (sub b a)) ]
            >>> take 1)
        in
        let a_ = facts [ (ida, (0L, 10L)); (idb, (0L, 10L)) ] in
        Alcotest.check verdict "verdict" "inconclusive" (kind (A.policy a_ p));
        (* Yet it never fails: exhaustively, over the whole assumed box. *)
        for x = 0 to 10 do
          for y = 0 to 10 do
            match
              Eval.check_and_run p snap0
                (set_exn [ item ~a:(Int64.of_int x) ~b:(Int64.of_int y) "c" ])
            with
            | Ok _ -> ()
            | Error _ -> Alcotest.failf "failed at a=%d b=%d" x y
          done
        done);
    t "L2 non-relational: a - a is never out of range, but not proved"
      (fun () ->
        let r =
          A.expr (facts [ (ida, (Int64.min_int, max64)) ]) Expr.(sub a a)
        in
        Alcotest.check verdict "verdict" "inconclusive" (kind r));
    t "L3 rational representability is decided by a sufficient condition"
      (fun () ->
        (* a/2^62 + a/2^62 = a/2^61 always fits, but its unreduced numerator
           2^63 a does not. *)
        let p62 = Expr.int 0x4000000000000000L in
        let e = Expr.Rat.(add (ratio a p62) (ratio a p62)) in
        let r =
          A.expr (facts [ (ida, (0L, 1L)) ]) (Expr.Rat.round ~rounding:Floor e)
        in
        Alcotest.check verdict "verdict" "inconclusive" (kind r);
        List.iter
          (fun x ->
            match
              Expr.eval snap0 ~id:"c" (item ~a:x "c")
                (Expr.Rat.round ~rounding:Floor e)
            with
            | Ok _ -> ()
            | Error _ -> Alcotest.fail "it never fails")
          [ 0L; 1L ]);
    t "L4 unsafe is relative to the contracts, not to correlations in data"
      (fun () ->
        (* If an adapter always supplies a = b + 1, this never divides by
           zero; the contracts do not say so, and the witness a = b is a
           counterexample to the contracts, not to the data. *)
        let r =
          A.expr
            (facts [ (ida, (0L, 10L)); (idb, (0L, 10L)) ])
            Expr.(div_floor (int 1L) (sub a b))
        in
        Alcotest.check verdict "verdict" "unsafe: division by zero" (kind r));
    t "L5 rational comparisons do not refine ranges" (fun () ->
        let p =
          Policy.(
            filter
              Expr.Rat.(
                gt (ratio a (Expr.int 1L)) (ratio (Expr.int 0L) (Expr.int 1L)))
            >>> rank [ asc Expr.(div_floor (int 1L) a) ]
            >>> take 1)
        in
        Alcotest.check verdict "verdict" "inconclusive"
          (kind (A.policy (facts [ (ida, (0L, 10L)) ]) p)));
  ]

(* ---- Random expressions ---- *)

type ast =
  | A_
  | B_
  | Lit of int64
  | Op of Expr.arith * ast * ast
  | Md of Value.rounding * ast * ast * ast
  | Rnd of Value.rounding * q

and q = Of of ast | Ratio of ast * ast | Qop of Expr.rat_op * q * q

let rec to_expr = function
  | A_ -> a
  | B_ -> b
  | Lit n -> Expr.int n
  | Op (op, x, y) -> Expr.arith op (to_expr x) (to_expr y)
  | Md (r, x, y, z) ->
      Expr.mul_div ~rounding:r (to_expr x) (to_expr y) (to_expr z)
  | Rnd (r, x) -> Expr.Rat.round ~rounding:r (to_q x)

and to_q = function
  | Of x -> Expr.Rat.of_int (to_expr x)
  | Ratio (x, y) -> Expr.Rat.ratio (to_expr x) (to_expr y)
  | Qop (op, x, y) -> Expr.Rat.arith op (to_q x) (to_q y)

let ast_to_string e = Expr.to_string (to_expr e)

let lit =
  G.oneof_weighted
    [
      (4, G.map Int64.of_int (G.int_range (-20) 20));
      (1, G.oneof_list [ max64; Int64.min_int; 0x40000000L; 1000L; -1L ]);
    ]

let rounding = G.oneof_list Value.[ Floor; Ceil; Half_even ]

let gen_ast ~rationals =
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
          G.fix
            (fun qself m ->
              if m = 0 then G.map (fun x -> Of x) sub
              else
                G.oneof
                  [
                    G.map (fun x -> Of x) sub;
                    G.map2 (fun x y -> Ratio (x, y)) sub sub;
                    G.map3
                      (fun op x y -> Qop (op, x, y))
                      (G.oneof_list Expr.[ Radd; Rsub; Rmul; Rdiv; Rmin; Rmax ])
                      (qself (m - 1))
                      (qself (m - 1));
                  ])
            1
        in
        G.oneof_weighted
          ([
             (1, leaf);
             ( 5,
               G.map3
                 (fun op x y -> Op (op, x, y))
                 (G.oneof_list
                    Expr.[ Add; Sub; Mul; Min; Max; Div_floor; Div_ceil ])
                 sub sub );
             ( 1,
               G.map3
                 (fun r (x, y) z -> Md (r, x, y, z))
                 rounding (G.pair sub sub) sub );
           ]
          @
          if rationals then
            [ (2, G.map2 (fun r x -> Rnd (r, x)) rounding qgen) ]
          else []))

let edge =
  G.oneof_weighted
    [
      (4, G.map Int64.of_int (G.int_range (-30) 30));
      ( 2,
        G.oneof_list
          [ max64; Int64.min_int; 0x3FFFFFFFL; -0x40000000L; 0x100000000L ] );
      (1, G.map Int64.of_int G.int);
    ]

let range =
  G.map
    (fun (x, y) -> if Int64.compare x y <= 0 then (x, y) else (y, x))
    (G.pair edge edge)

(* Concrete points of a range: its ends, a few values near 0, the middle. *)
let points (lo, hi) extra =
  let mid = Int64.add (Int64.div lo 2L) (Int64.div hi 2L) in
  List.sort_uniq compare
    (List.filter
       (fun x -> Int64.compare lo x <= 0 && Int64.compare x hi <= 0)
       [ lo; hi; 0L; 1L; -1L; mid; extra; Int64.succ lo; Int64.pred hi ])

type case = { e : ast; ra : int64 * int64; rb : int64 * int64; extra : int64 }

let gen_case ~rationals =
  G.map
    (fun (e, ra, rb, extra) -> { e; ra; rb; extra })
    (G.quad (gen_ast ~rationals) range range edge)

let print_case c =
  Printf.sprintf "%s with a in [%Ld, %Ld], b in [%Ld, %Ld]" (ast_to_string c.e)
    (fst c.ra) (snd c.ra) (fst c.rb) (snd c.rb)

let arb ~rationals = QCheck.make ~print:print_case (gen_case ~rationals)
let assumptions_of c = facts [ (ida, c.ra); (idb, c.rb) ]

let each_point c f =
  List.iter
    (fun x -> List.iter (fun y -> f x y) (points c.rb c.extra))
    (points c.ra c.extra)

let test ?(count = 400) = QCheck.Test.make ~count

let soundness =
  test
    ~name:"AN-S results lie in range; only open checks fail; safe never fails"
    (arb ~rationals:true) (fun c ->
      let e = to_expr c.e in
      let r = A.expr (assumptions_of c) e in
      let open_ = A.required_checks r in
      each_point c (fun x y ->
          match Expr.eval snap0 ~id:"c" (item ~a:x ~b:y "c") e with
          | Ok v ->
              let inside =
                match r.result with
                | Some i -> Interval.mem (Wide.of_int64 v) i
                | None -> false
              in
              if not inside then
                QCheck.Test.fail_reportf "a=%Ld b=%Ld: %Ld outside %s" x y v
                  (match r.result with
                  | Some i -> Interval.to_string i
                  | None -> "none")
          | Error err -> (
              if r.verdict = A.Proven_safe then
                QCheck.Test.fail_reportf "proven safe, but a=%Ld b=%Ld: %s" x y
                  (Error.to_string err);
              match classify err with
              | Some (failure, at) ->
                  if
                    not
                      (List.exists
                         (fun (_, n, f) -> f = failure && n = at)
                         open_)
                  then
                    QCheck.Test.fail_reportf
                      "a=%Ld b=%Ld: %s at %s was proved impossible" x y
                      (A.failure_to_string failure)
                      at
              | None -> ()));
      true)

let witnesses =
  test ~name:"AN-W witnesses replay through the ordinary evaluator"
    (arb ~rationals:true) (fun c ->
      let e = to_expr c.e in
      match (A.expr (assumptions_of c) e).verdict with
      | Proven_unsafe { failure; witness; _ } -> (
          let it = witness_item ~da:(fst c.ra) ~db:(fst c.rb) witness in
          let in_range (lo, hi) v =
            Int64.compare lo v <= 0 && Int64.compare v hi <= 0
          in
          if not (in_range c.ra it.a && in_range c.rb it.b) then
            QCheck.Test.fail_reportf "witness outside the assumptions";
          match Expr.eval snap0 ~id:"witness" it e with
          | Error err -> (
              match classify err with
              | Some (f, _) when f = failure -> true
              | _ ->
                  QCheck.Test.fail_reportf "replay failed differently: %s"
                    (Error.to_string err))
          | Ok _ -> QCheck.Test.fail_reportf "replay succeeded")
      | _ -> true)

(* The exact value of every integer node, in evaluation order, stopping at
   the first failure as the evaluator does. *)
exception Stop

let oracle x y e =
  let seen = ref [] in
  let fits v = Big.compare v Big.min64 >= 0 && Big.compare v Big.max64 <= 0 in
  let record v = seen := v :: !seen in
  let rec go = function
    | A_ -> Big.of_int64 x
    | B_ -> Big.of_int64 y
    | Lit n ->
        record (Big.of_int64 n);
        Big.of_int64 n
    | Op (op, l, r) ->
        let l = go l in
        let r = go r in
        let v =
          match op with
          | Add -> Big.add l r
          | Sub -> Big.sub l r
          | Mul -> Big.mul l r
          | Min -> if Big.compare l r <= 0 then l else r
          | Max -> if Big.compare l r >= 0 then l else r
          | Div_floor | Div_ceil ->
              if r.Big.sign = 0 then raise Stop
              else Big.round (if op = Div_floor then Floor else Ceil) l r
        in
        record v;
        if fits v then v else raise Stop
    | Md (rd, l, m, r) ->
        let l = go l in
        let m = go m in
        let r = go r in
        let p = Big.mul l m in
        record p;
        if r.Big.sign = 0 then raise Stop;
        let v = Big.round rd p r in
        record v;
        if fits v then v else raise Stop
    | Rnd _ -> assert false
  in
  let result = try Some (go e) with Stop -> None in
  (result, !seen)

let rec reads leaf = function
  | (A_ | B_) as l -> l = leaf
  | Lit _ -> false
  | Op (_, x, y) -> reads leaf x || reads leaf y
  | Md (_, x, y, z) -> reads leaf x || reads leaf y || reads leaf z
  | Rnd _ -> assert false

let pow2 k =
  let rec go k acc =
    if k = 0 then acc else go (k - 1) (Big.mul acc (Big.of_int 2))
  in
  go k (Big.of_int 1)

let fits_width w v =
  let half = pow2 (w - 1) in
  Big.compare v (Big.neg half) >= 0
  && Big.compare v (Big.sub half (Big.of_int 1)) <= 0

let widths =
  test ~name:"AN-B exact intermediates fit the reported width; oracle agrees"
    (arb ~rationals:false) (fun c ->
      let e = to_expr c.e in
      let r = A.expr (assumptions_of c) e in
      each_point c (fun x y ->
          let result, seen = oracle x y c.e in
          (match (result, Expr.eval snap0 ~id:"c" (item ~a:x ~b:y "c") e) with
          | Some v, Ok w when Big.to_string v = Int64.to_string w -> ()
          | None, Error _ -> ()
          | _ ->
              QCheck.Test.fail_reportf
                "oracle and evaluator disagree at a=%Ld b=%Ld" x y);
          match r.width with
          | None -> ()
          | Some w ->
              List.iter
                (fun v ->
                  if not (fits_width w v) then
                    QCheck.Test.fail_reportf
                      "a=%Ld b=%Ld: %s needs more than %d bits" x y
                      (Big.to_string v) w)
                ((if reads A_ c.e then [ Big.of_int64 x ] else [])
                @ (if reads B_ c.e then [ Big.of_int64 y ] else [])
                @ seen));
      true)

(* Predicates over a and b, with negation, conjunction and disjunction, so
   that refinement is exercised for both outcomes of every connective. *)
type pred =
  | P_cmp of Expr.cmp * ast * ast
  | P_not of pred
  | P_and of pred * pred
  | P_or of pred * pred

let rec to_pred = function
  | P_cmp (op, x, y) -> Expr.cmp op (to_expr x) (to_expr y)
  | P_not p -> Expr.not_ (to_pred p)
  | P_and (p, q) -> Expr.and_ (to_pred p) (to_pred q)
  | P_or (p, q) -> Expr.or_ (to_pred p) (to_pred q)

let gen_pred =
  let leaf = G.oneof [ G.return A_; G.return B_; G.map (fun n -> Lit n) lit ] in
  G.sized_size (G.int_range 0 3)
  @@ G.fix (fun self n ->
      let atom =
        G.map3
          (fun op x y -> P_cmp (op, x, y))
          (G.oneof_list Expr.[ Lt; Le; Gt; Ge; Eq ])
          leaf leaf
      in
      if n = 0 then atom
      else
        G.oneof
          [
            atom;
            G.map (fun p -> P_not p) (self (n - 1));
            G.map2 (fun p q -> P_and (p, q)) (self (n - 1)) (self (n - 1));
            G.map2 (fun p q -> P_or (p, q)) (self (n - 1)) (self (n - 1));
          ])

let policies =
  test ~count:400 ~name:"AN-P proven-safe filtered policies run without failure"
    (QCheck.make
       ~print:(fun (pr, c) ->
         Printf.sprintf "filter (%s) >>> rank [%s]"
           (Expr.to_string (to_pred pr))
           (print_case c))
       G.(pair gen_pred (gen_case ~rationals:true)))
    (fun (pr, c) ->
      let p =
        Policy.(filter (to_pred pr) >>> rank [ asc (to_expr c.e) ] >>> take 3)
      in
      let r = A.policy (assumptions_of c) p in
      let items = ref [] in
      each_point c (fun x y ->
          items :=
            item ~a:x ~b:y (Printf.sprintf "c%d" (List.length !items)) :: !items);
      (match r.verdict with
      | Proven_safe -> (
          match Eval.check_and_run p snap0 (set_exn !items) with
          | Ok _ -> ()
          | Error errs ->
              QCheck.Test.fail_reportf "proven safe, but %s"
                (String.concat "; " (List.map Error.to_string errs)))
      | _ -> ());
      true)

let properties =
  List.map QCheck_alcotest.to_alcotest
    [ soundness; witnesses; widths; policies ]
