(* Exact rationals and fixed-point rescaling (ADR 0022).

   Every operation is compared with an independent oracle, [Big]: signed
   integers of unbounded size in base-10000 decimal limbs, with schoolbook
   multiplication, long division by digit search and Euclid's gcd. It shares
   neither representation (binary words, sign and magnitude) nor algorithms
   (shift-subtract division, Stein's gcd) with [Wide].

   Laws:
   - W1-W2: wide products, sums, comparisons and rounding agree with the
     oracle;
   - FX1: [mul_div] is the exactly rounded quotient, failing only when it
     does not fit; FX2: it is defined whenever the naive [mul] then divide
     is, with the same value (it refines it); FX3-FX4: known answers;
   - Q1-Q4: [make], arithmetic, comparison and rounding agree with the oracle;
     rounding never fails;
   - Q5: [add] and [mul] commute exactly (same result, failures included);
     associativity and distributivity hold for values where both sides
     succeed (C16: one side can overflow when the other does not);
   - RK1: ranking by an exact rational key matches the oracle's order;
   - C17: rounded shares tie candidates whose exact shares differ;
   - U3: rational units;
   - DRF1-DRF3: dominant resource fairness, by the paper's example and
     against a reference implementation. *)

open Policy_algebra
open Fixtures
module G = QCheck.Gen
module Q = Value.Q

(* ---- The oracle ---- *)

module Big = struct
  let base = 10000

  (* Little-endian limbs, no high zero limbs; [sign = 0] iff [mag = []]. *)
  type t = { sign : int; mag : int list }

  let zero = { sign = 0; mag = [] }

  let norm l =
    let rec drop = function 0 :: r -> drop r | l -> l in
    List.rev (drop (List.rev l))

  let mk sign mag = match norm mag with [] -> zero | m -> { sign; mag = m }

  let of_string s =
    let neg = s.[0] = '-' in
    let d = if neg then String.sub s 1 (String.length s - 1) else s in
    let rec go i acc =
      if i <= 0 then List.rev acc
      else
        let j = max 0 (i - 4) in
        go j (int_of_string (String.sub d j (i - j)) :: acc)
    in
    mk (if neg then -1 else 1) (go (String.length d) [])

  let of_int64 n = of_string (Int64.to_string n)
  let of_int n = of_string (string_of_int n)

  let to_string x =
    match List.rev x.mag with
    | [] -> "0"
    | top :: rest ->
        (if x.sign < 0 then "-" else "")
        ^ string_of_int top
        ^ String.concat "" (List.map (Printf.sprintf "%04d") rest)

  let cmp_mag a b =
    let la = List.length a and lb = List.length b in
    if la <> lb then compare la lb else compare (List.rev a) (List.rev b)

  let add_mag a b =
    let rec go a b c =
      match (a, b) with
      | [], [] -> if c = 0 then [] else [ c ]
      | x :: a, [] | [], x :: a ->
          let s = x + c in
          (s mod base) :: go a [] (s / base)
      | x :: a, y :: b ->
          let s = x + y + c in
          (s mod base) :: go a b (s / base)
    in
    norm (go a b 0)

  (* a >= b *)
  let sub_mag a b =
    let rec go a b br =
      match (a, b) with
      | [], _ -> []
      | x :: a, y :: b ->
          let d = x - y - br in
          if d < 0 then (d + base) :: go a b 1 else d :: go a b 0
      | x :: a, [] ->
          let d = x - br in
          if d < 0 then (d + base) :: go a [] 1 else d :: go a [] 0
    in
    norm (go a b 0)

  let mul_mag a b =
    if a = [] || b = [] then []
    else
      let a = Array.of_list a and b = Array.of_list b in
      let r = Array.make (Array.length a + Array.length b + 1) 0 in
      Array.iteri
        (fun i x -> Array.iteri (fun j y -> r.(i + j) <- r.(i + j) + (x * y)) b)
        a;
      for k = 0 to Array.length r - 2 do
        r.(k + 1) <- r.(k + 1) + (r.(k) / base);
        r.(k) <- r.(k) mod base
      done;
      norm (Array.to_list r)

  let neg x = { x with sign = -x.sign }

  let add a b =
    if a.sign = 0 then b
    else if b.sign = 0 then a
    else if a.sign = b.sign then mk a.sign (add_mag a.mag b.mag)
    else
      let c = cmp_mag a.mag b.mag in
      if c = 0 then zero
      else if c > 0 then mk a.sign (sub_mag a.mag b.mag)
      else mk b.sign (sub_mag b.mag a.mag)

  let sub a b = add a (neg b)
  let mul a b = mk (a.sign * b.sign) (mul_mag a.mag b.mag)

  let compare a b =
    if a.sign <> b.sign then compare a.sign b.sign
    else if a.sign >= 0 then cmp_mag a.mag b.mag
    else cmp_mag b.mag a.mag

  (* Long division of magnitudes, most significant limb first; each quotient
     digit is the largest d with b * d <= remainder, found by binary search. *)
  let divmod_mag a b =
    let q = ref [] and r = ref [] in
    List.iter
      (fun limb ->
        r := norm (limb :: !r);
        let lo = ref 0 and hi = ref (base - 1) in
        while !lo < !hi do
          let mid = (!lo + !hi + 1) / 2 in
          if cmp_mag (mul_mag b [ mid ]) !r <= 0 then lo := mid
          else hi := mid - 1
        done;
        r := sub_mag !r (mul_mag b [ !lo ]);
        q := !lo :: !q)
      (List.rev a);
    (norm !q, !r)

  (* Truncating division; the remainder has the dividend's sign. *)
  let tdiv a b =
    let q, r = divmod_mag a.mag b.mag in
    (mk (a.sign * b.sign) q, mk a.sign r)

  let one = of_int 1
  let is_even x = match x.mag with [] -> true | d :: _ -> d mod 2 = 0

  let round mode a b =
    let q, r = tdiv a b in
    let floor = if r.sign <> 0 && a.sign <> b.sign then sub q one else q in
    match mode with
    | Value.Floor -> floor
    | Ceil -> if r.sign <> 0 && a.sign = b.sign then add q one else q
    | Half_even ->
        let d = sub a (mul floor b) in
        let c = cmp_mag (mul_mag d.mag [ 2 ]) b.mag in
        if c > 0 || (c = 0 && not (is_even floor)) then add floor one else floor

  let rec gcd_mag a b = if b = [] then a else gcd_mag b (snd (divmod_mag a b))
  let min64 = of_int64 Int64.min_int
  let max64 = of_int64 Int64.max_int

  let to_int64 x =
    if compare x min64 >= 0 && compare x max64 <= 0 then
      Some (Int64.of_string (to_string x))
    else None

  (* Lowest terms with a positive denominator; [None] unless both fit. *)
  let reduce n d =
    let g = { sign = 1; mag = gcd_mag n.mag d.mag } in
    let n = fst (tdiv n g) and d = fst (tdiv d g) in
    let n, d = if d.sign < 0 then (neg n, neg d) else (n, d) in
    match (to_int64 n, to_int64 d) with
    | Some n, Some d -> Some (n, d)
    | _ -> None
end

(* ---- Generators ---- *)

let edge =
  G.oneof_weighted
    [
      (3, G.map Int64.of_int (G.int_range (-50) 50));
      ( 2,
        G.oneof_list
          [
            Int64.max_int;
            Int64.min_int;
            Int64.pred Int64.max_int;
            Int64.succ Int64.min_int;
            0L;
            1L;
            -1L;
            2L;
            -2L;
            0x4000000000000000L;
            0xC000000000000000L;
            0x100000000L;
            3037000499L;
            -3037000500L;
          ] );
      (3, G.map Int64.of_int G.int);
      ( 1,
        G.map2
          (fun a b -> Int64.mul (Int64.of_int a) (Int64.of_int b))
          (G.int_range (-100000) 100000)
          (G.int_range (-100000) 100000) );
    ]

let rounding = G.oneof_list Value.[ Floor; Ceil; Half_even ]
let rounding_name = Value.rounding_to_string
let big = Big.of_int64
let bstr = Big.to_string
let test ?(count = 1000) = QCheck.Test.make ~count

let arb4 =
  QCheck.make
    ~print:(fun (r, (a, b, c, d)) ->
      Printf.sprintf "%s a=%Ld b=%Ld c=%Ld d=%Ld" (rounding_name r) a b c d)
    G.(pair rounding (quad edge edge edge edge))

(* A rational from two edge values, if they make one. *)
let rat =
  G.map
    (fun (n, d) -> match Q.make n d with Some q -> q | None -> Q.of_int n)
    G.(pair edge edge)

let qstr q = Printf.sprintf "%Ld/%Ld" (Q.num q) (Q.den q)
let qbig q = (big (Q.num q), big (Q.den q))
let qeq q = function Some (n, d) -> Q.num q = n && Q.den q = d | None -> false

let check_q what got want =
  match (got, want) with
  | None, None -> true
  | Some q, (Some _ as w) when qeq q w -> true
  | _ ->
      QCheck.Test.fail_reportf "%s: got %s, oracle %s" what
        (match got with Some q -> qstr q | None -> "None")
        (match want with
        | Some (n, d) -> Printf.sprintf "%Ld/%Ld" n d
        | None -> "None")

let arb_q3 =
  QCheck.make
    ~print:(fun (a, b, c) -> String.concat " " (List.map qstr [ a; b; c ]))
    G.(triple rat rat rat)

let properties =
  List.map QCheck_alcotest.to_alcotest
    [
      test ~name:"W1 wide products, sums and comparisons match the oracle" arb4
        (fun (_, (a, b, c, d)) ->
          let p = Wide.mul64 a b and q = Wide.mul64 c d in
          let bp = Big.mul (big a) (big b) and bq = Big.mul (big c) (big d) in
          Wide.to_string p = bstr bp
          && Wide.to_string (Wide.add p q) = bstr (Big.add bp bq)
          && Wide.to_string (Wide.sub p q) = bstr (Big.sub bp bq)
          && compare (Wide.compare p q) 0 = compare (Big.compare bp bq) 0
          && Wide.to_int64 (Wide.of_int64 a) = Some a);
      test ~name:"W2 wide rounding division matches the oracle" arb4
        (fun (r, (a, b, c, _)) ->
          QCheck.assume (c <> 0L);
          Wide.to_string (Wide.div_round r (Wide.mul64 a b) (Wide.of_int64 c))
          = bstr (Big.round r (Big.mul (big a) (big b)) (big c)));
      test ~name:"FX1 mul_div is the exactly rounded quotient, if it fits" arb4
        (fun (r, (a, b, c, _)) ->
          let want =
            if c = 0L then None
            else Big.to_int64 (Big.round r (Big.mul (big a) (big b)) (big c))
          in
          Value.mul_div r a b c = want);
      test ~name:"FX2 mul_div refines multiply-then-divide" arb4
        (fun (_, (a, b, c, _)) ->
          let naive f =
            match Value.checked_mul a b with None -> None | Some p -> f p c
          in
          (match naive Value.floor_div with
            | Some q -> Value.mul_div Floor a b c = Some q
            | None -> true)
          &&
          match naive Value.ceil_div with
          | Some q -> Value.mul_div Ceil a b c = Some q
          | None -> true);
      test ~name:"Q1 make reduces exactly, failing only when it cannot fit"
        (QCheck.make
           ~print:(fun (n, d) -> Printf.sprintf "%Ld/%Ld" n d)
           G.(pair edge edge))
        (fun (n, d) ->
          let want = if d = 0L then None else Big.reduce (big n) (big d) in
          check_q "make" (Q.make n d) want);
      test ~name:"Q2 add, sub, mul and div match the oracle" arb_q3
        (fun (x, y, _) ->
          let (xn, xd), (yn, yd) = (qbig x, qbig y) in
          let cross f = f (Big.mul xn yd) (Big.mul yn xd) in
          let dd = Big.mul xd yd in
          check_q "add" (Q.add x y) (Big.reduce (cross Big.add) dd)
          && check_q "sub" (Q.sub x y) (Big.reduce (cross Big.sub) dd)
          && check_q "mul" (Q.mul x y) (Big.reduce (Big.mul xn yn) dd)
          && check_q "div" (Q.div x y)
               (if Q.num y = 0L then None
                else Big.reduce (Big.mul xn yd) (Big.mul xd yn)));
      test ~name:"Q3 comparison is exact; equality, min and max agree with it"
        arb_q3 (fun (x, y, _) ->
          let (xn, xd), (yn, yd) = (qbig x, qbig y) in
          let want = compare (Big.compare (Big.mul xn yd) (Big.mul yn xd)) 0 in
          compare (Q.compare x y) 0 = want
          && Q.equal x y = (want = 0)
          && Q.equal (Q.min x y) (if want <= 0 then x else y)
          && Q.equal (Q.max x y) (if want >= 0 then x else y));
      test ~name:"Q4 rounding matches the oracle and lies between 0 and num"
        (QCheck.make
           ~print:(fun (r, q) -> rounding_name r ^ " " ^ qstr q)
           G.(pair rounding rat))
        (fun (r, q) ->
          let v = Q.round r q in
          let n = Q.num q in
          Some v = Big.to_int64 (Big.round r (big n) (big (Q.den q)))
          && Int64.compare (Int64.min 0L n) v <= 0
          && Int64.compare v (Int64.max 0L n) <= 0);
      test
        ~name:
          "Q5 commutative exactly; associative and distributive where defined"
        arb_q3 (fun (x, y, z) ->
          let ( let* ) = Option.bind in
          let same a b =
            match (a, b) with Some a, Some b -> Q.equal a b | _ -> true
          in
          Option.equal Q.equal (Q.add x y) (Q.add y x)
          && Option.equal Q.equal (Q.mul x y) (Q.mul y x)
          && same
               (let* s = Q.add x y in
                Q.add s z)
               (let* s = Q.add y z in
                Q.add x s)
          && same
               (let* s = Q.mul x y in
                Q.mul s z)
               (let* s = Q.mul y z in
                Q.mul x s)
          && same
               (let* s = Q.add y z in
                Q.mul x s)
               (let* p = Q.mul x y in
                let* q = Q.mul x z in
                Q.add p q));
    ]

(* ---- Policies over rationals ---- *)

let share = Expr.Rat.ratio a b

let rank_ids keys items =
  Selection.ids (run_exn Policy.(rank keys >>> take 10) snap0 items)

let rk1 =
  QCheck_alcotest.to_alcotest
    (test ~count:300 ~name:"RK1 ranking by an exact ratio matches the oracle"
       (QCheck.make
          ~print:(fun l ->
            String.concat "; "
              (List.map (fun (x, y) -> Printf.sprintf "%Ld/%Ld" x y) l))
          G.(
            list_size (int_range 1 8)
              (pair edge (map Int64.of_int (int_range 1 1000000)))))
       (fun pairs ->
         let items =
           List.mapi
             (fun i (x, y) -> item ~a:x ~b:y (Printf.sprintf "c%02d" i))
             pairs
         in
         let key (it : Fixtures.item) =
           (Big.of_int64 it.a, Big.of_int64 it.b)
         in
         let oracle =
           List.stable_sort
             (fun (p : Fixtures.item) q ->
               let (pn, pd), (qn, qd) = (key p, key q) in
               let c = Big.compare (Big.mul pn qd) (Big.mul qn pd) in
               if c <> 0 then c else String.compare p.id q.id)
             items
         in
         rank_ids [ Policy.asc_rat share ] items
         = List.map (fun (it : Fixtures.item) -> it.id) oracle))

type outcome = V of int64 | Overflow | Zero | Other of string

let eval_int e it =
  match Expr.eval snap0 ~id:it.id it e with
  | Ok v -> V v
  | Error (Error.Overflow _) -> Overflow
  | Error (Error.Division_by_zero _) -> Zero
  | Error e -> Other (Error.to_string e)

let outcome =
  Alcotest.testable
    (fun f -> function
      | V v -> Format.fprintf f "%Ld" v
      | Overflow -> Format.pp_print_string f "overflow"
      | Zero -> Format.pp_print_string f "division by zero"
      | Other s -> Format.pp_print_string f s)
    ( = )

let t name f = Alcotest.test_case name `Quick f

let unit_tests =
  [
    rk1;
    t "FX3 mul_div does not overflow in the intermediate product" (fun () ->
        let it = item ~a:4_000_000_000_000_000_000L ~b:4L "x" in
        Alcotest.check outcome "naive" Overflow
          (eval_int Expr.(div_floor (mul a b) (int 8L)) it);
        Alcotest.check outcome "mul_div" (V 2_000_000_000_000_000_000L)
          (eval_int Expr.(mul_div ~rounding:Floor a b (int 8L)) it);
        Alcotest.check outcome "final result too large" Overflow
          (eval_int Expr.(mul_div ~rounding:Floor a b (int 1L)) it);
        Alcotest.check outcome "zero divisor" Zero
          (eval_int Expr.(mul_div ~rounding:Floor a b (int 0L)) it));
    t "FX4 half-even rounding sends exact halves to the even neighbour"
      (fun () ->
        List.iter
          (fun (n, want) ->
            Alcotest.(check (option int64))
              (Printf.sprintf "%Ld/2" n) (Some want)
              (Value.mul_div Half_even n 1L 2L))
          [
            (1L, 0L);
            (3L, 2L);
            (5L, 2L);
            (7L, 4L);
            (-1L, 0L);
            (-3L, -2L);
            (-5L, -2L);
            (-7L, -4L);
            (4L, 2L);
          ];
        Alcotest.(check (option int64))
          "2/3 rounds up" (Some 1L)
          (Value.mul_div Half_even 2L 1L 3L);
        (* 65535 * 281479271743489 = 2^64 - 1, so the quotient by 2 is
           exactly max_int + 1/2. *)
        let a = 65535L and b = 281479271743489L in
        Alcotest.(check (option int64))
          "floor (max_int + 1/2)" (Some Int64.max_int)
          (Value.mul_div Floor a b 2L);
        Alcotest.(check (option int64))
          "half-even rounds to 2^63: no fit" None
          (Value.mul_div Half_even a b 2L);
        Alcotest.(check (option int64))
          "-(max_int + 1/2) rounds to min_int" (Some Int64.min_int)
          (Value.mul_div Half_even (Int64.neg a) b 2L));
    t "C16 rational addition is not associative when an intermediate overflows"
      (fun () ->
        let m = Q.of_int Int64.max_int
        and one = Q.one
        and mone = Q.of_int (-1L) in
        Alcotest.(check bool)
          "(max + 1) + -1 fails" true
          (Option.bind (Q.add m one) (fun s -> Q.add s mone) = None);
        Alcotest.(check (option string))
          "max + (1 + -1) succeeds"
          (Some (Int64.to_string Int64.max_int))
          (Option.map Q.to_string
             (Option.bind (Q.add one mone) (fun s -> Q.add m s))));
    t "Q6 reduction and the representation edge" (fun () ->
        Alcotest.(check (option string))
          "2/-4" (Some "-1/2")
          (Option.map Q.to_string (Q.make 2L (-4L)));
        Alcotest.(check (option string))
          "min_int/min_int" (Some "1")
          (Option.map Q.to_string (Q.make Int64.min_int Int64.min_int));
        Alcotest.(check bool)
          "1/min_int cannot be represented" true
          (Q.make 1L Int64.min_int = None);
        Alcotest.(check bool)
          "min_int/-1 cannot be represented" true
          (Q.make Int64.min_int (-1L) = None);
        Alcotest.(check int)
          "1/3 vs 333333333/1000000000" 1
          (Q.compare
             (Option.get (Q.make 1L 3L))
             (Option.get (Q.make 333333333L 1000000000L)));
        Alcotest.(check int)
          "extreme cross products compare exactly" (-1)
          (Q.compare
             (Option.get (Q.make (Int64.pred Int64.max_int) Int64.max_int))
             (Option.get (Q.make Int64.max_int (Int64.pred Int64.max_int)))));
    t "C17 rounded shares tie candidates whose exact shares differ" (fun () ->
        let items = [ item ~a:1L ~b:3L "x"; item ~a:333L ~b:1000L "y" ] in
        Alcotest.(check (list string))
          "per-mille shares tie, id decides" [ "x"; "y" ]
          (rank_ids [ Policy.asc Expr.(div_floor (mul a (int 1000L)) b) ] items);
        Alcotest.(check (list string))
          "exact shares order y first" [ "y"; "x" ]
          (rank_ids [ Policy.asc_rat share ] items);
        Alcotest.(check (list string))
          "equal fractions tie exactly" [ "p"; "q" ]
          (rank_ids
             [ Policy.asc_rat share ]
             [ item ~a:2L ~b:6L "q"; item ~a:1L ~b:3L "p" ]));
    t "rational evaluation errors and their order" (fun () ->
        let it = item ~a:1L ~b:0L "x" in
        let r e = eval_int (Expr.Rat.round ~rounding:Floor e) it in
        Alcotest.check outcome "a / 0" Zero (r share);
        Alcotest.check outcome "x / (0/1)" Zero
          (r Expr.Rat.(div (of_int a) (of_int b)));
        Alcotest.check outcome "1 / min_int" Overflow
          (r (Expr.Rat.ratio (Expr.int 1L) (Expr.int Int64.min_int)));
        (* The numerator is evaluated, and fails, before the zero divisor is
           seen. *)
        let missing = item ~a:1L ~b:0L "missing-x" in
        Alcotest.(check bool)
          "missing numerator reported before division" true
          (match
             Expr.eval snap0 ~id:missing.id missing
               (Expr.Rat.round ~rounding:Floor (Expr.Rat.ratio maybe b))
           with
          | Error (Error.Missing_feature _) -> true
          | _ -> false);
        Alcotest.check outcome "7/2 half-even" (V 4L)
          (eval_int
             (Expr.Rat.round ~rounding:Half_even
                (Expr.Rat.ratio (Expr.int 7L) (Expr.int 2L)))
             it));
    t "U3 rational units" (fun () ->
        let errs e = Check.expr ~node:"t" e in
        let share_r = Expr.Rat.ratio cost cost in
        Alcotest.(check int)
          "cost/cost + a/a is fine" 0
          (List.length
             (errs
                Expr.Rat.(lt (add share_r (ratio a a)) (of_int (Expr.int 1L)))));
        Alcotest.(check int)
          "cost + a is a mismatch" 1
          (List.length (errs Expr.Rat.(add (of_int cost) (of_int a))));
        Alcotest.(check int)
          "comparing cost with a share is a mismatch" 1
          (List.length (errs Expr.Rat.(lt (of_int cost) share_r)));
        Alcotest.(check (option string))
          "ratio has the quotient unit" (Some "unitless")
          (Option.map Value.Measure.to_string (Expr.measure share_r));
        Alcotest.(check (option string))
          "mul_div unit" (Some "resource^2")
          (Option.map Value.Measure.to_string
             (Expr.measure (Expr.mul_div ~rounding:Floor cost cost a)));
        Alcotest.(check (option string))
          "rounding keeps the unit" (Some "resource")
          (Option.map Value.Measure.to_string
             (Check.output_measure
                Policy.(
                  compute
                    (Expr.Rat.round ~rounding:Ceil
                       (Expr.Rat.ratio cap (Expr.ctx_int 3L)))))));
  ]

(* ---- Dominant resource fairness ---- *)

module Drf = Policy_algebra_examples.Drf

let drf_run ~cpu ~mem users =
  match Drf.run ~cpu_capacity:cpu ~mem_capacity:mem users with
  | Ok (order, _) -> order
  | Error es -> Alcotest.fail (String.concat "; " es)

(* Reference DRF with native integers: shares compared by cross
   multiplication (the inputs are small), ties by name. *)
let ref_drf ~cpu ~mem users =
  let used = Hashtbl.create 8 in
  let get n = Option.value (Hashtbl.find_opt used n) ~default:(0, 0) in
  let rec loop acc tc tm steps =
    if steps >= 1000 then List.rev acc
    else
      let fits =
        List.filter (fun (_, c, m) -> c <= cpu - tc && m <= mem - tm) users
      in
      if fits = [] then List.rev acc
      else
        (* share = max (uc/cpu, um/mem) as a fraction p/q *)
        let share n =
          let uc, um = get n in
          if uc * mem >= um * cpu then (uc, cpu) else (um, mem)
        in
        let better (n1, _, _) (n2, _, _) =
          let p1, q1 = share n1 and p2, q2 = share n2 in
          let c = compare (p1 * q2) (p2 * q1) in
          c < 0 || (c = 0 && String.compare n1 n2 < 0)
        in
        let ((n, c, m) as w) =
          List.fold_left
            (fun b x -> if better x b then x else b)
            (List.hd fits) fits
        in
        ignore w;
        let uc, um = get n in
        Hashtbl.replace used n (uc + c, um + m);
        loop (n :: acc) (tc + c) (tm + m) (steps + 1)
  in
  loop [] 0 0 0

let drf_tests =
  [
    t "DRF1 the paper's example: A gets 3 tasks, B gets 2" (fun () ->
        Alcotest.(check (list string))
          "order"
          [ "A"; "B"; "A"; "B"; "A" ]
          (drf_run ~cpu:9L ~mem:18L [ ("A", 1L, 4L); ("B", 3L, 1L) ]));
    t "DRF3 mixing units in a share is rejected" (fun () ->
        let bad =
          Expr.Rat.(
            max_
              (ratio Drf.cpu (Expr.snapshot Drf.mem_capacity))
              (ratio Drf.mem (Expr.snapshot Drf.mem_capacity)))
        in
        Alcotest.(check bool)
          "unit mismatch" true
          (List.exists
             (function Error.Unit_mismatch _ -> true | _ -> false)
             (Check.expr ~node:"share" bad)));
    QCheck_alcotest.to_alcotest
      (test ~count:200 ~name:"DRF2 matches a reference implementation"
         (QCheck.make
            ~print:(fun ((c, m), us) ->
              Printf.sprintf "cpu %d mem %d: %s" c m
                (String.concat ", "
                   (List.map
                      (fun (n, a, b) -> Printf.sprintf "%s<%d,%d>" n a b)
                      us)))
            G.(
              pair
                (pair (int_range 1 40) (int_range 1 40))
                (map
                   (fun ds ->
                     List.mapi
                       (fun i (c, m) -> (Printf.sprintf "u%d" i, c, m))
                       ds)
                   (list_size (int_range 1 4)
                      (pair (int_range 1 6) (int_range 1 6))))))
         (fun ((cpu, mem), users) ->
           let got =
             drf_run ~cpu:(Int64.of_int cpu) ~mem:(Int64.of_int mem)
               (List.map
                  (fun (n, c, m) -> (n, Int64.of_int c, Int64.of_int m))
                  users)
           in
           got = ref_drf ~cpu ~mem users));
  ]

let unit_tests = unit_tests @ drf_tests
