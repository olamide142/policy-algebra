(* Multiplication, division and the unit algebra (ADR 0007).

   Each property compares the library with an independent formulation:
   - multiplication against the CERT bound-based overflow test (the library
     instead divides the wrapped product back);
   - floor and ceiling division against their defining inequalities
     ([q*b <= a < (q+1)*b] for floor, with b > 0, and so on);
   - units against the group laws. *)

open Policy_algebra
open Fixtures
module G = QCheck.Gen
module M = Value.Measure

let test = QCheck.Test.make ~count:500

let edge =
  G.oneof_weighted
    [
      (3, G.map Int64.of_int (G.int_range (-1000) 1000));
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
            3037000499L;
            3037000500L;
            -3037000500L;
          ] );
      (2, G.map Int64.of_int G.int);
    ]

let arb_pair =
  QCheck.make
    ~print:(fun (x, y) -> Printf.sprintf "x = %Ld, y = %Ld" x y)
    G.(pair edge edge)

(* CERT INT32-C style: compare against bounds computed by division, before
   multiplying. *)
let ref_mul a b =
  let open Int64 in
  let overflow =
    if compare a 0L > 0 then
      if compare b 0L > 0 then compare a (div max_int b) > 0
      else compare b (div min_int a) < 0
    else if compare b 0L > 0 then compare a (div min_int b) < 0
    else a <> 0L && compare b (div max_int a) < 0
  in
  if overflow then None else Some (mul a b)

type r = V of int64 | Overflow | Zero

let eval_on x y e =
  match Expr.eval snap0 ~id:"t" (item ~a:x ~b:y "t") e with
  | Ok v -> V v
  | Error (Error.Overflow _) -> Overflow
  | Error (Error.Division_by_zero _) -> Zero
  | Error e -> QCheck.Test.fail_reportf "unexpected %s" (Error.to_string e)

(* Floor and ceiling by definition, without overflow. With t = Int64.div a b
   (truncation), floor(a/b) is t or t - 1 and ceil(a/b) is t or t + 1. q is
   the floor iff r = a - q*b satisfies 0 <= r < b (b > 0) or b < r <= 0
   (b < 0); the ceiling iff -b < r <= 0 (b > 0) or 0 <= r < -b (b < 0).
   r is computed with wrapping arithmetic. That is exact here: the true r is
   small, and a wrong q in the candidate window differs by 1, which would
   change r by b, not by a multiple of 2^64. *)
let remainder a b q = Int64.sub a (Int64.mul q b)

let is_floor a b q =
  let t = Int64.div a b in
  (q = t || q = Int64.pred t)
  &&
  let r = remainder a b q in
  if Int64.compare b 0L > 0 then
    Int64.compare r 0L >= 0 && Int64.compare r b < 0
  else Int64.compare r 0L <= 0 && Int64.compare r b > 0

let is_ceil a b q =
  let t = Int64.div a b in
  (q = t || q = Int64.succ t)
  &&
  let r = remainder a b q in
  if Int64.compare b 0L > 0 then
    Int64.compare r 0L <= 0 && Int64.compare (Int64.add r b) 0L > 0
  else Int64.compare r 0L >= 0 && Int64.compare (Int64.add r b) 0L < 0

let arith_laws =
  [
    test ~name:"M1 mul is exact or reports overflow" arb_pair (fun (x, y) ->
        eval_on x y Expr.(mul a b)
        = match ref_mul x y with Some v -> V v | None -> Overflow);
    test ~name:"M2 mul commutes, failures included" arb_pair (fun (x, y) ->
        eval_on x y Expr.(mul a b) = eval_on x y Expr.(mul b a));
    test ~name:"D1 div_floor is the floor, or a typed failure" arb_pair
      (fun (x, y) ->
        match eval_on x y Expr.(div_floor a b) with
        | Zero -> y = 0L
        | Overflow -> x = Int64.min_int && y = -1L
        | V q -> y <> 0L && is_floor x y q);
    test ~name:"D2 div_ceil is the ceiling, or a typed failure" arb_pair
      (fun (x, y) ->
        match eval_on x y Expr.(div_ceil a b) with
        | Zero -> y = 0L
        | Overflow -> x = Int64.min_int && y = -1L
        | V q -> y <> 0L && is_ceil x y q);
    test ~name:"D3 ceil = floor exactly when b divides a" arb_pair
      (fun (x, y) ->
        QCheck.assume (y <> 0L && not (x = Int64.min_int && y = -1L));
        let f = eval_on x y Expr.(div_floor a b)
        and c = eval_on x y Expr.(div_ceil a b) in
        match (f, c) with
        | V f, V c -> if Int64.rem x y = 0L then f = c else Int64.succ f = c
        | _ -> false);
  ]

(* ---------- Units ---------- *)

let gen_unit =
  G.(
    map
      (fun ps -> M.Product ps)
      (list_size (int_range 0 4)
         (pair
            (oneof_list [ "tick"; "token"; "replica"; "byte" ])
            (int_range (-2) 2))))

let arb_units3 =
  QCheck.make
    ~print:(fun (a, b, c) ->
      String.concat " | " (List.map M.to_string [ a; b; c ]))
    G.(triple gen_unit gen_unit gen_unit)

let unit_laws =
  [
    test ~name:"U1 unit multiplication is a commutative group" arb_units3
      (fun (x, y, z) ->
        M.equal (M.mul x y) (M.mul y x)
        && M.equal (M.mul (M.mul x y) z) (M.mul x (M.mul y z))
        && M.equal (M.mul x M.Unitless) x
        && M.equal (M.div x x) M.Unitless
        && M.equal (M.mul (M.div x y) y) x);
  ]

let rate = M.per (Named "token") (Named "tick")

let unit_tests =
  let t name f = Alcotest.test_case name `Quick f in
  let tick = M.Named "tick" and token = M.Named "token" in
  let mk name measure =
    Expr.field (int_feature ~measure name (fun it -> Some it.a))
  in
  let elapsed = mk "elapsed" tick
  and r = mk "rate" rate
  and tokens = mk "tokens" token in
  let errors e = Check.expr ~node:"t" e in
  [
    t "unit names" (fun () ->
        Alcotest.(check (list string))
          "printed"
          [
            "unitless";
            "tick";
            "token/tick";
            "1/tick";
            "tick^2";
            "byte*token/tick";
          ]
          (List.map M.to_string
             [
               M.div tick tick;
               M.Product [ ("tick", 1) ];
               rate;
               M.div M.Unitless tick;
               M.mul tick tick;
               M.mul (Named "byte") rate;
             ]));
    t "derived units check" (fun () ->
        Alcotest.(check int)
          "tick * token/tick + token" 0
          (List.length (errors Expr.(add tokens (mul elapsed r))));
        Alcotest.(check int)
          "tick + token is rejected" 1
          (List.length (errors Expr.(add tokens elapsed)));
        Alcotest.(check int)
          "literal scalar in mul" 0
          (List.length (errors Expr.(add elapsed (mul (int 2L) elapsed))));
        Alcotest.(check bool)
          "token / rate is tick" true
          (match Expr.measure Expr.(div_ceil tokens r) with
          | Some m -> M.equal m tick
          | None -> false));
    t "multiplication edge cases" (fun () ->
        (* Int64.div min_int (-1) wraps to min_int, so a check that divides
           the product back must special-case these; random generation
           rarely hits them. *)
        let cases =
          [
            (Int64.min_int, -1L);
            (-1L, Int64.min_int);
            (Int64.min_int, 1L);
            (Int64.max_int, -1L);
            (3037000500L, 3037000500L);
            (3037000499L, 3037000499L);
            (Int64.min_int, 0L);
            (2L, Int64.min_int);
          ]
        in
        List.iter
          (fun (x, y) ->
            Alcotest.(check (option int64))
              (Printf.sprintf "%Ld * %Ld" x y)
              (ref_mul x y) (Value.checked_mul x y))
          cases);
    t "division by zero is typed" (fun () ->
        match
          Expr.eval snap0 ~id:"x" (item ~a:7L ~b:0L "x") Expr.(div_floor a b)
        with
        | Error (Error.Division_by_zero { candidate = Some "x"; _ }) -> ()
        | _ -> Alcotest.fail "expected Division_by_zero");
  ]

let properties = List.map QCheck_alcotest.to_alcotest (arith_laws @ unit_laws)
