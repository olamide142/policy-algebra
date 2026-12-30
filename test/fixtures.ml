(* A minimal generic test domain plus result helpers. *)

open Policy_algebra

type item = { id : string; a : int64; b : int64; cost : int64 }
type snap = { cap : int64 option }

let ns = "test"
let resource = Value.Measure.Named "resource"

let int_feature ?(measure = Value.Measure.Unitless) name get =
  (* Test getters are pure functions of the item, and say so (ADR 0017):
     otherwise rewrites that reorder reads, such as filter fusion, are
     blocked. *)
  Feature.candidate ~purity:Pure ~namespace:ns ~name ~ty:Value.Int ~measure
    (fun (_ : snap) (it : item) -> get it)

let fa = int_feature "a" (fun it -> Some it.a)
let fb = int_feature "b" (fun it -> Some it.b)
let fcost = int_feature ~measure:resource "cost" (fun it -> Some it.cost)

(* Missing for any candidate whose id starts with "missing". *)
let fmaybe =
  int_feature "maybe" (fun it ->
      if String.starts_with ~prefix:"missing" it.id then None else Some it.a)

(* Missing for any candidate whose id starts with "nob". *)
let fmaybe_b =
  int_feature "maybe_b" (fun it ->
      if String.starts_with ~prefix:"nob" it.id then None else Some it.b)

let fcap =
  Feature.snapshot ~purity:Pure ~namespace:ns ~name:"cap" ~ty:Value.Int
    ~measure:resource (fun s -> s.cap)

let a = Expr.field fa
let b = Expr.field fb
let cost = Expr.field fcost
let maybe = Expr.field fmaybe
let maybe_b = Expr.field fmaybe_b
let cap = Expr.ctx_field fcap
let item ?(a = 0L) ?(b = 0L) ?(cost = 0L) id = { id; a; b; cost }
let snap0 = { cap = Some 5L }

let set_exn items =
  match Candidate_set.of_list ~id:(fun it -> it.id) items with
  | Ok s -> s
  | Error e -> Alcotest.failf "fixture: %s" (Error.to_string e)

let run_exn policy snap items =
  match Eval.check_and_run policy snap (set_exn items) with
  | Ok v -> v
  | Error errs ->
      Alcotest.failf "unexpected errors: %s"
        (String.concat "; " (List.map Error.to_string errs))

let run_errors policy snap items =
  match Eval.check_and_run policy snap (set_exn items) with
  | Ok _ -> Alcotest.fail "expected an error"
  | Error errs -> errs

let error = Alcotest.testable Error.pp Error.equal
let ids = Alcotest.(list string)
