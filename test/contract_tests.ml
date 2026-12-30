(* Feature contracts, the registry and the audit mode (ADR 0013).

   - CT1 registry consistency: duplicates, unknown dependencies, cycles,
     volatility and missingness propagation, malformed ranges;
   - CT2 checking uses: unregistered, mismatched and volatile features;
   - CT3 analyses: partiality, dependencies, sources, freshness;
   - CT4 audit: an impure getter, an out-of-range value and a missing
     never-missing value are detected; a lawful adapter is clean, and
     auditing never changes results;
   - CT5 lens audit: lawful memory passes, two broken accessors are caught;
   - CT6 property: evaluation fails with Missing_feature only for a feature
     the registry reports as partial;
   - CT7 the inference example's policies all satisfy its registry. *)

open Policy_algebra
module IR = Policy_algebra_examples.Inference_requests
module Acc = Policy_algebra_examples.Acceptance
module G = QCheck.Gen

type snap = { now : int64 }
type item = { name : string; score : int64; opt : int64 option }

let u = Value.Measure.Named "u"
let ns = "ct"

let score =
  Feature.candidate ~namespace:ns ~name:"score" ~ty:Value.Int ~measure:u
    (fun _ i -> Some i.score)

let opt =
  Feature.candidate ~namespace:ns ~name:"opt" ~ty:Value.Int ~measure:u
    (fun _ i -> i.opt)

let now =
  Feature.snapshot ~namespace:ns ~name:"now" ~ty:Value.Int ~measure:u (fun s ->
      Some s.now)

let id ?(scope = Feature.Candidate) ?(measure = u) name =
  (* A bare identity, built through a feature for its metadata. *)
  match scope with
  | Feature.Candidate ->
      Feature.id
        (Feature.candidate ~namespace:ns ~name ~ty:Value.Int ~measure
           (fun () () -> None))
  | Snapshot ->
      Feature.snapshot_id
        (Feature.snapshot ~namespace:ns ~name ~ty:Value.Int ~measure (fun () ->
             None))

let registry cs =
  match Registry.of_list cs with
  | Ok r -> r
  | Error es ->
      Alcotest.failf "registry: %s"
        (String.concat "; " (List.map Error.to_string es))

let errors cs = match Registry.of_list cs with Ok _ -> [] | Error es -> es
let error_t = Alcotest.testable Error.pp Error.equal

let check_errors msg expected actual =
  Alcotest.(check (list error_t)) msg expected actual

let invalid name reason =
  Error.Invalid_contract { feature = ns ^ "." ^ name; reason }

let ct1 () =
  let c = Contract.make in
  check_errors "duplicate"
    [ invalid "a" "registered twice" ]
    (errors [ c (id "a"); c (id "a") ]);
  check_errors "unknown dependency"
    [ invalid "a" "depends on unregistered ct.zz" ]
    (errors [ c ~derived_from:[ "ct.zz" ] (id "a") ]);
  (match
     errors
       [
         c ~derived_from:[ "ct.b" ] (id "a");
         c ~derived_from:[ "ct.c" ] (id "b");
         c ~derived_from:[ "ct.a" ] (id "c");
       ]
   with
  | [ Error.Dependency_cycle cyc ] ->
      Alcotest.(check (list string))
        "cycle members" [ "ct.a"; "ct.b"; "ct.c" ]
        (List.sort_uniq compare cyc);
      Alcotest.(check string)
        "closed" (List.hd cyc)
        (List.nth cyc (List.length cyc - 1))
  | es -> Alcotest.failf "expected one cycle, got %d errors" (List.length es));
  check_errors "volatility propagates"
    [ invalid "a" "derived from volatile ct.clock but declared deterministic" ]
    (errors
       [
         c ~determinism:(Volatile "wall clock") (id "clock");
         c ~derived_from:[ "ct.clock" ] (id "a");
       ]);
  check_errors "missingness propagates"
    [
      invalid "a"
        "derived from ct.m, which may be missing, but declared never missing";
    ]
    (errors
       [
         c (id "m"); c ~missing:Never_missing ~derived_from:[ "ct.m" ] (id "a");
       ]);
  check_errors "range"
    [ invalid "a" "empty range [3, 2]" ]
    (errors [ c ~range:(3L, 2L) (id "a") ]);
  let flag =
    Feature.snapshot_id
      (Feature.snapshot ~namespace:ns ~name:"flag" ~ty:Value.Bool
         ~measure:Unitless (fun () -> None))
  in
  check_errors "range on bool"
    [ invalid "flag" "a range needs an integer feature" ]
    (errors [ c ~range:(0L, 1L) flag ]);
  check_errors "consistent registry" []
    (errors
       [
         c ~determinism:(Volatile "clock") (id "clock");
         c ~determinism:(Volatile "derived") ~derived_from:[ "ct.clock" ]
           (id "a");
       ])

let ct2 () =
  let reg =
    registry
      [
        Contract.candidate ~missing:Never_missing score;
        Contract.make ~determinism:(Volatile "reads the wall clock")
          (Feature.snapshot_id now);
      ]
  in
  let p =
    Policy.(
      filter Expr.(gt (field score) (snapshot now))
      >>> rank [ desc (Expr.field opt) ])
  in
  check_errors "uses"
    [
      Error.Volatile_feature
        { feature = "ct.now"; reason = "reads the wall clock" };
      Error.Unregistered_feature { feature = "ct.opt" };
    ]
    (Registry.check_policy reg p);
  let other_unit =
    Feature.candidate ~namespace:ns ~name:"score" ~ty:Value.Int
      ~measure:(Named "v") (fun _ i -> Some i.score)
  in
  check_errors "mismatch"
    [
      Error.Feature_conflict
        { first = Feature.id score; second = Feature.id other_unit };
    ]
    (Registry.check_policy reg Policy.(rank [ desc (Expr.field other_unit) ]));
  (* Library-internal memory and outcome features are never registered. *)
  let r =
    Memory.register ~schema:(Memory.schema "ct") ~name:"x" ~measure:u
      ~get:(fun m -> m)
      ~set:(fun _ v -> v)
  in
  let sp =
    Stateful.make
      ~decide:Policy.(rank [ desc (Expr.field (Env.lift score)) ] >>> take 1)
      ~observe:Outcome.of_selection
      ~transition:
        (Transition.set r
           Expr.(
             add (snapshot (Env.register r)) (snapshot (Env.selected_count ()))))
  in
  check_errors "stateful" [] (Registry.check_stateful reg sp)

let ct3 () =
  let c = Contract.make in
  let reg =
    registry
      [
        c ~source:"db" ~missing:Never_missing (id "raw");
        c ~source:"feed" (id "maybe");
        c ~missing:Never_missing ~derived_from:[ "ct.raw" ] (id "derived");
        c ~derived_from:[ "ct.derived"; "ct.maybe" ] (id "top");
        c ~source:"clock" ~missing:Never_missing ~max_age:10L
          (id ~scope:Snapshot "now");
      ]
  in
  Alcotest.(check (list string))
    "partial"
    [ "ct.maybe"; "ct.unknown" ]
    (Registry.partial reg [ id "derived"; id "maybe"; id "unknown"; id "raw" ]);
  Alcotest.(check (list string))
    "dependencies"
    [ "ct.derived"; "ct.maybe"; "ct.raw"; "ct.top" ]
    (Registry.dependencies reg [ id "top" ]);
  Alcotest.(check (list string))
    "sources" [ "db"; "feed" ]
    (Registry.sources reg [ id "top" ]);
  let now_id = id ~scope:Snapshot "now" in
  let fresh age =
    Registry.check_freshness reg ~age:(fun _ -> age) [ now_id; id "raw" ]
  in
  check_errors "fresh" [] (fresh (Some 10L));
  check_errors "stale"
    [
      Error.Stale_feature { feature = "ct.now"; age = Some 11L; max_age = 10L };
    ]
    (fresh (Some 11L));
  check_errors "unknown age"
    [ Error.Stale_feature { feature = "ct.now"; age = None; max_age = 10L } ]
    (fresh None)

let items =
  [
    { name = "x"; score = 5L; opt = Some 1L };
    { name = "y"; score = 50L; opt = None };
  ]

let set_of l = Result.get_ok (Candidate_set.of_list ~id:(fun i -> i.name) l)

let ct4 () =
  (* x has score 5, exactly the upper bound: in range. *)
  let reg =
    registry
      [
        Contract.candidate ~missing:Never_missing ~range:(0L, 5L) score;
        Contract.candidate ~missing:Never_missing opt;
      ]
  in
  let log = Audit.create () in
  let ticks = ref 0L in
  let impure =
    Feature.candidate ~namespace:ns ~name:"impure" ~ty:Value.Int ~measure:u
      (fun _ i ->
        ticks := Int64.succ !ticks;
        Some (Int64.add i.score !ticks))
  in
  let a k = Audit.candidate log reg ~id:(fun i -> i.name) k in
  let s = { now = 0L } in
  ignore
    (Eval.check_and_run
       Policy.(filter Expr.(ge (field (a score)) (int 0L)))
       s (set_of items));
  ignore
    (Eval.check_and_run
       Policy.(rank [ asc (Expr.field (a impure)) ])
       s (set_of items));
  ignore
    (Eval.check_and_run
       Policy.(rank [ asc (Expr.field (a opt)) ])
       s (set_of items));
  let v feature candidate reason =
    Error.Contract_violation { feature; candidate = Some candidate; reason }
  in
  check_errors "violations"
    [
      v "ct.score" "y" "value 50 outside [0, 5]";
      v "ct.impure" "x" "two reads of the same input differed";
      v "ct.impure" "y" "two reads of the same input differed";
      v "ct.opt" "y" "missing, but declared never missing";
    ]
    (Audit.violations log);
  (* The audited getter answers with the first of its two calls. *)
  let before = !ticks in
  Alcotest.(check (option int64))
    "first answer"
    (Some (Int64.add 5L (Int64.succ before)))
    (Feature.get (a impure) s (List.hd items));
  (* A lawful adapter is clean, and audited results equal unaudited ones. *)
  Audit.clear log;
  let reg =
    registry
      [ Contract.candidate ~missing:Never_missing ~range:(0L, 100L) score ]
  in
  let p k =
    Policy.(
      filter Expr.(ge (field k) (int 6L)) >>> rank [ desc (Expr.field k) ])
  in
  let show r = Result.map Ranked.ids r in
  Alcotest.(check (result (list string) reject))
    "same result"
    (show (Eval.check_and_run (p score) s (set_of items))
    |> Result.map_error ignore)
    (show
       (Eval.check_and_run (p (Audit.candidate log reg score)) s (set_of items))
    |> Result.map_error ignore);
  check_errors "clean" [] (Audit.violations log)

type mem = { a : int64; b : int64; t : (string * int64) list }

let ct5 () =
  let m = { a = 1L; b = 2L; t = [ ("x", 3L) ] } in
  let ra =
    Memory.register ~schema:(Memory.schema "ct") ~name:"a" ~measure:u
      ~get:(fun m -> m.a)
      ~set:(fun m v -> { m with a = v })
  in
  let rb =
    Memory.register ~schema:(Memory.schema "ct") ~name:"b" ~measure:u
      ~get:(fun m -> m.b)
      ~set:(fun m v -> { m with b = v })
  in
  let tt =
    Memory.table ~schema:(Memory.schema "ct") ~name:"t" ~measure:u
      ~find:(fun m k -> List.assoc_opt k m.t)
      ~set:(fun m k v -> { m with t = (k, v) :: List.remove_assoc k m.t })
  in
  check_errors "lawful" []
    (Audit.lenses ~registers:[ ra; rb ] ~tables:[ (tt, [ "x"; "y" ]) ] m 7L 8L);
  (* Writes a, and also clobbers b. *)
  let leaky =
    Memory.register ~schema:(Memory.schema "ct") ~name:"a" ~measure:u
      ~get:(fun m -> m.a)
      ~set:(fun m v -> { m with a = v; b = v })
  in
  check_errors "not independent"
    [
      Error.Contract_violation
        {
          feature = "memory.a";
          candidate = None;
          reason = "writing it changed memory.b";
        };
    ]
    (Audit.lenses ~registers:[ leaky; rb ] ~tables:[] m 7L 8L);
  (* Accumulates instead of overwriting. *)
  let adding =
    Memory.register ~schema:(Memory.schema "ct") ~name:"a" ~measure:u
      ~get:(fun m -> m.a)
      ~set:(fun m v -> { m with a = Int64.add m.a v })
  in
  (match Audit.lenses ~registers:[ adding ] ~tables:[] m 7L 8L with
  | [] -> Alcotest.fail "accumulating setter passed"
  | _ -> ());
  (* Each write alone is fine, but overwriting 7 resets b: the effect depends
     on an earlier write, which only the last-write-wins check sees. *)
  let history =
    Memory.register ~schema:(Memory.schema "ct") ~name:"a" ~measure:u
      ~get:(fun m -> m.a)
      ~set:(fun m v -> { m with a = v; b = (if m.a = 7L then 0L else m.b) })
  in
  check_errors "last write"
    [
      Error.Contract_violation
        {
          feature = "memory.a";
          candidate = None;
          reason = "writing twice differs from writing the last value once";
        };
    ]
    (Audit.lenses ~registers:[ history; rb ] ~tables:[] m 7L 8L)

(* CT6: Missing_feature only for partial features. Random filters and ranks
   over [score] (never missing) and [opt] (may be missing). *)
let ct6 =
  let reg =
    registry
      [
        Contract.candidate ~missing:Never_missing score; Contract.candidate opt;
      ]
  in
  let gen_item i =
    G.(
      map2
        (fun s o ->
          {
            name = "i" ^ string_of_int i;
            score = Int64.of_int s;
            opt = Option.map Int64.of_int o;
          })
        (int_range 0 9)
        (option (int_range 0 9)))
  in
  let gen =
    G.(
      pair (pair bool bool)
        (int_range 0 5 >>= fun n -> flatten_list (List.init n gen_item)))
  in
  QCheck.Test.make ~count:300
    ~name:"CT6 Missing_feature only for partial features" (QCheck.make gen)
    (fun ((use_opt_filter, use_opt_rank), items) ->
      let key b = if b then Expr.field opt else Expr.field score in
      let p =
        Policy.(
          filter Expr.(ge (key use_opt_filter) (int 3L))
          >>> rank [ desc (key use_opt_rank) ])
      in
      let partial = Registry.partial reg (Inspect.feature_uses p) in
      match Eval.check_and_run p { now = 0L } (set_of items) with
      | Error [ Error.Missing_feature { feature; _ } ] ->
          List.mem feature partial
      | Ok _ -> true
      | Error _ -> false)

let ct7 () =
  let reg = IR.registry () in
  List.iter
    (fun (c : _ Acc.case) ->
      check_errors c.name [] (Registry.check_features reg c.features);
      Alcotest.(check (list string))
        (c.name ^ ": total") []
        (Registry.partial reg c.features))
    (Acc.cases IR.features);
  let all =
    List.concat_map (fun (c : _ Acc.case) -> c.features) (Acc.cases IR.features)
  in
  Alcotest.(check (list string))
    "sources"
    [ "estimator"; "node_monitor"; "request_queue" ]
    (Registry.sources reg all)

let unit_tests =
  [
    Alcotest.test_case "CT1 registry consistency" `Quick ct1;
    Alcotest.test_case "CT2 checking uses" `Quick ct2;
    Alcotest.test_case "CT3 analyses and freshness" `Quick ct3;
    Alcotest.test_case "CT4 audit" `Quick ct4;
    Alcotest.test_case "CT5 lens audit" `Quick ct5;
    Alcotest.test_case "CT7 inference registry" `Quick ct7;
  ]

let properties = [ QCheck_alcotest.to_alcotest ct6 ]
