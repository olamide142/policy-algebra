(* Multi-resource packing (ADR 0014, docs/multi-resource.md).

   Laws (properties, over random rankings, 1-3 resources, random budgets):
   - MR1 feasibility: per resource, selected costs sum to [used <= budget];
     [verify] holds;
   - MR2 one resource: [pack [r]] selects exactly what [greedy_pack]
     selects, with the same used and remaining;
   - MR3 resource order does not matter: permuting resources gives the same
     selection;
   - MR4 agreement with an independent reference implementation, including
     each skipped candidate's blocking resources;
   - MR5 online (prefix consistency): packing the first n ranked candidates
     selects the packed selection's members among them;
   - MR6 a slack resource (budget at least the total cost) changes nothing;
   - MR7 aggregates over a packing: [count] is the number selected, [sum] of
     a resource's cost is its [used].

   Counterexamples:
   - C12 adding a constraint can admit a candidate that was skipped before
     (packing is not monotone in the constraint set);
   - C13 greedy is not optimal: a feasible set with more candidates exists;
   - C14 scalarizing (summing resources into one) is not vector packing. *)

open Policy_algebra
module G = QCheck.Gen

type item = { id : string; seq : int64; costs : int64 list }
type snap = { budgets : int64 list }

let names = [ "cpu"; "mem"; "gpu" ]
let measure i = Value.Measure.Named (List.nth names i ^ "_unit")

let cost_feature i =
  Feature.candidate ~namespace:"pack"
    ~name:(List.nth names i ^ "_cost")
    ~ty:Value.Int ~measure:(measure i)
    (fun _ it -> List.nth_opt it.costs i)

let budget_feature i =
  Feature.snapshot ~namespace:"pack"
    ~name:(List.nth names i ^ "_budget")
    ~ty:Value.Int ~measure:(measure i)
    (fun s -> List.nth_opt s.budgets i)

let res i =
  Policy.resource (List.nth names i)
    ~cost:(Expr.field (cost_feature i))
    ~budget:(Expr.ctx_field (budget_feature i))

let seq =
  Feature.candidate ~namespace:"pack" ~name:"seq" ~ty:Value.Int
    ~measure:Unitless (fun _ it -> Some it.seq)

let ranked = Policy.rank [ Policy.asc (Expr.field seq) ]

let set_of items =
  Result.get_ok (Candidate_set.of_list ~id:(fun it -> it.id) items)

let run p s items = Eval.check_and_run p s (set_of items)

let ids_of p s items =
  match run Policy.(ranked >>> p) s items with
  | Ok a -> Packing.ids a
  | Error es -> failwith (String.concat "; " (List.map Error.to_string es))

let packing p s items = Result.get_ok (run Policy.(ranked >>> p) s items)

(* ---------- Generators ---------- *)

let gen_world =
  G.(
    int_range 1 3 >>= fun k ->
    int_range 0 8 >>= fun n ->
    map2
      (fun budgets costs ->
        ( k,
          { budgets = List.map Int64.of_int budgets },
          List.mapi
            (fun i cs ->
              {
                id = Printf.sprintf "j%d" i;
                seq = Int64.of_int i;
                costs = List.map Int64.of_int cs;
              })
            costs ))
      (list_size (return k) (int_range 0 12))
      (list_size (return n) (list_size (return k) (int_range 0 6))))

let show (k, s, items) =
  Printf.sprintf "k=%d budgets=[%s] items=[%s]" k
    (String.concat "," (List.map Int64.to_string s.budgets))
    (String.concat " "
       (List.map
          (fun it ->
            it.id ^ ":" ^ String.concat "/" (List.map Int64.to_string it.costs))
          items))

let arb = QCheck.make ~print:show gen_world
let test = QCheck.Test.make ~count:500
let all_res k = List.init k res

(* ---------- Reference ---------- *)

let reference budgets items =
  let rec go rem acc = function
    | [] -> List.rev acc
    | it :: rest ->
        let blocking =
          List.filter_map
            (fun i ->
              if Int64.compare (List.nth it.costs i) (List.nth rem i) > 0 then
                Some (List.nth names i)
              else None)
            (List.init (List.length rem) Fun.id)
        in
        if blocking = [] then
          go (List.map2 Int64.sub rem it.costs) ((it.id, []) :: acc) rest
        else go rem ((it.id, blocking) :: acc) rest
  in
  go budgets [] items

let laws =
  [
    test ~name:"MR1 feasibility" arb (fun (k, s, items) ->
        let a = packing (Policy.pack (all_res k)) s items in
        let sel = Packing.selected a in
        Packing.verify a
        && List.for_all2
             (fun (r : Packing.resource) i ->
               let total =
                 List.fold_left
                   (fun t (e : _ Candidate_set.entry) ->
                     Int64.add t (List.nth e.value.costs i))
                   0L sel
               in
               total = r.used
               && Int64.compare r.used r.budget <= 0
               && Int64.add r.used r.remaining = r.budget)
             (Packing.resources a) (List.init k Fun.id));
    test ~name:"MR2 one resource is greedy_pack" arb (fun (_, s, items) ->
        let a = packing (Policy.pack [ res 0 ]) s items in
        let g =
          Result.get_ok
            (run
               Policy.(
                 ranked
                 >>> greedy_pack
                       ~cost:(Expr.field (cost_feature 0))
                       ~budget:(Expr.ctx_field (budget_feature 0)))
               s items)
        in
        let r = List.hd (Packing.resources a) in
        Packing.ids a = Allocation.ids g
        && r.used = Allocation.used g
        && r.remaining = Allocation.remaining g);
    test ~name:"MR3 resource order does not matter" arb (fun (k, s, items) ->
        let fwd = ids_of (Policy.pack (all_res k)) s items in
        fwd = ids_of (Policy.pack (List.rev (all_res k))) s items
        && (k < 3 || fwd = ids_of (Policy.pack [ res 1; res 2; res 0 ]) s items));
    test ~name:"MR4 agrees with the reference" arb (fun (k, s, items) ->
        let a = packing (Policy.pack (all_res k)) s items in
        List.map
          (fun (id, d) ->
            ( id,
              match d with
              | Packing.Selected _ -> []
              | Skipped { blocking; _ } -> blocking ))
          (Packing.decisions a)
        = reference s.budgets items);
    test ~name:"MR5 online: prefixes pack consistently" arb
      (fun (k, s, items) ->
        let full = ids_of (Policy.pack (all_res k)) s items in
        List.for_all
          (fun n ->
            let prefix = List.filteri (fun i _ -> i < n) items in
            ids_of (Policy.pack (all_res k)) s prefix
            = List.filter
                (fun id -> List.exists (fun it -> it.id = id) prefix)
                full)
          (List.init (List.length items + 1) Fun.id));
    test ~name:"MR6 a slack resource changes nothing" arb (fun (k, s, items) ->
        let total =
          List.fold_left
            (fun t it -> Int64.add t (List.nth it.costs (k - 1)))
            0L items
        in
        (* A copy of the last resource's cost, with budget = its total. *)
        let slack =
          Policy.resource "slack"
            ~cost:
              (Expr.field
                 (Feature.candidate ~namespace:"pack" ~name:"slack_cost"
                    ~ty:Value.Int ~measure:Unitless (fun _ it ->
                      List.nth_opt it.costs (k - 1))))
            ~budget:(Expr.ctx_int total)
        in
        ids_of (Policy.pack (all_res k)) s items
        = ids_of (Policy.pack (all_res k @ [ slack ])) s items);
    test ~name:"MR7 aggregates over a packing" arb (fun (k, s, items) ->
        let p = Policy.(ranked >>> pack (all_res k)) in
        let a = Result.get_ok (run p s items) in
        let count =
          Result.get_ok (run Policy.(p >>> count Of_packing) s items)
        in
        let sum0 =
          Result.get_ok
            (run
               Policy.(p >>> sum Of_packing (Expr.field (cost_feature 0)))
               s items)
        in
        count = Int64.of_int (List.length (Packing.ids a))
        && sum0 = (List.hd (Packing.resources a)).used);
  ]

(* ---------- Counterexamples and checks ---------- *)

let it id seq costs = { id; seq; costs }

let counterexamples =
  let t name f = Alcotest.test_case name `Quick f in
  let ids = Alcotest.(list string) in
  [
    t "C12 adding a constraint can admit more" (fun () ->
        let items = [ it "a" 0L [ 2L; 1L ]; it "b" 1L [ 2L; 0L ] ] in
        let s = { budgets = [ 2L; 0L ] } in
        Alcotest.check ids "cpu only" [ "a" ]
          (ids_of (Policy.pack [ res 0 ]) s items);
        Alcotest.check ids "cpu and memory" [ "b" ]
          (ids_of (Policy.pack [ res 0; res 1 ]) s items));
    t "C13 greedy is not optimal" (fun () ->
        let items = [ it "a" 0L [ 3L ]; it "b" 1L [ 2L ]; it "c" 2L [ 2L ] ] in
        let s = { budgets = [ 4L ] } in
        Alcotest.check ids "greedy" [ "a" ]
          (ids_of (Policy.pack [ res 0 ]) s items)
        (* {b, c} is feasible (2 + 2 <= 4) and larger. *));
    t "C14 scalarizing is not vector packing" (fun () ->
        let items = [ it "a" 0L [ 3L; 0L ] ] in
        let s = { budgets = [ 2L; 2L ] } in
        Alcotest.check ids "vector" []
          (ids_of (Policy.pack [ res 0; res 1 ]) s items);
        let mem_as_cpu =
          Feature.candidate ~namespace:"pack" ~name:"mem_as_cpu" ~ty:Value.Int
            ~measure:(measure 0) (fun _ it -> List.nth_opt it.costs 1)
        in
        let summed =
          Policy.resource "total"
            ~cost:Expr.(add (field (cost_feature 0)) (field mem_as_cpu))
            ~budget:(Expr.ctx_int 4L)
        in
        Alcotest.check ids "scalar" [ "a" ]
          (ids_of (Policy.pack [ summed ]) s items));
    t "static checks" (fun () ->
        let errs p =
          match Check.policy Policy.(ranked >>> p) with
          | Ok _ -> []
          | Error es -> List.map Error.to_string es
        in
        let contains s sub =
          let n = String.length sub in
          let rec go i =
            i + n <= String.length s && (String.sub s i n = sub || go (i + 1))
          in
          go 0
        in
        let has p needle = List.exists (fun e -> contains e needle) (errs p) in
        Alcotest.(check bool)
          "empty" true
          (has (Policy.pack []) "at least one resource");
        Alcotest.(check bool)
          "duplicate" true
          (has (Policy.pack [ res 0; res 0 ]) "distinct");
        Alcotest.(check bool)
          "negative literal" true
          (has
             (Policy.pack
                [
                  Policy.resource "cpu"
                    ~cost:(Expr.field (cost_feature 0))
                    ~budget:(Expr.ctx_int (-1L));
                ])
             "nonnegative");
        Alcotest.(check bool)
          "unit" true
          (has
             (Policy.pack
                [
                  Policy.resource "cpu"
                    ~cost:(Expr.field (cost_feature 0))
                    ~budget:(Expr.ctx_field (budget_feature 1));
                ])
             "unit"));
    t "run-time errors" (fun () ->
        let p = Policy.(ranked >>> pack [ res 0; res 1 ]) in
        let e = Alcotest.testable Error.pp Error.equal in
        let err s items =
          match run p s items with Error [ x ] -> Some x | _ -> None
        in
        Alcotest.(check (option e))
          "negative budget" (Some (Error.Negative_budget (-1L)))
          (err { budgets = [ 3L; -1L ] } [ it "a" 0L [ 1L; 1L ] ]);
        Alcotest.(check (option e))
          "negative cost"
          (Some (Error.Negative_cost { candidate = "a"; cost = -2L }))
          (err { budgets = [ 3L; 1L ] } [ it "a" 0L [ 1L; -2L ] ]);
        Alcotest.(check (option e))
          "missing cost"
          (Some
             (Error.Missing_feature
                { feature = "pack.mem_cost"; candidate = Some "a" }))
          (err { budgets = [ 3L; 1L ] } [ it "a" 0L [ 1L ] ]));
    t "aggregates visit packed candidates in ranking order" (fun () ->
        (* Both are selected and both lack the summed feature: the error
           names the first in ranking order. *)
        let p =
          Policy.(
            ranked
            >>> pack [ res 0 ]
            >>> sum Of_packing (Expr.field (cost_feature 2)))
        in
        match
          run p { budgets = [ 9L ] } [ it "b" 1L [ 1L ]; it "a" 0L [ 1L ] ]
        with
        | Error [ Error.Missing_feature { candidate = Some "a"; _ } ] -> ()
        | _ -> Alcotest.fail "expected Missing_feature for a");
    t "trace" (fun () ->
        let p =
          Result.get_ok (Check.policy Policy.(ranked >>> pack [ res 0; res 1 ]))
        in
        match
          Eval.run_traced p
            { budgets = [ 3L; 1L ] }
            (set_of [ it "a" 0L [ 2L; 1L ]; it "b" 1L [ 2L; 0L ] ])
        with
        | Ok (_, steps) ->
            Alcotest.(check string)
              "packing step"
              "pack(cpu used 2 of 3; mem used 1 of 1): a selected (cpu 2, mem \
               1); b skipped (cpu 2, mem 0; blocked by cpu)"
              (Eval.step_to_string (List.nth steps 1))
        | Error _ -> Alcotest.fail "trace");
  ]

let unit_tests = counterexamples
let properties = List.map QCheck_alcotest.to_alcotest laws

(* The node admission example: expected admissions, and its contracts. *)
module N = Policy_algebra_examples.Node_admission

let example =
  [
    Alcotest.test_case "node admission example" `Quick (fun () ->
        let a =
          Result.get_ok
            (Eval.check_and_run N.policy N.node
               (Result.get_ok (N.candidates N.jobs)))
        in
        Alcotest.(check (list string))
          "admitted"
          [ "train"; "etl"; "report" ]
          (Packing.ids a);
        let reg = Result.get_ok (Registry.of_list N.contracts) in
        Alcotest.(check int)
          "contracts" 0
          (List.length (Registry.check_policy reg N.policy));
        Alcotest.(check (list string))
          "total" []
          (Registry.partial reg (Inspect.feature_uses N.policy)));
  ]

let unit_tests = unit_tests @ example
