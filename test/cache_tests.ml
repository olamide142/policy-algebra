(* Event-driven transitions (ADR 0008), via the LRU and LFU caches of
   examples/cache.ml, against direct reference caches.
   - CA1: LRU evicts exactly what a recency-ordered list evicts;
   - CA2: LFU (ties by least recent access) evicts exactly what a
     count-and-recency table evicts, with counts reset on eviction;
   - plus unit tests of [react]. *)

open Policy_algebra
module Cache = Policy_algebra_examples.Cache
module G = QCheck.Gen

let test = QCheck.Test.make ~count:300

let ref_lru ~capacity accesses =
  (* [order]: least recently used first. *)
  let _, out =
    List.fold_left
      (fun (order, acc) k ->
        if List.mem k order then
          (List.filter (( <> ) k) order @ [ k ], None :: acc)
        else if List.length order < capacity then (order @ [ k ], None :: acc)
        else
          match order with
          | victim :: rest -> (rest @ [ k ], Some victim :: acc)
          | [] -> ([ k ], None :: acc))
      ([], []) accesses
  in
  List.rev out

let ref_lfu ~capacity accesses =
  (* [cached]: key -> (count, last access tick). *)
  let _, out, _ =
    List.fold_left
      (fun (cached, acc, t) k ->
        let touch cached =
          let c =
            match List.assoc_opt k cached with Some (c, _) -> c | None -> 0
          in
          (k, (c + 1, t)) :: List.remove_assoc k cached
        in
        if List.mem_assoc k cached then (touch cached, None :: acc, t + 1)
        else if List.length cached < capacity then
          (touch cached, None :: acc, t + 1)
        else
          let victim, _ =
            List.fold_left
              (fun (bk, bv) (k', v) ->
                if compare v bv < 0 then (k', v) else (bk, bv))
              (List.hd cached |> fun (k', v) -> (k', v))
              cached
          in
          (touch (List.remove_assoc victim cached), Some victim :: acc, t + 1))
      ([], [], 0) accesses
  in
  List.rev out

let arb =
  QCheck.make
    ~print:(fun (cap, xs) ->
      Printf.sprintf "capacity %d: %s" cap (String.concat " " xs))
    G.(
      pair (int_range 1 4)
        (list_size (int_range 0 40)
           (oneof_list [ "a"; "b"; "c"; "d"; "e"; "f" ])))

let laws =
  [
    test ~name:"CA1 LRU matches a recency list" arb (fun (capacity, xs) ->
        Cache.run Cache.lru ~capacity xs = Ok (ref_lru ~capacity xs));
    test ~name:"CA2 LFU matches a count-and-recency table" arb
      (fun (capacity, xs) ->
        Cache.run Cache.lfu ~capacity xs = Ok (ref_lfu ~capacity xs));
  ]

let checked p =
  match Stateful.check p with
  | Ok c -> c
  | Error es -> Alcotest.fail (String.concat "; " (List.map Error.to_string es))

let unit_tests =
  let t name f = Alcotest.test_case name `Quick f in
  [
    t "react writes only the event's candidates" (fun () ->
        match
          Stateful.react (checked Cache.lfu) ~memory:Cache.empty
            { Cache.now = 7L }
            (Cache.set_of [ "x"; "y" ])
        with
        | Ok m ->
            Alcotest.(check (list (pair string int64)))
              "counts"
              [ ("x", 1L); ("y", 1L) ]
              (List.sort compare m.count);
            Alcotest.(check (list (pair string int64)))
              "last access"
              [ ("x", 7L); ("y", 7L) ]
              (List.sort compare m.last_access)
        | Error e -> Alcotest.fail (Error.to_string e));
    t "react with no event transition changes nothing" (fun () ->
        let p =
          Stateful.make ~decide:Policy.id ~observe:Outcome.of_set
            ~transition:Transition.unchanged
        in
        Alcotest.(check bool)
          "unchanged" true
          (Stateful.react (checked p) ~memory:Cache.empty { Cache.now = 0L }
             (Cache.set_of [ "x" ])
          = Ok Cache.empty));
    t "event transitions are checked" (fun () ->
        let p =
          Stateful.make ~decide:Policy.id ~observe:Outcome.of_set
            ~transition:Transition.unchanged
          |> Stateful.on_event
               (Transition.set_each Cache.count_t (Cache.now ()))
        in
        match Stateful.check p with
        | Error [ Error.Unit_mismatch _ ] -> ()
        | Error es ->
            Alcotest.fail (String.concat "; " (List.map Error.to_string es))
        | Ok _ ->
            Alcotest.fail "expected Unit_mismatch (tick into an access count)");
  ]

let properties = List.map QCheck_alcotest.to_alcotest laws
