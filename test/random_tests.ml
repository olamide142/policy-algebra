(* Explicit randomness (ADR 0011).

   The draws are deterministic, so the statistical checks below use fixed
   seeds and are reproducible regression tests, not flaky ones.
   - known answers: SplitMix64 and FNV-1a against published vectors;
   - RNG1: draws lie in [0, bound) and are deterministic;
   - RNG2: no modulo bias: with bound 3 * 2^61, a plain [x mod bound]
     puts 3/4 of draws below 2^62; the specified rejection gives 2/3;
   - RNG3: a small bound is close to uniform (chi-square);
   - RNG4: different streams and different candidates give different draws;
   - EG1-EG3: the epsilon-greedy bandit; replay determinism. *)

open Policy_algebra
module Bandit = Policy_algebra_examples.Bandit
module G = QCheck.Gen

let draw ?candidate ?(stream = "s") seed bound =
  Value.uniform ~seed ~stream ~candidate ~bound

let unit_tests =
  let t name f = Alcotest.test_case name `Quick f in
  [
    t "SplitMix64 and FNV-1a known answers" (fun () ->
        let golden = 0x9E3779B97F4A7C15L in
        Alcotest.(check (list int64))
          "splitmix64 from state 0"
          [ 0xe220a8397b1dcdafL; 0x6e789e6aa1b965f4L; 0x06c45d188009454fL ]
          [
            Value.splitmix64 0L;
            Value.splitmix64 golden;
            Value.splitmix64 (Int64.mul 2L golden);
          ];
        Alcotest.(check (list int64))
          "fnv1a"
          [ 0xcbf29ce484222325L; 0xaf63dc4c8601ec8cL; 0x85944171f73967e8L ]
          [ Value.fnv1a ""; Value.fnv1a "a"; Value.fnv1a "foobar" ]);
    t "RNG2 no modulo bias" (fun () ->
        let b = 0x6000000000000000L (* 3 * 2^61 *) in
        let n = 6000 in
        let low = ref 0 in
        for s = 0 to n - 1 do
          match draw (Int64.of_int s) b with
          | Some x -> if Int64.compare x 0x4000000000000000L < 0 then incr low
          | None -> ()
        done;
        let f = float_of_int !low /. float_of_int n in
        if f < 0.63 || f > 0.70 then
          Alcotest.failf
            "fraction below 2^62 is %.3f; unbiased is 0.667, biased 0.75" f);
    t "RNG3 small bound is near uniform" (fun () ->
        let counts = Array.make 6 0 and n = 6000 in
        for s = 0 to n - 1 do
          match draw (Int64.of_int s) 6L with
          | Some x -> counts.(Int64.to_int x) <- counts.(Int64.to_int x) + 1
          | None -> ()
        done;
        let e = float_of_int n /. 6. in
        let chi2 =
          Array.fold_left
            (fun acc c -> acc +. (((float_of_int c -. e) ** 2.) /. e))
            0. counts
        in
        (* 20.5 is the 0.1% critical value for 5 degrees of freedom. *)
        if chi2 > 20.5 then Alcotest.failf "chi-square %.1f" chi2);
    t "RNG4 streams and candidates give different draws" (fun () ->
        let differ f =
          List.length (List.filter f (List.init 1000 Int64.of_int))
        in
        let big = 0x4000000000000000L in
        Alcotest.(check bool)
          "streams" true
          (differ (fun s -> draw ~stream:"x" s big <> draw ~stream:"y" s big)
          >= 999);
        Alcotest.(check bool)
          "candidates" true
          (differ (fun s ->
               draw ~candidate:"p" s big <> draw ~candidate:"q" s big)
          >= 999);
        Alcotest.(check bool)
          "context vs candidate" true
          (differ (fun s -> draw s big <> draw ~candidate:"" s big) >= 999));
    t "invalid bound is a typed error" (fun () ->
        let e = Expr.uniform ~seed:(Expr.int 1L) ~stream:"s" (Expr.int 0L) in
        match Expr.eval_ctx () e with
        | Error (Error.Invalid_bound { bound = 0L; _ }) -> ()
        | _ -> Alcotest.fail "expected Invalid_bound");
    t "EG2 epsilon = 1 explores uniformly; EG3 epsilon = 0.1 explores 10%"
      (fun () ->
        let n = 3000 in
        let explore eps s =
          Option.get (draw ~stream:"explore" (Int64.of_int s) 1000L) < eps
        in
        let explored =
          List.length (List.filter (explore 100L) (List.init n Fun.id))
        in
        let f = float_of_int explored /. float_of_int n in
        if f < 0.085 || f > 0.115 then Alcotest.failf "exploration rate %.3f" f;
        match
          Bandit.play
            (Bandit.policy ~epsilon_milli:1000L)
            ~base:7L ~rounds:n
            [ ("a", 0L); ("b", 0L); ("c", 1000L) ]
        with
        | Error e -> Alcotest.fail e
        | Ok pulls ->
            List.iter
              (fun (a, k) ->
                if k < 900L || k > 1100L then
                  Alcotest.failf "arm %s pulled %Ld times" a k)
              pulls);
    t "EG4 the bandit learns the better arm" (fun () ->
        (* With epsilon 0.1, the arm paying 90% must dominate one paying 10%:
           this fails if rewards are not recorded or estimates not used. *)
        match
          Bandit.play
            (Bandit.policy ~epsilon_milli:100L)
            ~base:11L ~rounds:1000
            [ ("a", 100L); ("b", 900L) ]
        with
        | Ok [ (_, a); (_, b) ] ->
            if b < 800L then
              Alcotest.failf "better arm pulled %Ld times (other %Ld)" b a
        | Ok _ -> Alcotest.fail "unexpected arms"
        | Error e -> Alcotest.fail e);
    t "bandit replay is deterministic" (fun () ->
        let run () =
          Bandit.play
            (Bandit.policy ~epsilon_milli:100L)
            ~base:3L ~rounds:500
            [ ("a", 200L); ("b", 800L) ]
        in
        Alcotest.(check bool) "same pulls" true (run () = run ()));
  ]

let test = QCheck.Test.make ~count:500

let edge_bound =
  G.oneof_weighted
    [
      (3, G.map Int64.of_int (G.int_range 1 100));
      ( 1,
        G.oneof_list
          [
            1L; 2L; 3L; Int64.max_int; 0x4000000000000001L; 0x6000000000000000L;
          ] );
      (1, G.map (fun x -> Int64.add 1L (Int64.abs (Int64.of_int x))) G.int);
    ]

let rng1 =
  test ~name:"RNG1 draws are in range and deterministic"
    (QCheck.make
       G.(
         quad (map Int64.of_int int)
           (oneof_list [ "a"; "b"; "" ])
           (option (oneof_list [ "x"; "y" ]))
           edge_bound))
    (fun (seed, stream, candidate, bound) ->
      match Value.uniform ~seed ~stream ~candidate ~bound with
      | Some x ->
          Int64.compare x 0L >= 0
          && Int64.compare x bound < 0
          && Value.uniform ~seed ~stream ~candidate ~bound = Some x
      | None -> false)

(* EG1: with epsilon 0 the bandit is the greedy policy, for any memory. *)
let eg1 =
  test ~name:"EG1 epsilon 0 is greedy"
    (QCheck.make
       G.(
         pair (map Int64.of_int int)
           (list_size (return 3) (pair (int_range 0 20) (int_range 0 20)))))
    (fun (seed, stats) ->
      let names = [ "a"; "b"; "c" ] in
      let memory =
        {
          Bandit.pulls =
            List.map2 (fun n (p, _) -> (n, Int64.of_int p)) names stats;
          total =
            List.map2 (fun n (p, t) -> (n, Int64.of_int (min p t))) names stats;
        }
      in
      let c =
        Result.get_ok (Stateful.check (Bandit.policy ~epsilon_milli:0L))
      in
      let set = Bandit.arms names in
      match Stateful.step c ~memory { Bandit.seed; reward = 0L } set with
      | Error _ -> false
      | Ok (sel, _) ->
          let est (p, t) =
            Int64.div
              (Int64.mul (Int64.of_int (min p t)) 1000L)
              (Int64.of_int (max p 1))
          in
          let best =
            List.fold_left
              (fun (bn, be) (n, s) ->
                if est s > be then (n, est s) else (bn, be))
              ("a", est (List.hd stats))
              (List.combine names stats)
          in
          Selection.ids sel = [ fst best ])

let properties = List.map QCheck_alcotest.to_alcotest [ rng1; eg1 ]
