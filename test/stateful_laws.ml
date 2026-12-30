(* Laws of stateful composition (docs/stateful-semantics.md, ADR 0012).

   Random transitions over a small memory (registers a, b, c and a table t)
   and random outcomes. Expressions can fail (the snapshot feature [w] is
   missing when [v < 0]), so laws are checked on errors as well as values.

   Relations: [exact] compares whole results, errors included; [succ]
   (≈s) compares success, and values when both succeed. *)

open Policy_algebra
module G = QCheck.Gen

type snap = { v : int64 }
type cand = { id : string; k : int64 }

type mem = {
  a : int64;
  b : int64;
  c : int64;
  t : (string * int64) list;
  s : (string * int64) list;
}

let u = Value.Measure.Named "u"
let m0 = { a = 1L; b = 2L; c = 3L; t = []; s = [] }
let schema = Memory.schema "stateful_laws"
let reg name get set = Memory.register ~schema ~name ~measure:u ~get ~set
let ra = reg "a" (fun m -> m.a) (fun m v -> { m with a = v })
let rb = reg "b" (fun m -> m.b) (fun m v -> { m with b = v })
let rc = reg "c" (fun m -> m.c) (fun m v -> { m with c = v })

let tt =
  Memory.table ~schema ~name:"t" ~measure:u
    ~find:(fun m k -> List.assoc_opt k m.t)
    ~set:(fun m k v ->
      { m with t = List.sort compare ((k, v) :: List.remove_assoc k m.t) })

(* A second table, so a transition can read [t] without writing it. *)
let ts =
  Memory.table ~schema ~name:"s" ~measure:u
    ~find:(fun m k -> List.assoc_opt k m.s)
    ~set:(fun m k v ->
      { m with s = List.sort compare ((k, v) :: List.remove_assoc k m.s) })

(* ---------- Descriptions, so failures print readably ---------- *)

type cell = A | B | C

type e =
  | Lit of int
  | Read of cell
  | V  (** snapshot v *)
  | W  (** snapshot w: missing when v < 0 *)
  | Add of e * e

type ce = Lift of e | TRead | K | CAdd of ce * ce
type cond = Lt of e * e | Ge of e * e

type tr =
  | Set of cell * e
  | Each of ce  (** t[selected] := ce *)
  | Each_s of ce  (** s[selected] := ce *)
  | When of cond * tr
  | All of tr list
  | Seq of tr * tr

let cell_s = function A -> "a" | B -> "b" | C -> "c"

let rec e_s = function
  | Lit n -> string_of_int n
  | Read x -> cell_s x
  | V -> "v"
  | W -> "w"
  | Add (x, y) -> Printf.sprintf "(%s+%s)" (e_s x) (e_s y)

let rec ce_s = function
  | Lift e -> e_s e
  | TRead -> "t[x]"
  | K -> "k"
  | CAdd (x, y) -> Printf.sprintf "(%s+%s)" (ce_s x) (ce_s y)

let cond_s = function
  | Lt (x, y) -> e_s x ^ "<" ^ e_s y
  | Ge (x, y) -> e_s x ^ ">=" ^ e_s y

let rec tr_s = function
  | Set (x, e) -> cell_s x ^ ":=" ^ e_s e
  | Each ce -> "t[sel]:=" ^ ce_s ce
  | Each_s ce -> "s[sel]:=" ^ ce_s ce
  | When (c, t) -> Printf.sprintf "when %s: %s" (cond_s c) (tr_s t)
  | All ts -> "all[" ^ String.concat "; " (List.map tr_s ts) ^ "]"
  | Seq (x, y) -> "(" ^ tr_s x ^ " then " ^ tr_s y ^ ")"

(* ---------- Generators ---------- *)

let gen_cell = G.oneof_list [ A; B; C ]

let gen_e =
  G.(
    sized_size (int_range 0 2)
    @@ fix (fun self n ->
        if n = 0 then
          oneof_weighted
            [
              (2, map (fun k -> Lit k) (int_range (-3) 3));
              (3, map (fun x -> Read x) gen_cell);
              (1, return V);
              (1, return W);
            ]
        else map2 (fun x y -> Add (x, y)) (self (n - 1)) (self (n - 1))))

let gen_ce =
  G.(
    oneof_weighted
      [
        (2, map (fun e -> Lift e) gen_e);
        (2, return TRead);
        (1, return K);
        ( 1,
          map2
            (fun x y -> CAdd (x, y))
            (oneof_list [ TRead; K ])
            (map (fun e -> Lift e) gen_e) );
      ])

let gen_cond =
  G.(map3 (fun lt x y -> if lt then Lt (x, y) else Ge (x, y)) bool gen_e gen_e)

let gen_tr =
  G.(
    sized_size (int_range 0 3)
    @@ fix (fun self n ->
        let leaf =
          oneof_weighted
            [
              (3, map2 (fun x e -> Set (x, e)) gen_cell gen_e);
              (1, map (fun c -> Each c) gen_ce);
              (1, map (fun c -> Each_s c) gen_ce);
            ]
        in
        if n = 0 then leaf
        else
          oneof_weighted
            [
              (3, leaf);
              (1, map2 (fun c t -> When (c, t)) gen_cond (self (n - 1)));
              ( 1,
                map
                  (fun ts -> All ts)
                  (list_size (int_range 0 3) (self (n - 1))) );
              (1, map2 (fun x y -> Seq (x, y)) (self (n - 1)) (self (n - 1)));
            ]))

let gen_mem =
  G.(
    map3
      (fun (a, b, c) tx ty ->
        {
          a;
          b;
          c;
          t = List.sort compare (List.filter_map Fun.id [ tx; ty ]);
          s = [];
        })
      (triple
         (map Int64.of_int (int_range (-5) 5))
         (map Int64.of_int (int_range (-5) 5))
         (map Int64.of_int (int_range (-5) 5)))
      (option (map (fun v -> ("x", Int64.of_int v)) (int_range (-5) 5)))
      (option (map (fun v -> ("y", Int64.of_int v)) (int_range (-5) 5))))

let gen_world =
  (* snapshot, memory, selected candidates *)
  G.(
    triple
      (map (fun v -> { v = Int64.of_int v }) (int_range (-1) 4))
      gen_mem
      (map
         (fun (x, y, z) ->
           List.filter_map Fun.id
             [
               (if x then Some { id = "x"; k = 1L } else None);
               (if y then Some { id = "y"; k = 2L } else None);
               (if z then Some { id = "z"; k = 3L } else None);
             ])
         (triple bool bool bool)))

let show_world ({ v }, m, sel) =
  Printf.sprintf "v=%Ld a=%Ld b=%Ld c=%Ld t=[%s] selected=[%s]" v m.a m.b m.c
    (String.concat ","
       (List.map (fun (k, v) -> Printf.sprintf "%s:%Ld" k v) m.t))
    (String.concat "," (List.map (fun c -> c.id) sel))

(* ---------- Building real transitions ---------- *)

let register = function A -> ra | B -> rb | C -> rc
let read x = Expr.snapshot (Env.register (register x))

let snap_feature name get =
  Expr.snapshot
    (Env.lift_snapshot
       (Feature.snapshot ~namespace:"law" ~name ~ty:Value.Int ~measure:u get))

let rec build_e = function
  | Lit n -> Expr.int (Int64.of_int n)
  | Read x -> read x
  | V -> snap_feature "v" (fun s -> Some s.v)
  | W ->
      snap_feature "w" (fun s ->
          if s.v < 0L then None else Some (Int64.mul 10L s.v))
  | Add (x, y) -> Expr.add (build_e x) (build_e y)

let t_read = Expr.field (Env.table tt ~id:(fun c -> c.id) ~default:(Some 0L))

let k_feature =
  Expr.field
    (Env.lift
       (Feature.candidate ~namespace:"law" ~name:"k" ~ty:Value.Int ~measure:u
          (fun (_ : snap) c -> Some c.k)))

let rec build_ce = function
  | Lift e -> Expr.ctx (build_e e)
  | TRead -> t_read
  | K -> k_feature
  | CAdd (x, y) -> Expr.add (build_ce x) (build_ce y)

let build_cond = function
  | Lt (x, y) -> Expr.lt (build_e x) (build_e y)
  | Ge (x, y) -> Expr.ge (build_e x) (build_e y)

let rec build = function
  | Set (x, e) -> Transition.set (register x) (build_e e)
  | Each ce -> Transition.set_each tt (build_ce ce)
  | Each_s ce -> Transition.set_each ts (build_ce ce)
  | When (c, t) -> Transition.when_ (build_cond c) (build t)
  | All ts -> Transition.all (List.map build ts)
  | Seq (x, y) -> Transition.seq (build x) (build y)

let set_of sel = Result.get_ok (Candidate_set.of_list ~id:(fun c -> c.id) sel)

(* Transitions are executed only after validation (ADR 0015). *)
let checked t =
  match Transition.check t with
  | Ok c -> c
  | Error es -> failwith (String.concat "; " (List.map Error.to_string es))

let apply (s, m, sel) t =
  Transition.apply
    (Env.after (Env.before s m) (Outcome.of_set (set_of sel)))
    (checked (build t))

let exact x y = x = y

let succ x y =
  match (x, y) with
  | Ok a, Ok b -> a = b
  | Error _, Error _ -> true
  | _ -> false

let disjoint = Cell.disjoint
let ( @ ) = Cell.union
let r t = Transition.reads (build t)
let w t = Cell.within (Transition.writes (build t))
let test = QCheck.Test.make ~count:500

let arb_n n =
  QCheck.make
    ~print:(fun (ts, world) ->
      String.concat " | " (List.map tr_s ts) ^ "\n" ^ show_world world)
    G.(pair (list_size (return n) gen_tr) gen_world)

let arb_c =
  QCheck.make
    ~print:(fun ((c, ts), world) ->
      cond_s c ^ " | "
      ^ String.concat " | " (List.map tr_s ts)
      ^ "\n" ^ show_world world)
    G.(pair (pair gen_cond (list_size (int_range 1 3) gen_tr)) gen_world)

let two f = function [ x; y ] -> f x y | _ -> true
let three f = function [ x; y; z ] -> f x y z | _ -> true

let transition_laws =
  [
    test ~name:"T1 unchanged is a unit of all and seq" (arb_n 1)
      (fun (ts, wd) ->
        match ts with
        | [ t ] ->
            exact (apply wd (All [ t ])) (apply wd t)
            && exact (apply wd (Seq (All [], t))) (apply wd t)
            && exact (apply wd (Seq (t, All []))) (apply wd t)
        | _ -> true);
    test ~name:"T2 seq is associative" (arb_n 3) (fun (ts, wd) ->
        three
          (fun a b c ->
            exact
              (apply wd (Seq (Seq (a, b), c)))
              (apply wd (Seq (a, Seq (b, c)))))
          ts);
    test ~name:"T3 all flattens (≈s; equal when successful)" (arb_n 3)
      (fun (ts, wd) ->
        three
          (fun a b c ->
            let flat = apply wd (All [ a; b; c ]) in
            succ (apply wd (All [ All [ a; b ]; c ])) flat
            && succ (apply wd (All [ a; All [ b; c ] ])) flat)
          ts);
    test ~name:"T4 all commutes (≈s; equal when successful)" (arb_n 2)
      (fun (ts, wd) ->
        two
          (fun a b -> succ (apply wd (All [ a; b ])) (apply wd (All [ b; a ])))
          ts);
    test ~name:"T5 non-interfering seq equals all, errors included" (arb_n 2)
      (fun (ts, wd) ->
        two
          (fun a b ->
            QCheck.assume (disjoint (w a) (r b @ w b));
            exact (apply wd (Seq (a, b))) (apply wd (All [ a; b ])))
          ts);
    test ~name:"T6 independent seq commutes (≈s)" (arb_n 2) (fun (ts, wd) ->
        two
          (fun a b ->
            QCheck.assume (disjoint (w a) (r b @ w b) && disjoint (w b) (r a));
            succ (apply wd (Seq (a, b))) (apply wd (Seq (b, a))))
          ts);
    test ~name:"T7 when distributes over all, errors included" arb_c
      (fun ((c, ts), wd) ->
        exact
          (apply wd (When (c, All ts)))
          (apply wd (All (List.map (fun t -> When (c, t)) ts))));
    test
      ~name:
        "T8 when distributes over seq if the first part writes nothing it reads"
      arb_c (fun ((c, ts), wd) ->
        match ts with
        | a :: b :: _ ->
            QCheck.assume (disjoint (w a) (r (When (c, All []))));
            exact
              (apply wd (When (c, Seq (a, b))))
              (apply wd (Seq (When (c, a), When (c, b))))
        | _ -> true);
  ]

let counterexamples =
  let t name f = Alcotest.test_case name `Quick f in
  let wd = ({ v = 1L }, m0, []) in
  [
    t "C9 seq is not all: a swap" (fun () ->
        let a = Set (A, Read B) and b = Set (B, Read A) in
        Alcotest.(check bool)
          "all swaps" true
          (apply wd (All [ a; b ]) = Ok { m0 with a = 2L; b = 1L });
        Alcotest.(check bool)
          "seq copies" true
          (apply wd (Seq (a, b)) = Ok { m0 with a = 2L; b = 2L }));
    t "C10 seq overrides where all conflicts" (fun () ->
        let a = Set (A, Lit 1) and b = Set (A, Lit 2) in
        Alcotest.(check bool)
          "seq" true
          (apply wd (Seq (a, b)) = Ok { m0 with a = 2L });
        Alcotest.(check bool)
          "all" true
          (apply wd (All [ a; b ])
          = Error (Error.Conflicting_write { cell = Memory.register_cell ra })));
    t "C11 when does not distribute over seq when the guard reads a write"
      (fun () ->
        (* when a < 2: (a := 5 then b := 9): a = 1 < 2 holds once. *)
        let c = Lt (Read A, Lit 2)
        and x = Set (A, Lit 5)
        and y = Set (B, Lit 9) in
        Alcotest.(check bool)
          "differ" true
          (apply wd (When (c, Seq (x, y)))
          <> apply wd (Seq (When (c, x), When (c, y)))));
  ]

(* ---------- Whole policies ---------- *)

(* An atom: decide a number from memory and snapshot, then transition. *)
let atom ?(stream = None) (d, t) =
  let decide =
    match stream with
    | None -> Policy.compute (build_e d)
    | Some s ->
        Policy.compute
          (Expr.add (build_e d)
             (Expr.uniform ~seed:(Expr.int 7L) ~stream:s (Expr.int 5L)))
  in
  match
    Stateful.check
      (Stateful.make ~decide ~observe:Outcome.of_number ~transition:(build t))
  with
  | Ok c -> Compose.atom c
  | Error es -> failwith (String.concat "; " (List.map Error.to_string es))

(* Compositions are executed only after validation (ADR 0015). *)
let checked_c c =
  match Compose.check c with
  | Ok c -> c
  | Error es -> failwith (String.concat "; " (List.map Error.to_string es))

let run_c c (s, m, sel) = Compose.step (checked_c c) ~memory:m s (set_of sel)

let arb_atoms n =
  QCheck.make
    ~print:(fun (ps, world) ->
      String.concat " | "
        (List.map (fun (d, t) -> "decide " ^ e_s d ^ "; " ^ tr_s t) ps)
      ^ "\n" ^ show_world world)
    G.(pair (list_size (return n) (pair gen_e gen_tr)) gen_world)

let swap = function Ok ((x, y), m) -> Ok ((y, x), m) | Error e -> Error e

let reassoc = function
  | Ok (((x, y), z), m) -> Ok ((x, (y, z)), m)
  | Error e -> Error e

(* How often P7 actually rewrites [seq a b] (printed by the coverage
   check in docs; the law must not hold vacuously). *)
let rewritten = ref 0

let policy_laws =
  [
    test ~name:"P7 seq_to_par preserves exact results" (arb_atoms 3)
      (fun (ps, wd) ->
        three
          (fun a b c ->
            let a = atom a and b = atom b and c = atom c in
            let same x = exact (run_c (Compose.seq_to_par x) wd) (run_c x wd) in
            (match Compose.seq_to_par Compose.(seq a b) with
            | Compose.Par _ -> incr rewritten
            | _ -> ());
            same Compose.(seq a b)
            && same Compose.(seq (seq a b) c)
            && same Compose.(seq a (par b c)))
          ps);
    test ~name:"P1 par commutes up to swapping outputs (≈s)" (arb_atoms 2)
      (fun (ps, wd) ->
        two
          (fun a b ->
            succ
              (swap (run_c (Compose.par (atom a) (atom b)) wd))
              (run_c (Compose.par (atom b) (atom a)) wd))
          ps);
    test ~name:"P2 seq is associative, errors included; par up to ≈s"
      (arb_atoms 3) (fun (ps, wd) ->
        three
          (fun a b c ->
            let a = atom a and b = atom b and c = atom c in
            exact
              (reassoc (run_c Compose.(seq (seq a b) c) wd))
              (run_c Compose.(seq a (seq b c)) wd)
            && succ
                 (reassoc (run_c Compose.(par (par a b) c) wd))
                 (run_c Compose.(par a (par b c)) wd))
          ps);
    test ~name:"P3 non-interfering seq equals par, errors included"
      (arb_atoms 2) (fun (ps, wd) ->
        two
          (fun a b ->
            let a = atom a and b = atom b in
            QCheck.assume (Compose.non_interfering a b);
            exact (run_c (Compose.seq a b) wd) (run_c (Compose.par a b) wd))
          ps);
    test ~name:"P4 a pure policy composes without touching memory" (arb_atoms 1)
      (fun (ps, wd) ->
        match ps with
        | [ q ] -> (
            let s, m, sel = wd in
            (* A pure policy over the plain snapshot, embedded with of_pure. *)
            let pure_p =
              Policy.compute
                (Expr.add
                   (Expr.snapshot
                      (Feature.snapshot ~namespace:"law" ~name:"v" ~ty:Value.Int
                         ~measure:u (fun s -> Some s.v)))
                   (Expr.int 1L))
            in
            let p =
              Compose.atom
                (Result.get_ok
                   (Stateful.check
                      (Stateful.of_pure ~observe:Outcome.of_number pure_p)))
            in
            let q = atom q in
            let pure_v = Result.get_ok (Check.policy pure_p) in
            Compose.non_interfering p q
            && Compose.non_interfering q p
            &&
            match
              ( run_c (Compose.par p q) wd,
                Compose.step (checked_c q) ~memory:m s (set_of sel) )
            with
            | Ok ((x, y), m1), Ok (y', m2) ->
                Eval.run pure_v s (set_of []) = Ok x && y = y' && m1 = m2
            | Error e1, Error e2 -> e1 = e2
            | _ -> false)
        | _ -> true);
  ]

(* P5: rejection. A transition guarded by [accepted] proposes no change when
   the decision rejects. *)
let p5 =
  test
    ~name:
      "P5 a rejected decision with an accepted-guarded transition changes \
       nothing"
    (QCheck.make G.(pair (pair gen_cond gen_tr) gen_world))
    (fun ((c, t), (s, m, sel)) ->
      let decide =
        Policy.(rank [] >>> first >>> if_ (build_cond c) accept (reject "no"))
      in
      let p =
        Stateful.make ~decide ~observe:Outcome.of_verdict
          ~transition:
            (Transition.when_ (Expr.snapshot (Env.accepted ())) (build t))
      in
      match
        Stateful.step
          (Result.get_ok (Stateful.check p))
          ~memory:m s (set_of sel)
      with
      | Ok (Verdict.Rejected _, m') -> m' = m
      | Ok (Verdict.Accepted _, _) | Error _ -> true)

(* P6: a decision step and an event commute when neither reads or writes
   what the other writes. *)
let p6 =
  test ~name:"P6 non-interfering decision and event commute"
    (QCheck.make G.(pair (triple gen_e gen_tr gen_tr) gen_world))
    (fun ((d, t, ev), (s, m, sel)) ->
      let p =
        Stateful.make
          ~decide:(Policy.compute (build_e d))
          ~observe:Outcome.of_number ~transition:(build t)
        |> Stateful.on_event (build ev)
      in
      let rd = Env.footprint (Expr.dependencies (build_e d)) in
      QCheck.assume (disjoint (w ev) (rd @ r t @ w t) && disjoint (w t) (r ev));
      let c = Result.get_ok (Stateful.check p) and set = set_of sel in
      let first =
        Result.bind (Stateful.step c ~memory:m s set) (fun (y, m) ->
            Result.map (fun m -> (y, m)) (Stateful.react c ~memory:m s set))
      and second =
        Result.bind (Stateful.react c ~memory:m s set) (fun m ->
            Stateful.step c ~memory:m s set)
      in
      succ first second)

let randomness =
  let t name f = Alcotest.test_case name `Quick f in
  [
    t "R1 composed components may not share a stream" (fun () ->
        let p = atom ~stream:(Some "s") (Lit 0, All [])
        and q = atom ~stream:(Some "s") (Lit 0, All []) in
        (match Compose.check (Compose.par p q) with
        | Error [ Error.Shared_stream { stream = "s" } ] -> ()
        | _ -> Alcotest.fail "expected Shared_stream");
        let q' = atom ~stream:(Some "s2") (Lit 0, All []) in
        Alcotest.(check bool)
          "renamed is fine" true
          (Result.is_ok (Compose.check (Compose.par p q'))));
    t "R2 equal in distribution is not equivalent" (fun () ->
        (* uniform[s1](6) and uniform[s2](6) have the same distribution over
           seeds but are not ≡: some seed tells them apart. *)
        let draw s seed =
          Option.get (Value.uniform ~seed ~stream:s ~candidate:None ~bound:6L)
        in
        let seeds = List.init 6000 Int64.of_int in
        Alcotest.(check bool)
          "not equivalent" true
          (List.exists (fun seed -> draw "s1" seed <> draw "s2" seed) seeds);
        let freq s =
          let a = Array.make 6 0 in
          List.iter
            (fun seed ->
              let x = Int64.to_int (draw s seed) in
              a.(x) <- a.(x) + 1)
            seeds;
          a
        in
        Array.iteri
          (fun i n ->
            if abs (n - (freq "s2").(i)) > 150 then
              Alcotest.failf "frequency %d differs" i)
          (freq "s1"));
  ]

let unit_tests = List.append counterexamples randomness

let properties =
  List.map QCheck_alcotest.to_alcotest
    (List.concat [ transition_laws; policy_laws; [ p5; p6 ] ])
