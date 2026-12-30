(* Semantic hardening (ADR 0015-0019): adversarial counterexamples and
   properties.

   Identity (ADR 0016):
   - H1 a register named "t[x]" and entry x of table t print alike but are
     distinct cells; writing both in one simultaneous step is not a conflict;
   - H2 registers with one name in two schemas are distinct; two distinct
     schemas with one name are rejected in one policy;
   - H3 a schema refuses a second declaration of a name, of either kind, and
     schema names may not contain '.';
   - H4 property: cell identity is structural (equal iff schema, kind, name
     and key are equal), and compare is a total order consistent with it.

   Dependencies and effects (ADR 0017):
   - H5 an unclassified getter that reads memory makes the read footprint
     unbounded, so seq -> par is blocked; seq and par really differ there;
   - H6 a classified read of a location the other part does not write lets
     seq -> par apply, with equal results;
   - C15 an effectful getter observes filter fusion; fusion is blocked unless
     every fused feature is declared pure;
   - H7 a feature in a reserved namespace not built by Env is rejected;
   - H8 classification: contramap is conservative, Env.lift keeps purity and
     reads only the domain, Stateful.of_pure reads and writes nothing;
   - H9 property: every rewrite applied to features of unknown effects
     preserves the exact sequence of feature reads.

   Randomness (ADR 0019):
   - R3 exact replay: a draw is a function of (seed, stream, candidate,
     bound), checked against an independent implementation of the spec;
   - R4 adversarial aliasing: (seed xor fnv(s1) xor fnv(s2), s2) draws
     exactly what (seed, s1) draws, so distinct stream names do not make
     draws independent across different seeds, and Compose.check cannot
     see it;
   - R5 one stream drawn twice in one component is perfectly correlated. *)

open Policy_algebra
module G = QCheck.Gen

type cand = { id : string }
type mem = { r : int64; t : (string * int64) list; a1 : int64; a2 : int64 }

let u = Value.Measure.Named "u"
let m0 = { r = 0L; t = []; a1 = 0L; a2 = 0L }

let cands ids =
  Result.get_ok
    (Candidate_set.of_list
       ~id:(fun c -> c.id)
       (List.map (fun id -> { id }) ids))

let ok_or_fail = function
  | Ok x -> x
  | Error es -> Alcotest.fail (String.concat "; " (List.map Error.to_string es))

let tcheck t = ok_or_fail (Transition.check t)
let scheck p = ok_or_fail (Stateful.check p)
let ccheck c = ok_or_fail (Compose.check c)
let t name f = Alcotest.test_case name `Quick f

(* ---------- Identity ---------- *)

let s1 = Memory.schema "s"

let reg_tx =
  Memory.register ~schema:s1 ~name:"t[x]" ~measure:u
    ~get:(fun m -> m.r)
    ~set:(fun m v -> { m with r = v })

let tbl_t =
  Memory.table ~schema:s1 ~name:"t" ~measure:u
    ~find:(fun m k -> List.assoc_opt k m.t)
    ~set:(fun m k v -> { m with t = (k, v) :: List.remove_assoc k m.t })

let after_selecting ids =
  Env.after (Env.before () m0) (Outcome.of_set (cands ids))

let h1 () =
  let rc = Memory.register_cell reg_tx and ec = Memory.entry_cell tbl_t "x" in
  Alcotest.(check string) "same text" (Cell.to_string rc) (Cell.to_string ec);
  Alcotest.(check bool) "different cells" false (Cell.equal rc ec);
  let both =
    Transition.all
      [
        Transition.set reg_tx (Expr.ctx_int 1L);
        Transition.set_each tbl_t (Expr.int 2L);
      ]
  in
  match Transition.apply (after_selecting [ "x" ]) (tcheck both) with
  | Ok m ->
      Alcotest.(check bool) "both written" true (m.r = 1L && m.t = [ ("x", 2L) ])
  | Error e -> Alcotest.fail (Error.to_string e)

let h2 () =
  let reg schema get set =
    Memory.register ~schema ~name:"a" ~measure:u ~get ~set
  in
  let a1 sch = reg sch (fun m -> m.a1) (fun m v -> { m with a1 = v }) in
  let a2 sch = reg sch (fun m -> m.a2) (fun m v -> { m with a2 = v }) in
  let x = a1 (Memory.schema "left") and y = a2 (Memory.schema "right") in
  let both =
    Transition.all
      [ Transition.set x (Expr.ctx_int 1L); Transition.set y (Expr.ctx_int 2L) ]
  in
  (match Transition.apply (after_selecting []) (tcheck both) with
  | Ok m ->
      Alcotest.(check bool) "distinct registers" true (m.a1 = 1L && m.a2 = 2L)
  | Error e -> Alcotest.fail (Error.to_string e));
  (* Two distinct schemas, both named "dup": printed identities would be
     ambiguous, so the policy is rejected. *)
  let x = a1 (Memory.schema "dup") and y = a2 (Memory.schema "dup") in
  let p =
    Stateful.make
      ~decide:(Policy.compute (Expr.ctx_int 0L))
      ~observe:Outcome.of_number
      ~transition:
        (Transition.all
           [
             Transition.set x (Expr.ctx_int 1L);
             Transition.set y (Expr.ctx_int 2L);
           ])
  in
  match Stateful.check p with
  | Error es ->
      Alcotest.(check bool)
        "schema conflict" true
        (List.mem (Error.Schema_conflict { schema = "dup" }) es)
  | Ok _ -> Alcotest.fail "accepted"

let h3 () =
  let raises f =
    match f () with _ -> false | exception Invalid_argument _ -> true
  in
  Alcotest.(check bool)
    "register after table" true
    (raises (fun () ->
         Memory.register ~schema:s1 ~name:"t" ~measure:u
           ~get:(fun m -> m.r)
           ~set:(fun m _ -> m)));
  Alcotest.(check bool)
    "register twice" true
    (raises (fun () ->
         Memory.register ~schema:s1 ~name:"t[x]" ~measure:u
           ~get:(fun m -> m.r)
           ~set:(fun m _ -> m)));
  Alcotest.(check bool)
    "dot in schema name" true
    (raises (fun () -> Memory.schema "a.b"))

let h4 =
  let name =
    G.(
      string_size
        ~gen:(oneof_list [ 'a'; 't'; '['; ']'; 'x'; '.' ])
        (int_range 1 3))
  in
  let schemas =
    [| Cell.fresh_schema "p"; Cell.fresh_schema "p"; Cell.fresh_schema "q" |]
  in
  let gen_cell =
    G.(
      map3
        (fun (si, kind) n key ->
          let l =
            Cell.location schemas.(si)
              (if kind then Cell.Register else Cell.Table)
              n
          in
          match (kind, key) with
          | true, _ -> Cell.register l
          | false, k -> Cell.entry l k)
        (pair (int_range 0 2) bool)
        name name)
  in
  let structural a b =
    let la = Cell.location_of a and lb = Cell.location_of b in
    la.schema.uid = lb.schema.uid
    && la.kind = lb.kind && la.name = lb.name
    &&
    match (a, b) with
    | Register_cell _, Register_cell _ -> true
    | Entry (_, k), Entry (_, k') -> k = k'
    | _ -> false
  in
  QCheck.Test.make ~count:1000 ~name:"H4 cell identity is structural"
    (QCheck.make
       ~print:(fun (a, b, c) ->
         String.concat " | " (List.map Cell.to_string [ a; b; c ]))
       G.(triple gen_cell gen_cell gen_cell))
    (fun (a, b, c) ->
      Cell.equal a b = structural a b
      && Cell.compare a b = -Cell.compare b a
      && (Cell.compare a b <> 0 || Cell.equal a b)
      && ((not (Cell.compare a b <= 0 && Cell.compare b c <= 0))
         || Cell.compare a c <= 0))

(* ---------- Dependencies and effects ---------- *)

let sd = Memory.schema "dep"

let ra =
  Memory.register ~schema:sd ~name:"a" ~measure:u
    ~get:(fun m -> m.a1)
    ~set:(fun m v -> { m with a1 = v })

let rb =
  Memory.register ~schema:sd ~name:"b" ~measure:u
    ~get:(fun m -> m.a2)
    ~set:(fun m v -> { m with a2 = v })

(* A writes a := 1 and outputs 0. *)
let writer () =
  scheck
    (Stateful.make
       ~decide:(Policy.compute (Expr.ctx_int 0L))
       ~observe:Outcome.of_number
       ~transition:(Transition.set ra (Expr.ctx_int 1L)))

(* B outputs a value read from memory, by [read]; writes nothing. *)
let reader read =
  scheck
    (Stateful.make ~decide:(Policy.compute read) ~observe:Outcome.of_number
       ~transition:Transition.unchanged)

let run c = Compose.step (ccheck c) ~memory:m0 () (cands [])

let h5 () =
  (* An adapter getter over the environment that reads memory directly. *)
  let peek =
    Expr.snapshot
      (Feature.snapshot ~namespace:"user" ~name:"peek" ~ty:Value.Int ~measure:u
         (fun (env : (unit, mem, cand) Env.t) -> Some env.memory.a1))
  in
  let a = Compose.atom (writer ()) and b = Compose.atom (reader peek) in
  Alcotest.(check string)
    "unbounded" "unbounded"
    (Cell.footprint_to_string
       (Stateful.reads (Stateful.policy_of (reader peek))));
  Alcotest.(check bool) "interfering" false (Compose.non_interfering a b);
  (match Compose.seq_to_par (Compose.seq a b) with
  | Compose.Seq _ -> ()
  | _ -> Alcotest.fail "rewrite applied despite unknown dependencies");
  (* And it would have been wrong: B sees a's write only under seq. *)
  let out c = Result.map fst (run c) in
  Alcotest.(check bool)
    "seq and par differ" true
    (out (Compose.seq a b) = Ok (0L, 1L) && out (Compose.par a b) = Ok (0L, 0L))

let h6 () =
  let a = Compose.atom (writer ())
  and b = Compose.atom (reader (Expr.snapshot (Env.register rb))) in
  Alcotest.(check bool) "non-interfering" true (Compose.non_interfering a b);
  (match Compose.seq_to_par (Compose.seq a b) with
  | Compose.Par _ -> ()
  | _ -> Alcotest.fail "expected par");
  Alcotest.(check bool)
    "same result" true
    (run (Compose.seq a b) = run (Compose.seq_to_par (Compose.seq a b)));
  (* Reading what the other writes still blocks it. *)
  let b' = Compose.atom (reader (Expr.snapshot (Env.register ra))) in
  Alcotest.(check bool) "interfering" false (Compose.non_interfering a b')

let c15 () =
  let n = ref 0L in
  let counter purity =
    Expr.field
      (Feature.candidate ?purity ~namespace:"c15" ~name:"tick" ~ty:Value.Int
         ~measure:Unitless (fun () (_ : cand) ->
           n := Int64.succ !n;
           Some !n))
  in
  (* Each predicate reads the counter once. *)
  let p c = Expr.(not_ (eq c (int 2L))) and q c = Expr.(ge c (int 0L)) in
  let ids p =
    n := 0L;
    Result.map Candidate_set.ids
      (Eval.check_and_run p () (cands [ "x1"; "x2" ]))
  in
  let c = counter None in
  let unfused = Policy.(filter (p c) >>> filter (q c)) in
  let fused = Policy.filter (Expr.and_ (p c) (q c)) in
  (* Unfused: p reads 1 (x1), 2 (x2, rejected); q reads 3 (x1): [x1].
     Fused: p 1, q 2 on x1; p 3, q 4 on x2: [x1; x2]. *)
  Alcotest.(check (result (list string) reject))
    "unfused" (Ok [ "x1" ])
    (Result.map_error ignore (ids unfused));
  Alcotest.(check (result (list string) reject))
    "fused"
    (Ok [ "x1"; "x2" ])
    (Result.map_error ignore (ids fused));
  Alcotest.(check string)
    "blocked"
    (Inspect.to_string unfused)
    (Inspect.to_string
       (Rewrite.simplify ~preserve:Decision_and_success unfused));
  let pure = counter (Some Feature.Pure) in
  let declared = Policy.(filter (p pure) >>> filter (q pure)) in
  Alcotest.(check bool)
    "applied when declared pure" true
    (Inspect.to_string declared
    <> Inspect.to_string
         (Rewrite.simplify ~preserve:Decision_and_success declared))

let h7 () =
  let forged =
    Expr.snapshot
      (Feature.snapshot ~namespace:"memory" ~name:"dep.a" ~ty:Value.Int
         ~measure:u (fun (env : (unit, mem, cand) Env.t) -> Some env.memory.a2))
  in
  match
    Stateful.check
      (Stateful.make ~decide:(Policy.compute forged) ~observe:Outcome.of_number
         ~transition:Transition.unchanged)
  with
  | Error es ->
      Alcotest.(check bool)
        "reserved" true
        (List.mem (Error.Reserved_namespace { feature = "memory.dep.a" }) es)
  | Ok _ -> Alcotest.fail "forged memory feature accepted"

let h8 () =
  let k =
    Feature.candidate ~purity:Pure ~namespace:"h8" ~name:"k" ~ty:Value.Int
      ~measure:u (fun () (_ : cand) -> Some 1L)
  in
  let dep = Feature.dependency in
  Alcotest.(check bool)
    "contramap is conservative" true
    (dep (Feature.contramap (fun x -> x) k) = Feature.unknown);
  Alcotest.(check bool)
    "lift keeps purity, reads the domain" true
    (dep (Env.lift k : ((unit, mem, cand) Env.t, cand, int64) Feature.t)
    = { purity = Pure; reads = Domain });
  let p =
    Stateful.of_pure ~observe:Outcome.of_selection
      Policy.(rank [ asc (Expr.field k) ] >>> take 1)
  in
  Alcotest.(check string)
    "of_pure reads nothing" "{}"
    (Cell.footprint_to_string
       (Stateful.reads (p : (unit, mem, cand, _) Stateful.t)));
  Alcotest.(check int)
    "of_pure writes nothing" 0
    (List.length (Stateful.writes p))

(* H9: rewrites preserve the read trace for features of unknown effects. *)
type item = { name : string; x : int64; y : int64 }

let h9 =
  let log = ref [] in
  let feat name get =
    Feature.candidate ~namespace:"h9" ~name ~ty:Value.Int ~measure:Unitless
      (fun () it ->
        log := (name, it.name) :: !log;
        Some (get it))
  in
  let fx = Expr.field (feat "x" (fun it -> it.x))
  and fy = Expr.field (feat "y" (fun it -> it.y)) in
  let pick b = if b then fx else fy in
  let gen_plan =
    G.(
      quad
        (list_size (int_range 0 3) (pair bool (int_range 0 5)))
        (list_size (int_range 0 2) (pair bool bool))
        (int_range 0 2)
        (pair (int_range 0 2) bool))
  in
  let gen_items =
    G.(
      int_range 0 5 >>= fun n ->
      flatten_list
        (List.init n (fun i ->
             map2
               (fun x y ->
                 {
                   name = "i" ^ string_of_int i;
                   x = Int64.of_int x;
                   y = Int64.of_int y;
                 })
               (int_range 0 5) (int_range 0 5))))
  in
  QCheck.Test.make ~count:500
    ~name:"H9 rewrites preserve the read trace of unknown-effect features"
    (QCheck.make G.(pair gen_plan gen_items))
    (fun ((filters, keys, k, (wrap, left)), items) ->
      let open Policy in
      let fs =
        List.map
          (fun (b, c) -> filter Expr.(ge (pick b) (int (Int64.of_int c))))
          filters
      in
      let chain =
        List.fold_left
          (fun acc f -> if left then acc >>> f else f >>> acc)
          id fs
      in
      let ks =
        List.map
          (fun (b, asc_) -> if asc_ then asc (pick b) else desc (pick b))
          keys
      in
      let p = chain >>> rank ks >>> take k in
      let p =
        match wrap with
        | 0 -> p
        | 1 -> if_ Expr.true_ p (rank [] >>> take 0)
        | _ -> if_ Expr.false_ (rank [] >>> take 0) p
      in
      let set =
        Result.get_ok (Candidate_set.of_list ~id:(fun it -> it.name) items)
      in
      let trace p =
        log := [];
        let r = Result.map Selection.ids (Eval.check_and_run p () set) in
        (r, List.rev !log)
      in
      let original = trace p in
      original = trace (Rewrite.simplify ~preserve:Exact p)
      && original = trace (Rewrite.simplify ~preserve:Decision_and_success p))

(* ---------- Randomness ---------- *)

(* An independent implementation of the documented draw (ADR 0011). *)
let fnv1a s =
  let h = ref 0xcbf29ce484222325L in
  String.iter
    (fun c ->
      h :=
        Int64.mul (Int64.logxor !h (Int64.of_int (Char.code c))) 0x100000001b3L)
    s;
  !h

let splitmix64 x =
  let z = Int64.add x 0x9e3779b97f4a7c15L in
  let z =
    Int64.mul
      (Int64.logxor z (Int64.shift_right_logical z 30))
      0xbf58476d1ce4e5b9L
  in
  let z =
    Int64.mul
      (Int64.logxor z (Int64.shift_right_logical z 27))
      0x94d049bb133111ebL
  in
  Int64.logxor z (Int64.shift_right_logical z 31)

let spec_uniform ~seed ~stream ~candidate ~bound =
  let c = match candidate with None -> 0L | Some id -> fnv1a ("c:" ^ id) in
  let key =
    splitmix64 (Int64.logxor (splitmix64 (Int64.logxor seed (fnv1a stream))) c)
  in
  let t = Int64.unsigned_rem (Int64.neg bound) bound in
  let rec draw i =
    let x = splitmix64 (Int64.add key i) in
    if Int64.unsigned_compare x t >= 0 then Int64.unsigned_rem x bound
    else draw (Int64.succ i)
  in
  draw 0L

let gen_draw =
  G.(
    quad (map Int64.of_int int)
      (string_size ~gen:printable (int_range 0 6))
      (option (string_size ~gen:printable (int_range 0 4)))
      (oneof
         [
           map Int64.of_int (int_range 1 1000);
           map Int64.of_int (int_range 1 max_int);
         ]))

let r3 =
  QCheck.Test.make ~count:1000
    ~name:"R3 exact replay: draws follow the specification"
    (QCheck.make gen_draw) (fun (seed, stream, candidate, bound) ->
      Value.uniform ~seed ~stream ~candidate ~bound
      = Some (spec_uniform ~seed ~stream ~candidate ~bound)
      && Value.uniform ~seed ~stream ~candidate ~bound
         = Value.uniform ~seed ~stream ~candidate ~bound)

let r4 =
  QCheck.Test.make ~count:1000
    ~name:"R4 adversarial seeds alias distinct streams" (QCheck.make gen_draw)
    (fun (seed, s1, candidate, bound) ->
      let s2 = s1 ^ "'" in
      let seed' =
        Int64.logxor seed (Int64.logxor (Value.fnv1a s1) (Value.fnv1a s2))
      in
      Value.uniform ~seed ~stream:s1 ~candidate ~bound
      = Value.uniform ~seed:seed' ~stream:s2 ~candidate ~bound)

let r5 () =
  let draw () =
    Expr.uniform ~seed:(Expr.ctx_int 7L) ~stream:"s" (Expr.int 1000L)
  in
  match
    Eval.check_and_run
      (Policy.compute Expr.(sub (ctx (draw ())) (ctx (draw ()))))
      () (cands [])
  with
  | Ok d -> Alcotest.(check int64) "difference" 0L d
  | Error _ -> Alcotest.fail "draw failed"

let unit_tests =
  [
    t "H1 register t[x] vs entry t[x]" h1;
    t "H2 one register name in two schemas" h2;
    t "H3 schemas refuse duplicates" h3;
    t "H5 unknown dependencies block seq -> par" h5;
    t "H6 classified reads allow seq -> par" h6;
    t "C15 effects observe filter fusion" c15;
    t "H7 reserved namespaces" h7;
    t "H8 classifications" h8;
    t "R5 one stream drawn twice" r5;
  ]

let properties = List.map QCheck_alcotest.to_alcotest [ h4; h9; r3; r4 ]
