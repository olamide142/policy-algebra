(* Property tests 1-4, 7-13, 15 and 16 of README section 12.2. The law
   properties (5, 6, 14) and counterexamples (17) belong to Phase 4.
   Each property is checked against an independent plain-OCaml reference. *)

open Policy_algebra
open Fixtures
module G = QCheck.Gen

(* ---------- Generators ---------- *)

let value =
  G.oneof_weighted
    [
      (8, G.map Int64.of_int (G.int_range (-5) 5));
      (1, G.oneof_list [ Int64.max_int; Int64.min_int; 0L ]);
    ]

let nonneg_cost =
  G.oneof_weighted
    [
      (8, G.map Int64.of_int (G.int_range 0 10));
      (1, G.oneof_list [ 0L; Int64.max_int ]);
    ]

let gen_items =
  G.(
    int_range 0 25 >>= fun n ->
    shuffle_list (List.init n (Printf.sprintf "c%02d")) >>= fun names ->
    flatten_list
      (List.map
         (fun id ->
           map3 (fun a b cost -> { id; a; b; cost }) value value nonneg_cost)
         names))

type field = A | B | Cost

let field_expr = function A -> a | B -> b | Cost -> cost

let field_get f (it : item) =
  match f with A -> it.a | B -> it.b | Cost -> it.cost

let field_name = function A -> "a" | B -> "b" | Cost -> "cost"

type key = Policy.direction * field

let gen_keys : key list G.t =
  G.(
    list_size (int_range 0 3)
      (pair (oneof_list Policy.[ Asc; Desc ]) (oneof_list [ A; B; Cost ])))

let policy_keys keys =
  List.map
    (fun (d, f) ->
      match d with
      | Policy.Asc -> Policy.asc (field_expr f)
      | Desc -> Policy.desc (field_expr f))
    keys

let show_keys keys =
  String.concat ", "
    (List.map
       (fun (d, f) ->
         field_name f ^ match d with Policy.Asc -> " asc" | Desc -> " desc")
       keys)

(* Predicates compare the unitless fields a and b with each other and with
   literals, so they always pass the unit check. *)
type pred =
  | P_true
  | P_false
  | P_cmp of Expr.cmp * operand * operand
  | P_and of pred * pred
  | P_or of pred * pred
  | P_not of pred

and operand = O_a | O_b | O_lit of int64

let gen_operand =
  G.(oneof [ return O_a; return O_b; map (fun n -> O_lit n) value ])

let gen_pred =
  G.(
    sized_size (int_range 0 3)
    @@ fix (fun self n ->
        let atom =
          oneof_weighted
            [
              (1, return P_true);
              (1, return P_false);
              ( 6,
                map3
                  (fun op l r -> P_cmp (op, l, r))
                  (oneof_list Expr.[ Lt; Le; Eq; Ge; Gt ])
                  gen_operand gen_operand );
            ]
        in
        if n = 0 then atom
        else
          oneof_weighted
            [
              (3, atom);
              (1, map2 (fun p q -> P_and (p, q)) (self (n - 1)) (self (n - 1)));
              (1, map2 (fun p q -> P_or (p, q)) (self (n - 1)) (self (n - 1)));
              (1, map (fun p -> P_not p) (self (n - 1)));
            ]))

let operand_expr = function O_a -> a | O_b -> b | O_lit n -> Expr.int n

let rec pred_expr = function
  | P_true -> Expr.true_
  | P_false -> Expr.false_
  | P_cmp (op, l, r) -> Expr.cmp op (operand_expr l) (operand_expr r)
  | P_and (p, q) -> Expr.and_ (pred_expr p) (pred_expr q)
  | P_or (p, q) -> Expr.or_ (pred_expr p) (pred_expr q)
  | P_not p -> Expr.not_ (pred_expr p)

let operand_value (it : item) = function
  | O_a -> it.a
  | O_b -> it.b
  | O_lit n -> n

let rec pred_holds it = function
  | P_true -> true
  | P_false -> false
  | P_cmp (op, l, r) -> (
      let c = Int64.compare (operand_value it l) (operand_value it r) in
      match op with
      | Lt -> c < 0
      | Le -> c <= 0
      | Eq -> c = 0
      | Ge -> c >= 0
      | Gt -> c > 0)
  | P_and (p, q) -> pred_holds it p && pred_holds it q
  | P_or (p, q) -> pred_holds it p || pred_holds it q
  | P_not p -> not (pred_holds it p)

(* ---------- Printers and arbitraries ---------- *)

let show_item it =
  Printf.sprintf "%s(a=%Ld b=%Ld cost=%Ld)" it.id it.a it.b it.cost

let show_items items = "[" ^ String.concat "; " (List.map show_item items) ^ "]"
let show_pred p = Expr.to_string (pred_expr p)
let arb_items = QCheck.make ~print:show_items gen_items

let arb_filter =
  QCheck.make
    ~print:(fun (items, p) -> show_items items ^ "\nfilter: " ^ show_pred p)
    G.(pair gen_items gen_pred)

let arb_rank =
  QCheck.make
    ~print:(fun (items, keys) -> show_items items ^ "\nkeys: " ^ show_keys keys)
    G.(pair gen_items gen_keys)

let arb_rank_perm =
  QCheck.make
    ~print:(fun (items, perm, keys) ->
      show_items items ^ "\npermuted: " ^ show_items perm ^ "\nkeys: "
      ^ show_keys keys)
    G.(
      gen_items >>= fun items ->
      map2 (fun perm keys -> (items, perm, keys)) (shuffle_list items) gen_keys)

let arb_take =
  QCheck.make
    ~print:(fun (items, keys, k) ->
      Printf.sprintf "%s\nkeys: %s\nk = %d" (show_items items) (show_keys keys)
        k)
    G.(triple gen_items gen_keys (int_range 0 30))

let gen_budget =
  G.oneof_weighted
    [ (8, G.map Int64.of_int (G.int_range 0 30)); (1, G.return Int64.max_int) ]

let arb_pack =
  QCheck.make
    ~print:(fun (items, keys, budget) ->
      Printf.sprintf "%s\nkeys: %s\nbudget = %Ld" (show_items items)
        (show_keys keys) budget)
    G.(triple gen_items gen_keys gen_budget)

(* ---------- References ---------- *)

let ids_of items = List.map (fun (it : item) -> it.id) items

let ref_compare keys (x : item) (y : item) =
  let rec go = function
    | [] -> String.compare x.id y.id
    | (d, f) :: rest ->
        let c = Int64.compare (field_get f x) (field_get f y) in
        let c = match d with Policy.Asc -> c | Desc -> -c in
        if c <> 0 then c else go rest
  in
  go keys

let ref_pack keys budget items =
  let ranked = List.sort (ref_compare keys) items in
  let rec go remaining acc = function
    | [] -> (List.rev acc, remaining)
    | (it : item) :: rest ->
        if Int64.compare it.cost remaining <= 0 then
          go (Int64.sub remaining it.cost) (it.id :: acc) rest
        else go remaining acc rest
  in
  go budget [] ranked

let rec is_subsequence xs ys =
  match (xs, ys) with
  | [], _ -> true
  | _, [] -> false
  | x :: xs', y :: ys' ->
      if String.equal x y then is_subsequence xs' ys' else is_subsequence xs ys'

let distinct l = List.length (List.sort_uniq String.compare l) = List.length l

let ok = function
  | Ok v -> v
  | Error errs ->
      QCheck.Test.fail_reportf "unexpected error: %s"
        (String.concat "; " (List.map Error.to_string errs))

let run p items = ok (Eval.check_and_run p snap0 (set_exn items))
let rank_policy keys = Policy.rank (policy_keys keys)

(* ---------- Properties ---------- *)

let count = 300
let test = QCheck.Test.make ~count

let filter_props =
  [
    test ~name:"3 filter output is a subsequence of the input" arb_filter
      (fun (items, p) ->
        let out = Candidate_set.ids (run (Policy.filter (pred_expr p)) items) in
        is_subsequence out (ids_of items));
    test ~name:"4 filter retains exactly the satisfying candidates" arb_filter
      (fun (items, p) ->
        let out = Candidate_set.ids (run (Policy.filter (pred_expr p)) items) in
        out = ids_of (List.filter (fun it -> pred_holds it p) items));
  ]

let rank_props =
  [
    test ~name:"7 ranking is ordered by keys, then id" arb_rank
      (fun (items, keys) ->
        let out = Ranked.ids (run (rank_policy keys) items) in
        out = ids_of (List.sort (ref_compare keys) items));
    test ~name:"8 ranking returns exactly the input identities" arb_rank
      (fun (items, keys) ->
        let out = Ranked.ids (run (rank_policy keys) items) in
        List.sort String.compare out = List.sort String.compare (ids_of items));
    test ~name:"9 ranking is independent of input order" arb_rank_perm
      (fun (items, perm, keys) ->
        Ranked.ids (run (rank_policy keys) items)
        = Ranked.ids (run (rank_policy keys) perm));
  ]

let take_props =
  [
    test ~name:"1-2 selection is a duplicate-free subset" arb_take
      (fun (items, keys, k) ->
        let out =
          Selection.ids (run Policy.(rank_policy keys >>> take k) items)
        in
        distinct out && List.for_all (fun id -> List.mem id (ids_of items)) out);
    test ~name:"10 take size is min(k, n)" arb_take (fun (items, keys, k) ->
        Selection.length (run Policy.(rank_policy keys >>> take k) items)
        = min k (List.length items));
    test ~name:"11 top-1 is ranked before every other candidate" arb_rank
      (fun (items, keys) ->
        match
          Selection.entries (run Policy.(rank_policy keys >>> first) items)
        with
        | [] -> items = []
        | [ best ] ->
            List.for_all
              (fun it -> it.id = best.id || ref_compare keys best.value it < 0)
              items
        | _ -> false);
  ]

let pack_props =
  [
    test ~name:"12 packing invariants (used/remaining/budget)" arb_pack
      (fun (items, keys, budget) ->
        let al =
          run
            Policy.(
              rank_policy keys
              >>> greedy_pack ~cost ~budget:(Expr.ctx_int budget))
            items
        in
        Allocation.verify al
        && Int64.equal (Allocation.budget al) budget
        && Int64.compare (Allocation.used al) budget <= 0);
    test
      ~name:"13 packing selects a subsequence of the ranking, as the reference"
      arb_pack (fun (items, keys, budget) ->
        let ranked = Ranked.ids (run (rank_policy keys) items) in
        let al =
          run
            Policy.(
              rank_policy keys
              >>> greedy_pack ~cost ~budget:(Expr.ctx_int budget))
            items
        in
        let ref_ids, ref_remaining = ref_pack keys budget items in
        is_subsequence (Allocation.ids al) ranked
        && Allocation.ids al = ref_ids
        && Int64.equal (Allocation.remaining al) ref_remaining);
  ]

(* Property 16: a second, structurally different domain with the same
   abstract values must produce the same abstract decision. *)
type other = { name : string; metrics : int64 * int64; price : int64 }
type other_snap = { budget : int64 }

let o_feature n m get =
  Feature.candidate ~namespace:"other" ~name:n ~ty:Value.Int ~measure:m
    (fun (_ : other_snap) (o : other) -> Some (get o))

let o_x = Expr.field (o_feature "x" Unitless (fun o -> fst o.metrics))
let o_y = Expr.field (o_feature "y" Unitless (fun o -> snd o.metrics))
let o_price = Expr.field (o_feature "price" (Named "money") (fun o -> o.price))

let o_budget =
  Expr.ctx_field
    (Feature.snapshot ~namespace:"other" ~name:"budget" ~ty:Value.Int
       ~measure:(Named "money") (fun s -> Some s.budget))

let o_field = function A -> o_x | B -> o_y | Cost -> o_price

let other_props =
  [
    test ~name:"15 evaluation is replay-deterministic" arb_pack
      (fun (items, keys, budget) ->
        let p =
          Policy.(
            rank_policy keys >>> greedy_pack ~cost ~budget:(Expr.ctx_int budget))
        in
        let set = set_exn items in
        let once () =
          Result.map Allocation.ids (Eval.check_and_run p snap0 set)
        in
        once () = once ());
    test ~name:"16 a different domain adapter yields the same decision" arb_pack
      (fun (items, keys, budget) ->
        let mine =
          run
            Policy.(
              rank_policy keys
              >>> greedy_pack ~cost ~budget:(Expr.ctx_int budget))
            items
        in
        let others =
          List.map
            (fun it ->
              { name = it.id; metrics = (it.a, it.b); price = it.cost })
            items
        in
        let theirs_policy =
          Policy.(
            rank
              (List.map
                 (fun (d, f) ->
                   match d with
                   | Asc -> asc (o_field f)
                   | Desc -> desc (o_field f))
                 keys)
            >>> greedy_pack ~cost:o_price ~budget:o_budget)
        in
        match Candidate_set.of_list ~id:(fun o -> o.name) others with
        | Error _ -> false
        | Ok set -> (
            match Eval.check_and_run theirs_policy { budget } set with
            | Error _ -> false
            | Ok theirs ->
                Allocation.ids mine = Allocation.ids theirs
                && Int64.equal (Allocation.used mine) (Allocation.used theirs)));
  ]

let all = filter_props @ rank_props @ take_props @ pack_props @ other_props
let _ = arb_items
