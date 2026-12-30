(* Pure reference interpreter. See eval.mli.

   One function, [go], interprets every policy. It takes an [emit] callback
   for trace steps: [run] passes a no-op, and [run_traced] passes one that
   collects them into a local list. The decision logic is therefore the same
   with or without tracing.

   [emit] receives a thunk, not a step. OCaml evaluates arguments eagerly, so
   passing a step would build it (printing expressions, listing ids) even
   when [run] then discards it. With a thunk, the untraced path does no
   diagnostic work at all. *)

type step =
  | Filtered of { predicate : string; decisions : (string * bool) list }
  | Ranked_by of { keys : string; order : string list }
  | Took of { count : int; selected : string list }
  | Best_of of { keys : string; selected : string list }
  | Packed of {
      cost : string;
      budget : int64;
      decisions : (string * Allocation.decision) list;
      used : int64;
      remaining : int64;
    }
  | Packed_vector of {
      resources : Packing.resource list;
      decisions : (string * Packing.decision) list;
    }
  | Branched of { condition : string; taken : bool }
  | Guarded of { guard : string; violations : string list }
  | Rejected_by of { reason : string }
  | Computed of { expr : string; value : int64 }
  | Aggregated of { aggregate : string; value : int64 }
  | Required of { requirement : string; value : int64; holds : bool }

(* Evaluate one candidate's rank keys, left to right, stopping at the first
   error. *)
let eval_keys snap (e : _ Candidate_set.entry) keys =
  let rec loop acc = function
    | [] -> Ok (List.rev acc)
    | (k : _ Policy.key) :: rest -> (
        match Expr.eval snap ~id:e.id e.value k.expr with
        | Error err -> Error err
        | Ok v -> loop (v :: acc) rest)
  in
  loop [] keys

(* Record a trace step only when a stage succeeds. On failure, the steps
   already recorded are those of the stages that completed. *)
let emit_on_ok emit to_step = function
  | Ok v ->
      emit (fun () -> to_step v);
      Ok v
  | Error err -> Error err

(* Per-candidate filter decisions, in input order. [kept] is a subsequence of
   [input] (Candidate_set.filter keeps order), so one linear merge suffices;
   membership tests would be quadratic. *)
let filter_decisions input kept =
  let rec merge acc input kept =
    match (input, kept) with
    | [], _ -> List.rev acc
    | id :: rest, k :: krest when String.equal id k ->
        merge ((id, true) :: acc) rest krest
    | id :: rest, _ -> merge ((id, false) :: acc) rest kept
  in
  merge [] input kept

(* The candidates an aggregate ranges over, in collection order. *)
let members : type a c. (a, c) Policy.members -> a -> c Candidate_set.entry list
    = function
  | Policy.Of_set -> Candidate_set.entries
  | Of_ranked -> Ranked.entries
  | Of_selection -> Selection.entries
  | Of_allocation -> Allocation.selected
  | Of_packing -> Packing.selected

(* Fold an aggregate over the members in order, stopping at the first
   error. A sum is checked; its overflow names the candidate whose term
   overflowed. *)
let aggregate : type s c.
    string ->
    s ->
    (s, c) Policy.aggregate ->
    c Candidate_set.entry list ->
    (int64, Error.t) result =
 fun name snap agg entries ->
  let fold step init e =
    List.fold_left
      (fun acc (x : _ Candidate_set.entry) ->
        Result.bind acc (fun acc ->
            Result.bind (Expr.eval snap ~id:x.id x.value e) (fun v ->
                step x acc v)))
      (Ok init) entries
  in
  let extreme better e d =
    match entries with
    | [] -> Expr.eval_ctx snap d
    | (x : _ Candidate_set.entry) :: rest ->
        Result.bind (Expr.eval snap ~id:x.id x.value e) (fun first ->
            List.fold_left
              (fun acc (y : _ Candidate_set.entry) ->
                Result.bind acc (fun acc ->
                    Result.map
                      (fun v -> if better v acc then v else acc)
                      (Expr.eval snap ~id:y.id y.value e)))
              (Ok first) rest)
  in
  match agg with
  | Policy.Count -> Ok (Int64.of_int (List.length entries))
  | Sum e ->
      fold
        (fun x acc v ->
          match Value.checked_add acc v with
          | Some s -> Ok s
          | None ->
              Error (Error.Overflow { expr = name; candidate = Some x.id }))
        0L e
  | Min_or (e, d) -> extreme (fun v acc -> Int64.compare v acc < 0) e d
  | Max_or (e, d) -> extreme (fun v acc -> Int64.compare v acc > 0) e d

(* Matching a GADT constructor refines the input and output types. In the
   [Filter] branch the compiler knows [a = c Candidate_set.t], so [input] can
   be passed to Candidate_set.filter. Each branch delegates to the
   collection module that owns the invariant, so the interpreter itself never
   constructs a collection. *)
let rec go : type s a b.
    ((unit -> step) -> unit) ->
    (s, a, b) Policy.t ->
    s ->
    a ->
    (b, Error.t) result =
 fun emit p snap input ->
  match p with
  | Policy.Id -> Ok input
  | Then (p, q) -> (
      match go emit p snap input with
      | Error err -> Error err
      | Ok mid -> go emit q snap mid)
  | Filter pred ->
      Candidate_set.filter (fun e -> Expr.eval snap ~id:e.id e.value pred) input
      |> emit_on_ok emit (fun out ->
          Filtered
            {
              predicate = Expr.to_string pred;
              decisions =
                filter_decisions (Candidate_set.ids input)
                  (Candidate_set.ids out);
            })
  | Rank keys ->
      Ranked.rank
        ~directions:(List.map (fun (k : _ Policy.key) -> k.direction) keys)
        ~keys:(fun e -> eval_keys snap e keys)
        input
      |> emit_on_ok emit (fun r ->
          Ranked_by
            {
              keys = String.concat ", " (List.map Inspect.key_to_string keys);
              order = Ranked.ids r;
            })
  | Take k ->
      Selection.take k input
      |> emit_on_ok emit (fun s ->
          Took { count = k; selected = Selection.ids s })
  | Best keys ->
      Selection.best
        ~directions:(List.map (fun (k : _ Policy.key) -> k.direction) keys)
        ~keys:(fun e -> eval_keys snap e keys)
        input
      |> emit_on_ok emit (fun s ->
          Best_of
            {
              keys = String.concat ", " (List.map Inspect.key_to_string keys);
              selected = Selection.ids s;
            })
  (* The budget is a context expression: evaluated once per evaluation, from
     the snapshot alone, before the scan. *)
  | Greedy_pack { cost; budget } -> (
      match Expr.eval_ctx snap budget with
      | Error err -> Error err
      | Ok b ->
          Allocation.greedy_pack ~budget:b
            ~cost:(fun e -> Expr.eval snap ~id:e.id e.value cost)
            input
          |> emit_on_ok emit (fun a ->
              Packed
                {
                  cost = Expr.to_string cost;
                  budget = b;
                  decisions = Allocation.decisions a;
                  used = Allocation.used a;
                  remaining = Allocation.remaining a;
                }))
  (* Budgets first, in resource order, from the snapshot alone; then the
     scan, which evaluates each candidate's costs in resource order. *)
  | Pack rs -> (
      let budgets =
        List.fold_left
          (fun acc (r : _ Policy.resource) ->
            Result.bind acc (fun acc ->
                Result.map
                  (fun b -> (r.resource, b) :: acc)
                  (Expr.eval_ctx snap r.limit)))
          (Ok []) rs
      in
      match budgets with
      | Error err -> Error err
      | Ok budgets ->
          let costs (e : _ Candidate_set.entry) =
            List.fold_left
              (fun acc (r : _ Policy.resource) ->
                Result.bind acc (fun acc ->
                    Result.map
                      (fun c -> c :: acc)
                      (Expr.eval snap ~id:e.id e.value r.demand)))
              (Ok []) rs
            |> Result.map List.rev
          in
          Packing.pack ~budgets:(List.rev budgets) ~costs input
          |> emit_on_ok emit (fun a ->
              Packed_vector
                {
                  resources = Packing.resources a;
                  decisions = Packing.decisions a;
                }))
  | If (c, p, q) -> (
      match Expr.eval_ctx snap c with
      | Error err -> Error err
      | Ok taken ->
          emit (fun () -> Branched { condition = Expr.to_string c; taken });
          go emit (if taken then p else q) snap input)
  | Both (p, q) -> (
      match go emit p snap input with
      | Error err -> Error err
      | Ok x -> (
          match go emit q snap input with
          | Error err -> Error err
          | Ok y -> Ok (x, y)))
  | Fst -> Ok (fst input)
  | Snd -> Ok (snd input)
  | Guard pred ->
      (* Check every selected candidate, in order, stopping at the first
         evaluation error. The selection itself is never changed. *)
      let rec violations acc = function
        | [] -> Ok (List.rev acc)
        | (e : _ Candidate_set.entry) :: rest -> (
            match Expr.eval snap ~id:e.id e.value pred with
            | Error err -> Error err
            | Ok true -> violations acc rest
            | Ok false -> violations (e.id :: acc) rest)
      in
      violations [] (Selection.entries input)
      |> Result.map (fun violations ->
          (* The guard's text is part of a rejection, so it is built only
             then, or when tracing. *)
          let guard () = Printf.sprintf "guard(%s)" (Expr.to_string pred) in
          emit (fun () -> Guarded { guard = guard (); violations });
          if violations = [] then Verdict.Accepted input
          else Verdict.Rejected { reason = guard (); violations })
  | Accept -> Ok (Verdict.Accepted input)
  | Reject reason ->
      emit (fun () -> Rejected_by { reason });
      Ok (Verdict.Rejected { reason; violations = [] })
  | Aggregate (m, agg) ->
      let name = Inspect.aggregate_to_string m agg in
      aggregate name snap agg (members m input)
      |> emit_on_ok emit (fun value -> Aggregated { aggregate = name; value })
  | Require (m, agg, op, k) -> (
      let name = Inspect.aggregate_to_string m agg in
      match aggregate name snap agg (members m input) with
      | Error err -> Error err
      | Ok value -> (
          match Expr.eval_ctx snap k with
          | Error err -> Error err
          | Ok bound ->
              let holds = Expr.compare_with op value bound in
              let requirement () =
                Printf.sprintf "require(%s %s %s)" name (Expr.cmp_to_string op)
                  (Expr.to_string k)
              in
              emit (fun () ->
                  Required { requirement = requirement (); value; holds });
              if holds then Ok (Verdict.Accepted input)
              else
                Ok
                  (Verdict.Rejected { reason = requirement (); violations = [] })
          ))
  | Compute e ->
      Expr.eval_ctx snap e
      |> emit_on_ok emit (fun value ->
          Computed { expr = Expr.to_string e; value })

let run checked snap input =
  go (fun _ -> ()) (Check.policy_of checked) snap input

(* The step list is a local reference created per call, never shared. *)
let run_traced checked snap input =
  let steps = ref [] in
  let emit s = steps := s () :: !steps in
  match go emit (Check.policy_of checked) snap input with
  | Ok v -> Ok (v, List.rev !steps)
  | Error err -> Error (err, List.rev !steps)

let check_and_run p snap input =
  match Check.policy p with
  | Error errs -> Error errs
  | Ok checked -> Result.map_error (fun e -> [ e ]) (run checked snap input)

let ids_or_none = function [] -> "(none)" | ids -> String.concat ", " ids

let step_to_string = function
  | Filtered { predicate; decisions } ->
      Printf.sprintf "filter(%s): %s" predicate
        (match decisions with
        | [] -> "(no candidates)"
        | _ ->
            String.concat "; "
              (List.map
                 (fun (id, kept) ->
                   id ^ if kept then " accepted" else " rejected")
                 decisions))
  | Ranked_by { keys; order } ->
      Printf.sprintf "rank(%s): %s" keys (ids_or_none order)
  | Took { count; selected } ->
      Printf.sprintf "take(%d): %s" count (ids_or_none selected)
  | Best_of { keys; selected } ->
      Printf.sprintf "best(%s): %s" keys (ids_or_none selected)
  | Branched { condition; taken } ->
      Printf.sprintf "if(%s): %s" condition
        (if taken then "true, first branch" else "false, second branch")
  | Guarded { guard; violations = [] } -> guard ^ ": accepted"
  | Guarded { guard; violations } ->
      Printf.sprintf "%s: rejected (violations: %s)" guard
        (String.concat ", " violations)
  | Rejected_by { reason } -> Printf.sprintf "reject: %s" reason
  | Computed { expr; value } -> Printf.sprintf "compute(%s): %Ld" expr value
  | Aggregated { aggregate; value } -> Printf.sprintf "%s: %Ld" aggregate value
  | Required { requirement; value; holds } ->
      Printf.sprintf "%s: %Ld, %s" requirement value
        (if holds then "accepted" else "rejected")
  | Packed_vector { resources; decisions } ->
      let costs cs =
        String.concat ", "
          (List.map2
             (fun (r : Packing.resource) c -> Printf.sprintf "%s %Ld" r.name c)
             resources cs)
      in
      let decision (id, d) =
        match d with
        | Packing.Selected { costs = cs } ->
            Printf.sprintf "%s selected (%s)" id (costs cs)
        | Skipped { costs = cs; blocking } ->
            Printf.sprintf "%s skipped (%s; blocked by %s)" id (costs cs)
              (String.concat ", " blocking)
      in
      Printf.sprintf "pack(%s): %s"
        (String.concat "; "
           (List.map
              (fun (r : Packing.resource) ->
                Printf.sprintf "%s used %Ld of %Ld" r.name r.used r.budget)
              resources))
        (match decisions with
        | [] -> "(no candidates)"
        | _ -> String.concat "; " (List.map decision decisions))
  | Packed { cost; budget; decisions; used; remaining } ->
      let decision (id, d) =
        match d with
        | Allocation.Selected { cost } ->
            Printf.sprintf "%s selected (cost %Ld)" id cost
        | Skipped { cost; remaining } ->
            Printf.sprintf "%s skipped (cost %Ld > remaining %Ld)" id cost
              remaining
      in
      Printf.sprintf
        "greedy_pack(cost=%s, budget=%Ld): %s; used %Ld, remaining %Ld" cost
        budget
        (match decisions with
        | [] -> "(no candidates)"
        | _ -> String.concat "; " (List.map decision decisions))
        used remaining

let trace_to_string steps = String.concat "\n" (List.map step_to_string steps)
