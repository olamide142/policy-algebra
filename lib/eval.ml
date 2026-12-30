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

let eval_keys snap (e : _ Candidate_set.entry) keys =
  let rec loop acc = function
    | [] -> Ok (List.rev acc)
    | (k : _ Policy.key) :: rest -> (
        match Expr.eval snap ~id:e.id e.value k.expr with
        | Error err -> Error err
        | Ok v -> loop (v :: acc) rest)
  in
  loop [] keys

let emit_on_ok emit to_step = function
  | Ok v ->
      emit (to_step v);
      Ok v
  | Error err -> Error err

let rec go : type s a b.
    (step -> unit) -> (s, a, b) Policy.t -> s -> a -> (b, Error.t) result =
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
          let kept = Candidate_set.ids out in
          Filtered
            {
              predicate = Expr.to_string pred;
              decisions =
                List.map
                  (fun id -> (id, List.mem id kept))
                  (Candidate_set.ids input);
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

let run checked snap input =
  go (fun _ -> ()) (Check.policy_of checked) snap input

let run_traced checked snap input =
  let steps = ref [] in
  let emit s = steps := s :: !steps in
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
