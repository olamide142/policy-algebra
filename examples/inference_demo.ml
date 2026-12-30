open Policy_algebra
module I = Policy_algebra_examples.Inference_requests
module A = Policy_algebra_examples.Acceptance

(* Phase 5a vocabulary: derived features, conditionals, guards, partitions
   and proposals, all built from generic primitives. *)
let more_policies set =
  let open Policy in
  let field = Expr.field and now = Expr.snapshot I.now in
  let fits = Expr.(le (field I.memory) (snapshot I.memory_available)) in
  let top =
    Named.highest_priority ~priority:(field I.priority)
      ~sequence:(field I.enqueue_seq)
  in
  let show_sel s =
    match Selection.ids s with [] -> "(none)" | ids -> String.concat ", " ids
  in
  let show_set s = String.concat ", " (Candidate_set.ids s) in
  let report name policy show =
    let result =
      match Eval.check_and_run policy I.snapshot set with
      | Ok v -> show v
      | Error errs ->
          "ERROR: " ^ String.concat "; " (List.map Error.to_string errs)
    in
    Printf.printf "%-44s %s\n    %s\n" name result (Inspect.to_string policy)
  in
  print_endline "More policies (now = 15)";
  print_endline "========================";
  report "Least slack"
    (Named.least_slack ~deadline:(field I.deadline) ~now
       ~remaining:(field I.estimate) ~sequence:(field I.enqueue_seq))
    show_sel;
  report "Oldest waiting"
    (Named.oldest_waiting ~now ~arrival:(field I.arrival)
       ~sequence:(field I.enqueue_seq))
    show_sel;
  report "Partition by memory fit" (partition fits) (fun (a, r) ->
      Printf.sprintf "fits: %s | does not fit: %s" (show_set a) (show_set r));
  report "Highest priority, then guard memory fit"
    (top >>> guard fits)
    (Verdict.to_string show_sel);
  report "Fit first, then highest priority"
    (filter fits >>> top >>> accept)
    (Verdict.to_string show_sel);
  report "Admit only if memory is available"
    (if_
       Expr.(ge (snapshot I.memory_available) (int 1L))
       (filter fits >>> top >>> accept)
       (reject "no free memory"))
    (Verdict.to_string show_sel);
  print_newline ();
  let policy = filter fits >>> top in
  match Check.policy policy with
  | Error _ -> ()
  | Ok checked -> (
      match
        Proposal.make ~version:(Expr.ctx_field I.version) checked I.snapshot set
      with
      | Error (e, _) -> print_endline (Error.to_string e)
      | Ok p ->
          Printf.printf "Proposal at snapshot version %Ld: %s\n  reads: %s\n"
            p.snapshot_version (show_sel p.decision)
            (String.concat ", " p.reads);
          List.iter
            (fun current ->
              Printf.printf "  validate at version %Ld: %s\n" current
                (match Proposal.validate ~current_version:current p with
                | Ok _ -> "ok"
                | Error e -> Error.to_string e))
            [ 42L; 43L ])

let () =
  match I.candidates I.fixture with
  | Error e -> prerr_endline (Error.to_string e)
  | Ok set -> (
      A.print_report
        ~title:
          (Printf.sprintf
             "Inference requests (snapshot version %Ld, memory %Ld)"
             I.snapshot.version I.snapshot.memory_available)
        I.snapshot set (A.cases I.features);
      (* README section 12.3 trace. *)
      let policy =
        Policy.(
          filter Expr.(le (field I.memory) (int 5L))
          >>> rank [ desc (Expr.field I.priority) ]
          >>> take 1)
      in
      print_newline ();
      match Check.policy policy with
      | Error errs ->
          List.iter (fun e -> prerr_endline (Error.to_string e)) errs
      | Ok checked ->
          (Printf.printf "snapshot_version: %Ld\npolicy: %s\n"
             I.snapshot.version (Inspect.to_string policy);
           match Eval.run_traced checked I.snapshot set with
           | Ok (selection, steps) ->
               print_endline (Eval.trace_to_string steps);
               Printf.printf "proposal: %s\n"
                 (String.concat ", " (Selection.ids selection))
           | Error (e, steps) ->
               print_endline (Eval.trace_to_string steps);
               Printf.printf "error: %s\n" (Error.to_string e));
          print_newline ();
          more_policies set)
