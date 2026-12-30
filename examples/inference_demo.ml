open Policy_algebra
module I = Policy_algebra_examples.Inference_requests
module A = Policy_algebra_examples.Acceptance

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
      | Ok checked -> (
          Printf.printf "snapshot_version: %Ld\npolicy: %s\n" I.snapshot.version
            (Inspect.to_string policy);
          match Eval.run_traced checked I.snapshot set with
          | Ok (selection, steps) ->
              print_endline (Eval.trace_to_string steps);
              Printf.printf "proposal: %s\n"
                (String.concat ", " (Selection.ids selection))
          | Error (e, steps) ->
              print_endline (Eval.trace_to_string steps);
              Printf.printf "error: %s\n" (Error.to_string e)))
