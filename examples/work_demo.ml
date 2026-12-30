open Policy_algebra
module W = Policy_algebra_examples.Work_allocation
module A = Policy_algebra_examples.Acceptance

let () =
  match W.candidates W.fixture with
  | Error e -> prerr_endline (Error.to_string e)
  | Ok set ->
      A.print_report
        ~title:
          (Printf.sprintf "Work allocation (revision %Ld, credits %Ld)"
             W.snapshot.revision W.snapshot.credits_available)
        W.snapshot set (A.cases W.features)

(* Multi-resource admission (ADR 0014), with its contracts checked first. *)
module N = Policy_algebra_examples.Node_admission

let () =
  print_endline "";
  print_endline "Node admission (cpu 4000 millicpu, memory 16384 MiB, 1 gpu)";
  print_endline "===========================================================";
  print_endline (Inspect.to_string N.policy);
  match Registry.of_list N.contracts with
  | Error es -> List.iter (fun e -> prerr_endline (Error.to_string e)) es
  | Ok reg -> (
      (match Registry.check_policy reg N.policy with
      | [] -> ()
      | es -> List.iter (fun e -> prerr_endline (Error.to_string e)) es);
      Printf.printf "contracts: ok; sources: %s; may be missing: %s\n"
        (String.concat ", "
           (Registry.sources reg (Inspect.feature_uses N.policy)))
        (match Registry.partial reg (Inspect.feature_uses N.policy) with
        | [] -> "none"
        | fs -> String.concat ", " fs);
      match (N.candidates N.jobs, Check.policy N.policy) with
      | Ok set, Ok p -> (
          match Eval.run_traced p N.node set with
          | Ok (_, trace) -> print_string (Eval.trace_to_string trace)
          | Error (e, _) -> prerr_endline (Error.to_string e))
      | Error e, _ -> prerr_endline (Error.to_string e)
      | _, Error es -> List.iter (fun e -> prerr_endline (Error.to_string e)) es
      )
