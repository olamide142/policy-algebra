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
