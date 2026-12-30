(* Proposals. See proposal.mli. The record type is private in the
   interface, so a proposal can only come from [make]: its version, policy
   description and read set always describe the evaluation that produced
   its decision. *)

type 'b t = {
  snapshot_version : int64;
  policy : string;
  reads : string list;
  decision : 'b;
  trace : Eval.step list;
}

let make ~version checked snap input =
  match Expr.eval_ctx snap version with
  | Error err -> Error (err, [])
  | Ok snapshot_version -> (
      let p = Check.policy_of checked in
      match Eval.run_traced checked snap input with
      | Error (err, steps) -> Error (err, steps)
      | Ok (decision, trace) ->
          Ok
            {
              snapshot_version;
              policy = Inspect.to_string p;
              reads = List.map Feature.Id.to_string (Inspect.features p);
              decision;
              trace;
            })

let validate ~current_version p =
  if Int64.equal p.snapshot_version current_version then Ok p
  else
    Error
      (Error.Stale_snapshot
         { proposed = p.snapshot_version; current = current_version })
