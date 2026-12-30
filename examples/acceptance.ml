(* The README section 10.1 acceptance expressions, written once against
   abstract features. Each domain adapter instantiates [features]; nothing
   here knows what a request, a job, memory or money is. *)

open Policy_algebra

type ('s, 'c) features = {
  sequence : ('s, 'c, int64) Expr.t;
  duration : ('s, 'c, int64) Expr.t;
  deadline : ('s, 'c, int64) Expr.t;
  priority : ('s, 'c, int64) Expr.t;
  cost : ('s, 'c, int64) Expr.t;
  capacity : ('s, int64) Expr.ctx;
}

type ('s, 'c) case = {
  name : string;
  policy : string;
  features : Feature.Id.t list;  (** Used features, for contract checks. *)
  run : 's -> 'c Candidate_set.t -> (string, Error.t list) result;
}

let show_set s = String.concat ", " (Candidate_set.ids s)
let show_selection s = String.concat ", " (Selection.ids s)

let show_allocation a =
  Printf.sprintf "%s; used %Ld, remaining %Ld"
    (String.concat ", " (Allocation.ids a))
    (Allocation.used a) (Allocation.remaining a)

let case name policy show =
  {
    name;
    policy = Inspect.to_string policy;
    features = Inspect.feature_uses policy;
    run = (fun snap set -> Result.map show (Eval.check_and_run policy snap set));
  }

let cases f =
  let open Policy in
  let fits = Expr.(le f.cost (ctx f.capacity)) in
  let important = Expr.(ge f.priority (int 5L)) in
  let fifo = Named.fifo ~sequence:f.sequence in
  let best_priority =
    Named.highest_priority ~priority:f.priority ~sequence:f.sequence
  in
  [
    case "FIFO" fifo show_selection;
    case "LIFO" (Named.lifo ~sequence:f.sequence) show_selection;
    case "SJF, then queue sequence"
      (Named.sjf ~duration:f.duration ~sequence:f.sequence)
      show_selection;
    case "EDF"
      (Named.edf ~deadline:f.deadline ~sequence:f.sequence)
      show_selection;
    case "Highest priority" best_priority show_selection;
    case "Filter(cost <= capacity)" (filter fits) show_set;
    case "Filter(cost <= capacity) >> FIFO"
      (filter fits >>> fifo)
      show_selection;
    case "Filter(cost <= capacity) >> highest priority"
      (filter fits >>> best_priority)
      show_selection;
    case "Filter(priority >= 5) >> Filter(cost <= capacity)"
      (filter important >>> filter fits)
      show_set;
    case "Filter(cost <= capacity) >> Filter(priority >= 5)"
      (filter fits >>> filter important)
      show_set;
    case "Rank priority desc >> Take(2)"
      (rank [ desc f.priority ] >>> take 2)
      show_selection;
    case "Rank priority desc >> Greedy_pack(cost, capacity)"
      (rank [ desc f.priority ] >>> greedy_pack ~cost:f.cost ~budget:f.capacity)
      show_allocation;
    case "Rank FIFO ascending >> Greedy_pack(cost, capacity)"
      (rank [ asc f.sequence ] >>> greedy_pack ~cost:f.cost ~budget:f.capacity)
      show_allocation;
  ]

let print_report ~title snap set cs =
  Printf.printf "%s\n%s\n" title (String.make (String.length title) '=');
  List.iter
    (fun c ->
      let result =
        match c.run snap set with
        | Ok s -> s
        | Error errs ->
            "ERROR: " ^ String.concat "; " (List.map Error.to_string errs)
      in
      Printf.printf "%-52s %s\n    %s\n" c.name result c.policy)
    cs
