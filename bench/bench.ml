(* Tiny reference benchmark: rank >>> take 1 (full sort) versus best (linear
   scan), which Rewrite.rank_take1_to_best justifies as decision- and
   error-equivalent. Reports CPU time, feature reads and output parity.
   Indicative only: one machine, no warm-up control, Sys.time resolution. *)

open Policy_algebra

type job = { id : string; priority : int64; seq : int64 }

let reads = ref 0

let feature name get =
  Feature.candidate ~namespace:"bench" ~name ~ty:Value.Int ~measure:Unitless
    (fun () j ->
      incr reads;
      Some (get j))

let priority = Expr.field (feature "priority" (fun j -> j.priority))
let seq = Expr.field (feature "seq" (fun j -> j.seq))
let keys = Policy.[ desc priority; asc seq ]

let time f =
  reads := 0;
  let t0 = Sys.time () in
  let r = f () in
  (r, Sys.time () -. t0, !reads)

let () =
  let rand = Random.State.make [| 42 |] in
  Printf.printf "%8s  %12s %10s  %12s %10s  %s\n" "n" "rank+take ms" "reads"
    "best ms" "reads" "same decision";
  List.iter
    (fun n ->
      let jobs =
        List.init n (fun i ->
            {
              id = Printf.sprintf "j%07d" i;
              priority = Int64.of_int (Random.State.int rand 100);
              seq = Int64.of_int i;
            })
      in
      let set =
        Result.get_ok (Candidate_set.of_list ~id:(fun j -> j.id) jobs)
      in
      let run p () =
        match Check.policy p with
        | Error _ -> failwith "check"
        | Ok c -> Result.map Selection.ids (Eval.run c () set)
      in
      let r1, t1, n1 = time (run Policy.(rank keys >>> take 1)) in
      let r2, t2, n2 = time (run (Policy.best keys)) in
      Printf.printf "%8d  %12.2f %10d  %12.2f %10d  %b\n" n (t1 *. 1000.) n1
        (t2 *. 1000.) n2 (r1 = r2))
    [ 1_000; 10_000; 100_000; 1_000_000 ]

(* Filter, untraced versus traced: the untraced run should do no diagnostic
   work, and the traced run should grow linearly (the filter trace is a
   linear merge, not per-candidate membership tests). *)
let () =
  print_newline ();
  Printf.printf "%8s  %14s  %14s\n" "n" "filter ms" "filter traced ms";
  List.iter
    (fun n ->
      let jobs =
        List.init n (fun i ->
            {
              id = Printf.sprintf "j%07d" i;
              priority = Int64.of_int (i mod 100);
              seq = Int64.of_int i;
            })
      in
      let set =
        Result.get_ok (Candidate_set.of_list ~id:(fun j -> j.id) jobs)
      in
      let p =
        match Check.policy Policy.(filter Expr.(lt priority (int 50L))) with
        | Ok c -> c
        | Error _ -> failwith "check"
      in
      let _, t1, _ = time (fun () -> Eval.run p () set) in
      let _, t2, _ = time (fun () -> Eval.run_traced p () set) in
      Printf.printf "%8d  %14.2f  %14.2f\n" n (t1 *. 1000.) (t2 *. 1000.))
    [ 1_000; 10_000; 100_000 ]
