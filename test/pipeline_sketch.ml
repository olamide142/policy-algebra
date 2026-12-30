(* EXPERIMENTAL (ADR 0021, docs/pipelines.md): typed stateful pipelines.

   An investigation, kept out of the library on purpose. A stage maps an
   input ['i] to an output ['o] over snapshot ['s], reading memory ['m] and
   proposing a delta. Unlike Compose, where every component receives the
   same candidates, a pipeline feeds one stage's output to the next stage's
   input, with the next stage reading the memory as updated by the previous
   one. Compose.seq is recovered as a special case (PL3).

   Properties (on the random atoms of Stateful_laws):
   - PL1 [>>>] is associative, errors included;
   - PL2 [arr id] is a unit of [>>>], and [arr f >>> arr g = arr (g o f)];
   - PL3 [both_seq a b] (both stages on the same input, sequentially)
     equals Compose.seq a b, so the existing semantics is a special case. *)

open Policy_algebra
module L = Stateful_laws

type ('s, 'm, 'i, 'o) stage = {
  run : 's -> 'm -> 'i -> ('o * 'm Transition.delta, Error.t) result;
}

let ( let* ) = Result.bind

(* Sequential: the second stage reads the first's output and its writes. *)
let ( >>> ) a b =
  {
    run =
      (fun s m i ->
        let* x, da = a.run s m i in
        let* y, db = b.run s (Transition.commit m da) x in
        Ok (y, Transition.override da db));
  }

(* A pure stage: no memory, no effects. *)
let arr f = { run = (fun _ _ i -> Ok (f i, Transition.empty)) }

(* A checked stateful policy is a stage from candidate sets to decisions. *)
let of_stateful c = { run = (fun s m i -> Stateful.step_delta c ~memory:m s i) }

(* Both stages on one input, the second after the first's writes. *)
let both_seq a b =
  {
    run =
      (fun s m i ->
        let* ya, da = a.run s m i in
        let* yb, db = b.run s (Transition.commit m da) i in
        Ok ((ya, yb), Transition.override da db));
  }

let step p (s, m, sel) =
  Result.map
    (fun (y, d) -> (y, Transition.commit m d))
    (p.run s m (L.set_of sel))

let checked_atom spec = match L.atom spec with Compose.Atom c -> c

(* Between stages: keep the first (n mod 4) candidates of the world. *)
let narrow sel n =
  let k = Int64.to_int (Int64.rem (Int64.abs n) 4L) in
  L.set_of (List.filteri (fun i _ -> i < k) sel)

let test = QCheck.Test.make ~count:300

let properties =
  [
    test ~name:"PL1 >>> is associative, errors included" (L.arb_atoms 3)
      (fun (ps, ((_, _, sel) as wd)) ->
        match List.map checked_atom ps with
        | [ a; b; c ] ->
            let a = of_stateful a
            and b = arr (narrow sel) >>> of_stateful b
            and c = arr (narrow sel) >>> of_stateful c in
            step (a >>> b >>> c) wd = step (a >>> (b >>> c)) wd
        | _ -> true);
    test ~name:"PL2 arr laws" (L.arb_atoms 1) (fun (ps, wd) ->
        match List.map checked_atom ps with
        | [ a ] ->
            let a = of_stateful a in
            let f n = Int64.add n 1L and g n = Int64.mul n 2L in
            step (arr Fun.id >>> a) wd = step a wd
            && step (a >>> arr Fun.id) wd = step a wd
            && step (a >>> arr f >>> arr g) wd
               = step (a >>> arr (fun x -> g (f x))) wd
        | _ -> true);
    test ~name:"PL3 Compose.seq is a special case" (L.arb_atoms 2)
      (fun (ps, wd) ->
        match ps with
        | [ a; b ] ->
            step
              (both_seq
                 (of_stateful (checked_atom a))
                 (of_stateful (checked_atom b)))
              wd
            = L.run_c (Compose.seq (L.atom a) (L.atom b)) wd
        | _ -> true);
  ]
  |> List.map QCheck_alcotest.to_alcotest
