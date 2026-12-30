(* A discrete PID controller as a stateful numeric policy (ADR 0009).

   The decision is a number (Policy.compute), not a selection: the
   controller's output, clamped to [u_min, u_max]. Memory holds the
   integral (level*tick) and the previous error (level).

   Gains are fixed-point, in thousandths, with derived units, so Check
   verifies that every term is a power:
     kp : power/level           kp * e                 : power
     ki : power/(level*tick)    ki * integral          : power
     kd : power*tick/level      kd * (e - prev) / dt   : power
   and the sum is divided by the dimensionless literal 1000.

     e        = setpoint - measurement
     integral' = clamp(integral + e * dt, -i_max, i_max)      (anti-windup)
     u        = floor((kp*e + ki*integral' + floor(kd*(e - prev) / dt)) / 1000)
     output   = clamp(u, u_min, u_max)

   Transition: integral := integral'; prev := e. *)

open Policy_algebra

type snapshot = {
  setpoint : int64;
  measurement : int64;
  dt : int64;
  kp : int64;
  ki : int64;
  kd : int64;
}

type memory = { integral : int64; prev : int64 }

let empty = { integral = 0L; prev = 0L }

module M = Value.Measure

let level = M.Named "level"
and tick = M.Named "tick"
and power = M.Named "power"

let schema = Memory.schema "pid"

let integral_cell =
  Memory.register ~schema ~name:"integral" ~measure:(M.mul level tick)
    ~get:(fun m -> m.integral)
    ~set:(fun m v -> { m with integral = v })

let prev_cell =
  Memory.register ~schema ~name:"prev_error" ~measure:level
    ~get:(fun m -> m.prev)
    ~set:(fun m v -> { m with prev = v })

(* Each input is a function of unit, so every use is polymorphic in the
   candidate type (a partial application would not be generalized). *)
let input name measure get =
  Expr.snapshot
    (Env.lift_snapshot
       (Feature.snapshot ~namespace:"pid" ~name ~ty:Value.Int ~measure (fun s ->
            Some (get s))))

let setpoint () = input "setpoint" level (fun s -> s.setpoint)
let measurement () = input "measurement" level (fun s -> s.measurement)
let dt () = input "dt" tick (fun s -> s.dt)
let kp () = input "kp_milli" (M.per power level) (fun s -> s.kp)
let ki () = input "ki_milli" (M.per power (M.mul level tick)) (fun s -> s.ki)
let kd () = input "kd_milli" (M.per (M.mul power tick) level) (fun s -> s.kd)
let clamp ~lo ~hi e = Expr.(max_ (int lo) (min_ (int hi) e))

let policy ~u_min ~u_max ~i_max =
  let integral () = Expr.snapshot (Env.register integral_cell)
  and prev () = Expr.snapshot (Env.register prev_cell) in
  let e () = Expr.sub (setpoint ()) (measurement ()) in
  let integral' () =
    clamp ~lo:(Int64.neg i_max) ~hi:i_max
      Expr.(add (integral ()) (mul (e ()) (dt ())))
  in
  let u =
    Expr.(
      div_floor
        (add
           (add (mul (kp ()) (e ())) (mul (ki ()) (integral' ())))
           (div_floor (mul (kd ()) (sub (e ()) (prev ()))) (dt ())))
        (int 1000L))
  in
  Stateful.make
    ~decide:(Policy.compute (clamp ~lo:u_min ~hi:u_max u))
    ~observe:Outcome.of_number
    ~transition:
      Transition.(
        all [ set integral_cell (integral' ()); set prev_cell (e ()) ])

(* The controller has no candidates. *)
let no_candidates : unit Candidate_set.t =
  Result.get_ok (Candidate_set.of_list ~id:(fun () -> "") [])
