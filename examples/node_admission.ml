(* Illustrative adapter: admitting jobs onto one node with several
   resources (CPU, memory, GPU). Not part of the core algebra.

   Jobs are ranked by priority, then arrival; each is admitted if it fits
   every resource that remains (Policy.pack, ADR 0014). The contracts
   declare where each feature comes from (ADR 0013). *)

open Policy_algebra

type job = {
  id : string;
  seq : int64;
  priority : int64;
  cpu_milli : int64;
  mem_mib : int64;
  gpus : int64;
}

type node = { cpu_free : int64; mem_free : int64; gpu_free : int64 }

let namespace = "node"
let millicpu = Value.Measure.Named "millicpu"
let mib = Value.Measure.Named "MiB"
let gpu = Value.Measure.Named "gpu"

let job_feature name measure get =
  Feature.candidate ~namespace ~name ~ty:Value.Int ~measure (fun (_ : node) j ->
      Some (get j))

let node_feature name measure get =
  Feature.snapshot ~namespace ~name ~ty:Value.Int ~measure (fun n ->
      Some (get n))

let seq = job_feature "seq" (Named "sequence") (fun j -> j.seq)
let priority = job_feature "priority" Unitless (fun j -> j.priority)
let cpu = job_feature "cpu_request" millicpu (fun j -> j.cpu_milli)
let mem = job_feature "mem_request" mib (fun j -> j.mem_mib)
let gpus = job_feature "gpu_request" gpu (fun j -> j.gpus)
let cpu_free = node_feature "cpu_free" millicpu (fun n -> n.cpu_free)
let mem_free = node_feature "mem_free" mib (fun n -> n.mem_free)
let gpu_free = node_feature "gpu_free" gpu (fun n -> n.gpu_free)

let policy =
  Policy.(
    rank [ desc (Expr.field priority); asc (Expr.field seq) ]
    >>> pack
          [
            resource "cpu" ~cost:(Expr.field cpu)
              ~budget:(Expr.ctx_field cpu_free);
            resource "memory" ~cost:(Expr.field mem)
              ~budget:(Expr.ctx_field mem_free);
            resource "gpu" ~cost:(Expr.field gpus)
              ~budget:(Expr.ctx_field gpu_free);
          ])

let contracts =
  let job k description =
    Contract.candidate ~description ~source:"job_spec" ~missing:Never_missing
      ~range:(0L, Int64.max_int) k
  in
  let free k description =
    Contract.snapshot ~description ~source:"node_monitor" ~missing:Never_missing
      ~max_age:2L ~range:(0L, Int64.max_int) k
  in
  [
    job seq "submission order";
    job priority "scheduling priority";
    job cpu "CPU request";
    job mem "memory request";
    job gpus "GPU request";
    free cpu_free "unreserved CPU";
    free mem_free "unreserved memory";
    free gpu_free "unreserved GPUs";
  ]

let job id seq priority cpu_milli mem_mib gpus =
  { id; seq; priority; cpu_milli; mem_mib; gpus }

(* A node with 4 CPUs, 16 GiB and one GPU, and five waiting jobs. *)
let node = { cpu_free = 4000L; mem_free = 16384L; gpu_free = 1L }

let jobs =
  [
    job "train" 1L 9L 2000L 8192L 1L;
    job "finetune" 2L 8L 1000L 4096L 1L;
    job "etl" 3L 5L 1500L 6144L 0L;
    job "report" 4L 5L 500L 2048L 0L;
    job "backup" 5L 1L 500L 512L 0L;
  ]

let candidates js = Candidate_set.of_list ~id:(fun j -> j.id) js
