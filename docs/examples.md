# Example programs: commands and observed output

Captured on 2026-12-30 from the commit that last updated this file.

```sh
dune exec examples/inference_demo.exe
```

```text
Inference requests (snapshot version 42, memory 5)
==================================================
FIFO                                                 A
    rank(enqueue_seq asc) >> take(1)
LIFO                                                 D
    rank(enqueue_seq desc) >> take(1)
SJF, then queue sequence                             B
    rank(estimate_ticks asc, enqueue_seq asc) >> take(1)
EDF                                                  C
    rank(deadline_tick asc, enqueue_seq asc) >> take(1)
Highest priority                                     A
    rank(priority desc, enqueue_seq asc) >> take(1)
Filter(cost <= capacity)                             B, C
    filter(memory_units <= memory_available)
Filter(cost <= capacity) >> FIFO                     B
    filter(memory_units <= memory_available) >> rank(enqueue_seq asc) >> take(1)
Filter(cost <= capacity) >> highest priority         C
    filter(memory_units <= memory_available) >> rank(priority desc, enqueue_seq asc) >> take(1)
Filter(priority >= 5) >> Filter(cost <= capacity)    C
    filter(priority >= 5) >> filter(memory_units <= memory_available)
Filter(cost <= capacity) >> Filter(priority >= 5)    C
    filter(memory_units <= memory_available) >> filter(priority >= 5)
Rank priority desc >> Take(2)                        A, C
    rank(priority desc) >> take(2)
Rank priority desc >> Greedy_pack(cost, capacity)    C, B; used 5, remaining 0
    rank(priority desc) >> greedy_pack(cost=memory_units, budget=memory_available)
Rank FIFO ascending >> Greedy_pack(cost, capacity)   B, C; used 5, remaining 0
    rank(enqueue_seq asc) >> greedy_pack(cost=memory_units, budget=memory_available)

snapshot_version: 42
policy: filter(memory_units <= 5) >> rank(priority desc) >> take(1)
filter(memory_units <= 5): A rejected; B accepted; C accepted; D rejected
rank(priority desc): C, B
take(1): C
proposal: C

More policies (now = 15)
========================
Least slack                                  C
    rank(((deadline_tick - now_tick) - estimate_ticks) asc, enqueue_seq asc) >> take(1)
Oldest waiting                               A
    rank((now_tick - arrival_tick) desc, enqueue_seq asc) >> take(1)
Partition by memory fit                      fits: B, C | does not fit: A, D
    both(filter(memory_units <= memory_available), filter(not(memory_units <= memory_available)))
Highest priority, then guard memory fit      rejected by guard(memory_units <= memory_available) (violations: A)
    rank(priority desc, enqueue_seq asc) >> take(1) >> guard(memory_units <= memory_available)
Fit first, then highest priority             accepted: C
    filter(memory_units <= memory_available) >> rank(priority desc, enqueue_seq asc) >> take(1) >> accept
Admit only if memory is available            accepted: C
    if(memory_available >= 1, filter(memory_units <= memory_available) >> rank(priority desc, enqueue_seq asc) >> take(1) >> accept, reject("no free memory"))

Proposal at snapshot version 42: C
  reads: inference.memory_units, inference.memory_available, inference.priority, inference.enqueue_seq
  validate at version 42: ok
  validate at version 43: stale proposal: made at snapshot version 42, current is 43

Quorum selection with an aggregate guard (k = 3)
===============================================
four up: accepted: r2, r4, r1
filter(available): r1 accepted; r2 accepted; r3 rejected; r4 accepted; r5 accepted
rank(latency asc): r2, r4, r1, r5
take(3): r2, r4, r1
require(count(selected) >= 3): 3, accepted
two up: rejected by require(count(selected) >= 3)
filter(available): r1 accepted; r2 rejected; r3 rejected; r4 accepted
rank(latency asc): r4, r1
take(3): r4, r1
require(count(selected) >= 3): 2, rejected
```

```sh
dune exec examples/work_demo.exe
```

```text
Work allocation (revision 7, credits 5)
=======================================
FIFO                                                 J1
    rank(insertion_seq asc) >> take(1)
LIFO                                                 J4
    rank(insertion_seq desc) >> take(1)
SJF, then queue sequence                             J2
    rank(expected_minutes asc, insertion_seq asc) >> take(1)
EDF                                                  J3
    rank(due_minute asc, insertion_seq asc) >> take(1)
Highest priority                                     J1
    rank(urgency desc, insertion_seq asc) >> take(1)
Filter(cost <= capacity)                             J2, J3
    filter(cost_credits <= credits_available)
Filter(cost <= capacity) >> FIFO                     J2
    filter(cost_credits <= credits_available) >> rank(insertion_seq asc) >> take(1)
Filter(cost <= capacity) >> highest priority         J3
    filter(cost_credits <= credits_available) >> rank(urgency desc, insertion_seq asc) >> take(1)
Filter(priority >= 5) >> Filter(cost <= capacity)    J3
    filter(urgency >= 5) >> filter(cost_credits <= credits_available)
Filter(cost <= capacity) >> Filter(priority >= 5)    J3
    filter(cost_credits <= credits_available) >> filter(urgency >= 5)
Rank priority desc >> Take(2)                        J1, J3
    rank(urgency desc) >> take(2)
Rank priority desc >> Greedy_pack(cost, capacity)    J3, J2; used 5, remaining 0
    rank(urgency desc) >> greedy_pack(cost=cost_credits, budget=credits_available)
Rank FIFO ascending >> Greedy_pack(cost, capacity)   J2, J3; used 5, remaining 0
    rank(insertion_seq asc) >> greedy_pack(cost=cost_credits, budget=credits_available)

Node admission (cpu 4000 millicpu, memory 16384 MiB, 1 gpu)
===========================================================
rank(priority desc, seq asc) >> pack(cpu: cost=cpu_request, budget=cpu_free, memory: cost=mem_request, budget=mem_free, gpu: cost=gpu_request, budget=gpu_free)
contracts: ok; sources: job_spec, node_monitor; may be missing: none
rank(priority desc, seq asc): train, finetune, etl, report, backup
pack(cpu used 4000 of 4000; memory used 16384 of 16384; gpu used 1 of 1): train selected (cpu 2000, memory 8192, gpu 1); finetune skipped (cpu 1000, memory 4096, gpu 1; blocked by gpu); etl selected (cpu 1500, memory 6144, gpu 0); report selected (cpu 500, memory 2048, gpu 0); backup skipped (cpu 500, memory 512, gpu 0; blocked by cpu, memory)```

```sh
dune exec examples/stateful_demo.exe
```

```text
Round robin (least recently served)
===================================
decide: rank(round_robin.last_served asc, seq asc) >> take(1); transition: last_served[selected] := now
  tick 0: w1
  tick 1: w2
  tick 2: w3
  tick 3: w1
  tick 4: w2
  tick 5: w3
  tick 6: w1

Rate limiter (GCRA, interval 2 ticks, burst 3)
==============================================
decide: if(rate_limiter.tat <= (now + 4), rank(seq asc) >> take(1) >> accept, reject("rate limited")); transition: when accepted: tat := (max(rate_limiter.tat, now) + 2)
  tick 0 r1: accepted                     tat after = 2
  tick 0 r2: accepted                     tat after = 4
  tick 0 r3: accepted                     tat after = 6
  tick 0 r4: rejected (rate limited)      tat after = 6
  tick 1 r5: rejected (rate limited)      tat after = 6
  tick 2 r6: accepted                     tat after = 8
  tick 6 r7: accepted                     tat after = 10
  tick 6 r8: accepted                     tat after = 12

Token bucket (capacity 2 tokens, rate 1 token/tick)
===================================================
decide: if(min(capacity, (token_bucket.tokens + ((now - token_bucket.last) * rate))) >= 1, rank(seq asc) >> take(1) >> accept, reject("rate limited")); transition: last := now; when accepted: tokens := (min(capacity, (token_bucket.tokens + ((now - token_bucket.last) * rate))) - 1); when not(accepted): tokens := min(capacity, (token_bucket.tokens + ((now - token_bucket.last) * rate)))
  tick 0 r1: accepted                     tokens after = 1
  tick 0 r2: accepted                     tokens after = 0
  tick 0 r3: rejected (rate limited)      tokens after = 0
  tick 1 r4: accepted                     tokens after = 0
  tick 1 r5: rejected (rate limited)      tokens after = 0
  tick 4 r6: accepted                     tokens after = 1
  tick 4 r7: accepted                     tokens after = 0
  tick 4 r8: rejected (rate limited)      tokens after = 0

Retry with backoff (base 1, cap 4, at most 5 attempts)
======================================================
decide: if((not(succeeded) && (now >= retry_backoff.next_at && retry_backoff.attempts < 5)), rank(seq asc) >> take(1) >> accept, reject("backing off")); transition: when succeeded: (attempts := 0; delay := 1; next_at := now); when (accepted && selected_count >= 1): (attempts := (retry_backoff.attempts + 1); next_at := (now + retry_backoff.delay); delay := min(4, (retry_backoff.delay * 2)))
  tick  0: retry (attempt 1, next at 1, delay now 2)
  tick  1: retry (attempt 2, next at 3, delay now 4)
  tick  3: retry (attempt 3, next at 7, delay now 4)
  tick  7: retry (attempt 4, next at 11, delay now 4)
  tick 11: retry (attempt 5, next at 15, delay now 4)
  tick 12: succeeded, reset
  tick 13: retry (attempt 1, next at 14, delay now 2)
  tick 14: retry (attempt 2, next at 16, delay now 4)

Autoscaler (HPA rule over replica counts 1..10)
===============================================
rank(max(0, ((current * metric) - (replicas * target))) asc, replicas asc) >> take(1)
  3 replicas at 900 millicpu, target 500: scale to 6 (closed form 6)
  4 replicas at 200 millicpu, target 500: scale to 2 (closed form 2)
  8 replicas at 900 millicpu, target 500: scale to 10 (closed form 15)

Cache eviction with event-driven history (capacity 3)
=====================================================
accesses: a a a b c d b e a c
LRU: decide: rank(cache.last_access asc) >> take(1); transition: unchanged; on event: last_access[selected] := now
  evictions: a a a b c d(-a) b e(-c) a(-d) c(-b)
LFU: decide: rank(cache.count asc, cache.last_access asc) >> take(1); transition: count[selected] := 0; on event: count[selected] := (cache.count + 1); last_access[selected] := now
  evictions: a a a b c d(-b) b(-c) e(-d) a c(-b)

PID controller (numeric decision), closed loop
==============================================
decide: compute(max(0, min(400, floor((((kp_milli * (setpoint - measurement)) + (ki_milli * max(-1000, min(1000, (pid.integral + ((setpoint - measurement) * dt)))))) + floor((kd_milli * ((setpoint - measurement) - pid.prev_error)) / dt)) / 1000)))); transition: integral := max(-1000, min(1000, (pid.integral + ((setpoint - measurement) * dt)))); prev_error := (setpoint - measurement)
  tick  0: level  20, output 216, integral   80
  tick  3: level  71, output  91, integral  186
  tick  6: level  80, output  89, integral  253
  tick  9: level  84, output  92, integral  305
  tick 12: level  87, output  94, integral  347
  tick 15: level  90, output  95, integral  380
  tick 18: level  92, output  96, integral  406
  tick 21: level  93, output  99, integral  428
  tick 24: level  95, output  98, integral  445
  tick 27: level  96, output  99, integral  458
  tick 30: level  97, output  99, integral  469

Epsilon-greedy bandit (explicit, seeded randomness)
===================================================
arms pay 1 with probability (per mille): a 200, b 500, c 700
  epsilon    0/1000, 2000 rounds: pulls a 2000, b 0, c 0
decide: if(uniform[explore](1000; seed seed) < 100, rank(uniform[arm](4611686018427387904; seed seed) asc) >> take(1), rank(floor((bandit.total * 1000) / max(bandit.pulls, 1)) desc) >> take(1)); transition: unchanged; on event: pulls[selected] := (bandit.pulls + 1); total[selected] := (bandit.total + reward)
  epsilon  100/1000, 2000 rounds: pulls a 72, b 82, c 1846
  epsilon 1000/1000, 2000 rounds: pulls a 652, b 679, c 669
```

```sh
dune exec bench/bench.exe   # timings vary by machine
```

```text
       n  rank+take ms      reads       best ms      reads  same decision
    1000          0.43       2000          0.23       2000  true
   10000          5.34      20000          0.41      20000  true
  100000         69.70     200000          6.63     200000  true
 1000000       1072.91    2000000         40.88    2000000  true

       n       filter ms  filter traced ms
    1000            0.04            0.06
   10000            1.40            1.09
  100000            5.62           18.04
```
