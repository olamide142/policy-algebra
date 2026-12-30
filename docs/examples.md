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
```

```sh
dune exec bench/bench.exe   # timings vary by machine
```

```text
       n  rank+take ms      reads       best ms      reads  same decision
    1000          0.61       2000          0.21       2000  true
   10000          6.58      20000          0.43      20000  true
  100000         82.09     200000          8.52     200000  true
 1000000       1273.89    2000000         48.68    2000000  true
```
