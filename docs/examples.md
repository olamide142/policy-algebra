# Example programs: commands and observed output

Captured on 2026-12-30 from the commit that adds this file.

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
    1000          0.44       2000          0.15       2000  true
   10000          5.74      20000          0.40      20000  true
  100000         76.10     200000          8.32     200000  true
 1000000       1137.20    2000000         39.52    2000000  true
```
