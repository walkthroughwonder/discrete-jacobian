# Audit of the crossover-map work (2026-12-16)

*Audit of [CCC_CROSSOVER.md](../CCC_CROSSOVER.md), its code and results, and the
four posts of the Wolfram Community thread. Done with AI assistance (Claude,
Anthropic), like the work it audits. The same assistant wrote the engine and
this audit; what makes the audit independent is listed under "Method" and its
limits under "Limits".*

## Verdict

* **No published number is wrong.** Every result in the note, in the result
  files and in the four Community posts was recomputed and agrees (run times
  aside, see "Limits").
* **The correction of 2026-12-12 stands.** The splice rule and the two restart
  rules are mirror symmetric, on every one of the 36,032,085 states with
  2 to 10 edges, and the sink / source contrast in the tables comes from the
  update order.
* **Six findings, all about wording or documentation** (next section but one).
  One of them changes two counts if a reader follows the text and not the
  code.

## Scope

Audited: `CCC_CROSSOVER.md`, `ccc_crossover.py`, `ccc_live.py`, `ccc_fast.cpp`,
`ccc_fast_check.py`, `ccc_fast_results.jsonl`, the numbers of `CCC_NOTE.md`,
and Community posts 1 to 4 (commit `9bb05a4`, thread as of 2026-12-16).

Not audited: the Lean proofs, `phase1/`, the certifying pipeline, the Wolfram
Language notebook of post 1 (its numbers were recomputed here in Python), and
anything about physics. The "Reading it" section of the note was checked for
consistency with the results, nothing more.

Added later on 2026-12-16: the section "If the order is left to chance" of the
note (a random update order; `ccc_random.cpp`, `ccc_clocks.py`) was written
after this audit and is not covered by it. It has its own checks
(`ccc_random_check.py`), and [`check_note.py`](check_note.py) skips it.

## Method

1. **Replication.** Clean clone of GitHub `main`, documented build, documented
   check script, and regeneration of every committed result row.
2. **Independent re-implementation** ([`audit.cpp`](audit.cpp)), written from
   the definitions in the note and in `ccc_crossover.py` without reading the
   engine's code. It differs from the engine in every part that could hide a
   shared mistake: states are flat byte arrays (the engine packs them into
   128-bit integers); the canonical form is found by a depth-first search with
   forced refinement and automorphism back-jumping (the engine goes breadth
   first with two special prunings); the all-orders classes come from
   fixpoint sweeps on forward links (the engine uses reverse links and
   counters).
3. **Outside references**, none of them written for the engine:
   * the published Python scripts, state by state for E <= 6;
   * nauty (B. McKay, through `pynauty`) as a third-party isomorphism test of
     the state lists ([`nauty_check.py`](nauty_check.py));
   * the engine's own canonical form, compared with the auditor's on every
     state ([`xcanon.cpp`](xcanon.cpp));
   * a fresh Burnside count with no graph code ([`burnside.py`](burnside.py));
   * the definition of the canonical form itself, by trying every permutation.
4. **Every printed number** in the note and the posts, by script
   ([`check_note.py`](check_note.py), [`check_posts.py`](check_posts.py)).

## Results

| Check | Coverage | Result |
|---|---|---|
| Documented build and `ccc_fast_check.py` from a clean clone | as documented | builds, all checks pass (14 s) |
| Regenerating `ccc_fast_results.jsonl` with the engine | all 37 rows, 601 fields | identical |
| Engine built with address and undefined-behaviour sanitizers | E <= 7, every mode | no report |
| Auditor against the Python reference | E = 2 to 6: state lists, three update orders, 55 live attractors, all-orders classes, aeon endings | identical |
| Auditor against the rows published from Python | E = 2 to 7, 12 rows of 13 fields | identical |
| Auditor against the engine's committed rows | E = 2 to 10: all 37 rows, 482 fields (three update orders, all-orders classes, aeon endings) | identical |
| Sampled states against the Python reference at larger sizes | 4,008 states at E = 8 and 4,002 at E = 9: canonical form, successors, mirror image, restart rules, aeon ending under two orders | identical |
| Mirrored update order swaps the sink and source rows | E = 2 to 10, 17 fields each | exact |
| Live attractors (period, basin, vertex count, splices per aeon) | all 767 for E <= 10 | identical in engine and auditor |
| Mirror symmetry of the rule and of the restart rules | all 36,032,085 states with E = 2 to 10 | 0 violations |
| State counts by vertex count against Burnside | E = 1 to 10 | equal |
| State lists under nauty | all 36,032,085 states with E = 2 to 10 (E <= 9 also with a second, directed encoding) | no two states isomorphic |
| Canonical form against every permutation | all states for E <= 6; all but 1, 11, 156 and 1,442 highly symmetric ones at E = 7, 8, 9, 10 | 0 wrong |
| Engine's canonical form against the auditor's, plain and randomly relabelled | all 36,032,085 states with E = 2 to 10 | 0 differences |
| Printed numbers in the note and in post 4 | 304 | all agree |
| Numbers in posts 1 to 3 and in `CCC_NOTE.md` | all checked (single-aeon losses, loop-free fractions, tables, 92 live attractors) | all agree |

New numbers from the audit (not published before):

* The mirrored update order swaps the two columns exactly at E = 10 as well
  (the engine had checked E = 3 to 9).
* At E = 10, 67.6% of states (21,242,469) can end their aeon in more than one
  terminal state (66.0% at E = 9).
* Under the largest-successor order at E = 10 the recurring share is 30.7%
  (sink) / 0.38% (source), settling takes up to 55 cycles, and up to 22.4 of
  24.9 bits are forgotten.
* The min order differs from its mirror image on 58.7% of the 10-edge states.

## Findings

**F1. The restart rules are described slightly differently from the code.**
The note and post 2 say an edge is converted when it runs "into a vertex with
no outgoing edge" (sink) or "out of a vertex with no incoming edge" (source).
The code counts only non-loop edges, so a vertex that carries a loop and no
other outgoing edge is a sink. Read literally, a loop is an outgoing edge and
such a vertex is not. All published numbers follow the code. The two readings
differ on few states and only in two columns:

| E | frozen states, as coded | with loops counted | attractors (min order, sink / source), as coded | with loops counted |
|---|---|---|---|---|
| 6 | 398 | 426 | 409 / 414 | 437 / 442 |
| 7 | 2,036 | 2,080 | 2,053 / 2,056 | 2,097 / 2,100 |
| 8 | 12,267 | 12,332 | 12,319 / 12,301 | 12,384 / 12,366 |
| 9 | 78,744 | 78,838 | 78,863 / 78,793 | 78,957 / 78,887 |

Recurring shares, settling times, and the doomed / contingent / immortal
counts are the same under both readings; total forgetting moves by 0.015 bits
at E = 6 and by less than 0.001 at E = 9. Mirror symmetry holds either way.
(`./audit 9 --min-e 6 --loops-count` computes the other reading.)
*Fix:* one sentence added to the note's Setup and to the docstring of
`ccc_crossover.py`, in the commit that adds this audit.

**F2. Posts 2 and 3 can no longer be edited, so two retracted statements stay
visible there.** The forum has locked them (only post 4 is still editable as
of 2026-12-16). The asymmetry explanation (posts 2 and 3) and "sparse universes
do as well as before" (post 3) are corrected only by post 4 further down.
*Fix:* nothing can be done in those posts; post 4 already names both
statements, and its addendum of 2026-12-16 points to this audit.

**F3. "Each later one erases less" (post 2) is not strictly true.** The first
big bang always erases the most, but later losses do not shrink step by step:
at E = 4 under sink they run 2.78, 0.68, 0.09, 0.03, 0.12, 0.15, 0.28, 0.29
bits. The note was reworded on 2026-12-12 ("no later one erases more than 2.5
bits"); the thread was not. *Fix:* a line in the addendum added to post 4 on
2026-12-16.

**F4. "What survives is only which attractor it fell into" leaves out the
position on the orbit.** The surviving bits (16.3 / 9.6 at E = 10) are right.
But on an attractor longer than one cycle, where the universe is on the orbit
is also kept forever. In the source column that part is 0.61 of 5.75 surviving
bits at E = 6, 0.35 of 7.18 at E = 8 and 0.17 of 8.21 at E = 9; in the sink
column it is below 0.03 bits from E = 6 on. Same sentence in post 2. *Fix:*
reworded in the note, in the commit that adds this audit.

**F5. Small documentation gaps.**
* The note said `ccc_fast_check.py` reruns the first four checks. For check 1
  it reruns the 12 published rows, not the live shares by vertex count or the
  live attractors. (This audit compared those: identical.) Sentence corrected.
* `README.md` listed `CCC_NOTE.md` but not `CCC_CROSSOVER.md` or its code.
  Row added.
* `ccc_fast --canon` (a helper used by the check script) does not validate its
  input; more than 12 edges on a line would overrun a buffer. Left as is
  (the engine was not touched by this audit).
* Loose round numbers in the note: "a third" of the states with two vertices
  fewer than 2E are doomed (31.8%), "three quarters" of the immortal states at
  E = 10 have 5 or fewer vertices (73.8%). In `CCC_NOTE.md` and post 1,
  "roughly 0.65 bits per added edge" is 0.67 (end to end) or 0.68 (fitted).
  The first is now "32%" in the note; the others were left.

**F6. The archived release predates all of this.** The Zenodo record cited in
post 1 is release v1.2.0 (tagged 2026-10-30), the latest release. It contains `CCC_NOTE.md` only. The
crossover note, the engine and the correction exist on `main` alone. Not an
error; a new release would archive the corrected state.

## Limits

* One author for engine and audit. The audit code is separate and uses a
  different method, and nauty, Burnside and the Python scripts are outside
  references, but a review by another person would be stronger.
* At E = 10 the full sets of aeon endings were not recomputed (they were never
  published for E = 10; the engine needs about 8 GB for them).
* Canonical minimality was not brute-forced for the most symmetric states
  (1,442 at E = 10). For those, engine and auditor agree with each other and
  with nauty on which states are distinct.
* Run times and memory in the note were not re-measured on an idle machine.
  The 10-edge all-orders run took 11 min 38 s and 3.28 GB here while other
  jobs were running (note: 12 minutes, 3.3 GB).

## How to rerun

```
g++ -O3 -march=native -fopenmp -std=c++17 -o audit audit.cpp
mkdir -p dump out
./audit 6 --mirror-min --live --endings-full --brute 1e7 --dump dump > out/small.jsonl
python3 validate_small.py out/small.jsonl dump .. 6
./audit 8 --min-e 7 --mirror-min --live --endings-full --brute 2e6 --dump dump > out/E7_8.jsonl
./audit 9 --min-e 9 --mirror-min --live --endings-full --brute 1e6 --dump dump > out/E9.jsonl      # 2 min
./audit 10 --min-e 10 --mirror-min --live --brute 1e6 --dump dump > out/E10.jsonl                   # about 3 GB; 21 min here on two busy cores
python3 compare_engine.py .. out/small.jsonl out/E7_8.jsonl out/E9.jsonl out/E10.jsonl
python3 check_note.py ../CCC_CROSSOVER.md post4.md .. out/small.jsonl out/E7_8.jsonl out/E9.jsonl out/E10.jsonl
python3 check_posts.py .. out/small.jsonl out/E7_8.jsonl
./audit 9 --min-e 8 --sample 4000 | grep '"sample"' > out/sample_E8_9.jsonl
python3 validate_sample.py .. out/sample_E8_9.jsonl
g++ -O2 -std=c++17 -o xcanon xcanon.cpp
./xcanon gen dump/states_E9.bin 9 7 | ../ccc_fast --canon | ./xcanon verify dump/states_E9.bin 9
python3 burnside.py 10
python3 nauty_check.py keys dump/states_E9.bin 9 keys_E9.bin && python3 nauty_check.py count 9 keys_E9.bin   # needs pynauty, numpy; about 2 min
```

The auditor's rows from this audit are in [`results/`](results). (Rows made
before the `H_basin` field was added lack it; `attractor_entropy_E3_9.jsonl`
has it for E = 3 to 9, and `loops_counted_variant_E6_9.jsonl` is the other
reading of finding F1.)
