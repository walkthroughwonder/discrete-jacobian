# Repeated aeons: what a splice universe remembers across many big bangs

*Exploratory note, 2026-10-31. Extended 2026-11-15 (E = 7) and 2026-12-12
(E = 8 to 10, every update order, and one correction: next section).
Audited 2026-12-16 ([audit/](audit/README.md)): no number changed, three
sentences reworded.
Follow-up to [CCC_NOTE.md](CCC_NOTE.md) (open question 2, "a crossover map").
Exact computation on small universes; an analogy with cyclic cosmology, not a
physics claim. AI assistance (Claude, Anthropic), disclosed as elsewhere in
this repo.*

## Correction (2026-12-12): the rule is mirror symmetric

Versions of this note before 2026-12-12 said that the splice rule is not
symmetric under edge reversal, and that this is why reseeding at sinks and
reseeding at sources behave so differently. **That was wrong.**

* Reverse every edge of a state. The loop `(a,a)` is still a loop, the edge
  `b -> c` becomes `c -> b`, and the rule turns those into `b -> a -> c`,
  which is the mirror image of the original result `c -> a -> b`. So the
  possible successors of a mirrored state are exactly the mirrored
  successors. Checked on every state with E <= 10 (36 million): no exception.
* The two reseed rules are mirror images of each other (checked on every
  state without a match).
* So "splice, then reseed at sinks" and "splice, then reseed at sources" are
  one model seen in a mirror. They cannot differ.
* The difference in the tables comes from the update policy. "Move to the
  smallest canonical successor" depends on how states are written down, and
  that is not mirror symmetric. Under the mirrored policy (pick the successor
  whose mirror image the old policy would pick in the mirrored state) the
  sink and source columns swap exactly, in every field, for E = 3 to 9
  (and for E = 10 in the 2026-12-16 audit).

The tables therefore compare two update orders, not two kinds of big bang.
The numbers published earlier were correct and are unchanged; finding 4 and
the reading of them are rewritten below, and a new section treats every
update order at once.

## Setup

One **cycle** is an aeon followed by a new big bang:

1. **Aeon.** Run the splice rule `{(a,a),(b,c)} -> {(a,b),(c,a)}` until no
   match exists (the loop clock has run down).
2. **Big bang (reseed).** Turn edges back into loops using only the dead
   state's own shape, so nothing outside the network chooses the restart.
   Two rules, mirror images of each other under edge reversal:
   * `sink`: every non-loop edge `(u, v)` into a vertex with no outgoing
     edge becomes the loop `(v, v)`;
   * `source`: every non-loop edge `(u, v)` out of a vertex with no
     incoming edge becomes the loop `(u, u)`.

   Loops are not counted as outgoing or incoming edges here: a vertex whose
   only edges out (or in) are its own loops is treated as having none. (This
   is what the code has always done; the sentence was added on 2026-12-16
   because the wording alone could be read the other way, and that reading
   gives slightly different tables.)

Both steps conserve the number of edges E, so the set of all states with E
edges (any vertex count, loops and multi-edges allowed, up to isomorphism) is
a finite closed universe. Every starting state is followed, all equally
likely.

**Update order.** When a state has several matches, the result can depend on
which one is applied first (the rule is not causally invariant). The tables in
the next section use one fixed order, the min-successor policy: always move to
the smallest canonical successor. That makes a cycle a deterministic map. The
section after it drops the choice and looks at every order.

Code: [`ccc_crossover.py`](ccc_crossover.py) and [`ccc_live.py`](ccc_live.py)
(reference Python, practical to E = 7) and [`ccc_fast.cpp`](ccc_fast.cpp)
(the same computation by a faster exact method, E <= 10; see "Engine and
checks"). Results: [`ccc_crossover_E6.jsonl`](ccc_crossover_E6.jsonl),
[`ccc_crossover_E7.jsonl`](ccc_crossover_E7.jsonl) and
[`ccc_fast_results.jsonl`](ccc_fast_results.jsonl).

## Results under the min-successor order

| E | states | bits at start | forgotten by 1st big bang | forgotten in total | cycles until settled | attractors | frozen share (sink / source) |
|---|---|---|---|---|---|---|---|
| 3 | 52 | 5.70 | 2.18 / 2.17 | 2.89 / 2.67 | 3 | 8 / 9 | 56% / 56% |
| 4 | 296 | 8.21 | 2.78 / 2.85 | 4.42 / 3.78 | 8 / 5 | 29 / 31 | 82% / 48% |
| 5 | 1724 | 10.75 | 3.52 / 3.70 | 5.75 / 5.51 | 7 / 6 | 86 / 93 | 94% / 34% |
| 6 | 11060 | 13.43 | 4.19 / 4.59 | 6.60 / 7.68 | 9 / 8 | 409 / 414 | 97% / 52% |
| 7 | 74527 | 16.19 | 4.80 / 5.49 | 7.19 / 10.19 | 12 / 17 | 2053 / 2056 | 99.6% / 69% |
| 8 | 533046 | 19.02 | 5.35 / 6.36 | 7.68 / 11.84 | 12 / 22 | 12319 / 12301 | 99.8% / 82% |
| 9 | 3999187 | 21.93 | 5.85 / 7.21 | 8.12 / 13.73 | 14 / 28 | 78863 / 78793 | 99.9% / 89% |
| 10 | 31412182 | 24.90 | 6.33 / 8.03 | 8.57 / 15.34 | 15 / 32 | 541396 / 541123 | 99.9% / 90% |

(Two numbers in a cell are sink / source; one number means both agree.)

**1. Forgetting front-loads, then stops.** The first big bang erases the most
(6.3 to 8.0 bits at E = 10); no later one erases more than 2.5 bits, and
every universe settles within 32 cycles. On a settled orbit the cycle map is a bijection, so
a recurring universe can no longer forget anything: what survives is
*which* attractor it fell into and, on an orbit longer than one cycle, where
on it the universe is (together 16.3 or 9.6 bits out of 24.9 at E = 10).

**2. Most attractors are frozen.** A frozen state has no match and reseeds to
itself, so nothing ever happens again. At E = 10 there are 541,049 of them
(1.7% of all states): 540,436 with no loops and no edge the reseed rule can
convert, and 613 with loops stranded because every other edge touches them.
Frozen states do not depend on the update order, and the count is the same
for both reseed rules, as the mirror symmetry requires.

**3. Some universes recur forever.** Under this order there are 767 live
attractors for E <= 10 (both columns together): the universe evolves in every
aeon and is reborn into the same sequence of states. Periods run from 1 to
10, and each aeon fires between one and eight splices. The largest, at
E = 10 in the source column, is a period-4 orbit on 9 vertices that collects
989,142 of the 31.4 million starting states. A recurring universe never loses
a vertex: splices keep vertices and reseeding can only remove them, so on a
periodic orbit it removes none.

**4. The update order decides the fate, not the restart rule.** In the table
the sink column freezes almost completely (99.93% at E = 10) while a tenth of
the source column keeps recurring. By the correction above this is not a
property of sinks or sources. Three orders, same model:

| update order | share still recurring, sink / source |
|---|---|
| smallest successor (table above) | 0.4% / 31% at E = 7, 0.2% / 18% at E = 8, 0.1% / 11% at E = 9 |
| its mirror image | 31% / 0.4%, 18% / 0.2%, 11% / 0.1% (exact swap) |
| largest successor | 78% / 0.05%, 19% / 0.08%, 69% / 0.11% |

How much is forgotten moves with the order too: at E = 9, between 37% and 87%
of the starting information, depending on the pairing.

## Every update order at once

Put every possible move in one graph: a state with matches points to each of
its splice successors, a state without matches points to its reseeded state.
Then each universe is one of three kinds:

* **doomed**: every update order eventually freezes it;
* **immortal**: no update order can ever freeze it;
* **contingent**: it can freeze or recur forever, depending on the order.

| E | states | frozen states | doomed | contingent | immortal | contingent that can reach an immortal state |
|---|---|---|---|---|---|---|
| 3 | 52 | 7 | 55.8% | 0% | 44.2% | (none contingent) |
| 4 | 296 | 25 | 42.6% | 47.0% | 10.5% | all |
| 5 | 1724 | 83 | 21.7% | 77.0% | 1.3% | 1156 of 1327 |
| 6 | 11060 | 398 | 12.2% | 87.4% | 0.4% (46 states) | all |
| 7 | 74527 | 2036 | 6.8% | 93.2% | none | none |
| 8 | 533046 | 12267 | 4.3% | 95.7% | 56 states | 206 of 510159 |
| 9 | 3999187 | 78744 | 2.8% | 97.2% | 211 states | all |
| 10 | 31412182 | 541049 | 2.1% | 97.9% | 206 states | all |

This table is the same for both reseed rules (mirror symmetry), and it does
not depend on any policy.

* **The laws settle less and less.** The share of universes whose fate is
  fixed by the rule alone falls from 100% at E = 3 to 2.1% at E = 10. For
  the rest, heat death and eternal recurrence are both possible and the
  update order chooses.
* **Guaranteed recurrence all but disappears.** Immortal universes are 10%
  of states at E = 4, none at E = 7, and 206 of 31.4 million at E = 10. They
  sit on few vertices: none has more than 10, and at E = 10 three quarters
  have 5 or fewer.
* **Where the doomed ones are.** At both extremes: almost everything on 3
  vertices or fewer, and the very sparse states (E disjoint edges are
  doomed; so are half of the states with one vertex fewer than that, 32%
  with two fewer, 18% with three fewer). In between, nearly every
  universe is contingent (more than 99% of those with 9 to 12 vertices at
  E = 10).
* **Most aeons have no unique ending.** At E = 9, 66% of states can end
  their aeon in more than one terminal state, depending on the order; one
  state has 38,916 possible endings.
* **If the order is left to chance.** Pick each match at random and a
  contingent universe that cannot reach an immortal state freezes with
  probability 1. That is every universe at E = 7 and all but 262 at E = 8.
  At E = 6, 9 and 10 the opposite holds: every contingent universe can reach
  an immortal state, so both endings keep a positive probability. The last
  column moves irregularly with E; no trend can be read from it yet.

## Which universes keep recurring under the min order

This section describes one update order (smallest successor, source column;
by symmetry, the mirrored order with the sink column). Under every order at
once, the same universes are almost all contingent.

Share of states that end on a live attractor, by how many more vertices than
edges the starting state has:

| E | V = E - 2 | E - 1 | E | E + 1 | E + 2 | E + 3 | E + 4 |
|---|---|---|---|---|---|---|---|
| 6 | 0.5% | 36.7% | 73.6% | 83.4% | 81.7% | 76.6% | 68.2% |
| 7 | 17.0% | 6.6% | 58.7% | 76.5% | 80.4% | 80.2% | 77.5% |
| 8 | 0.6% | 6.0% | 45.1% | 64.8% | 72.3% | 75.4% | 77.5% |
| 9 | 2.0% | 2.3% | 37.3% | 57.2% | 65.3% | 68.2% | 68.2% |
| 10 | 1.5% | 6.2% | 37.8% | 56.6% | 65.2% | 69.3% | 72.2% |

* There is a sharp divide near one vertex per edge. With fewer vertices than
  edges few universes recur (22.0%, 9.3%, 3.4%, 1.5%, 3.5% for E = 6 to 10);
  with more vertices than edges most do.
* The 2026-11-15 version said sparse universes "recur as often as before" as
  E grows. That does not hold up: among states with more vertices than edges
  the recurring share is 82.4%, 77.5%, 67.1%, 59.5%, 59.1% for E = 6 to 10.
* The overall share (48%, 31%, 18%, 11%, 10%) falls faster than that because
  dense states take over the count: 52% of states have fewer vertices than
  edges at E = 6, and 84% at E = 10.

**What a splice does.** `{(a,a),(b,c)} -> {(a,b),(c,a)}` replaces the edge
`b -> c` by the path `c -> a -> b`: it reverses one edge and threads the loop
vertex into it. Every aeon is therefore a sequence of edge reversals, one per
loop consumed. (Earlier versions offered this as the reason sinks and sources
behave differently. It is not: see the correction.)

## Engine and checks

`ccc_fast.cpp` computes the same canonical form as `ccc_crossover.py` (the
smallest sorted edge list over all relabelings that keep vertices inside their
(out-degree, in-degree, loops) class) by branch and bound instead of trying
every permutation, and then runs the same pipeline. E <= 7 takes 0.6 s instead
of several minutes; E = 10 (31.4 million states) takes about 9 minutes and
1.7 GB, or 12 minutes and 3.3 GB with the all-orders analysis.

What was checked ([`ccc_fast_check.py`](ccc_fast_check.py) reruns the first
four; of check 1 it reruns the 12 rows, the live attractors were compared
separately):

1. Every number published from the Python scripts for E = 2 to 7 is
   reproduced: 12 rows of 13 fields, the live shares by vertex count, and all
   55 live attractors for E <= 6.
2. The canonical form equals the brute-force one on 24,000 random multigraphs
   with up to 9 edges, and is unchanged by relabeling on highly symmetric
   graphs where brute force is too slow.
3. The number of states, split by vertex count, equals an independent count by
   Burnside's lemma (no graph code) for every E <= 10 (the script checks to
   E = 8 by default).
4. The all-orders classes and the mirror symmetry are re-derived for E <= 6
   in plain Python on top of `ccc_crossover.py`: same counts, no violation.
5. The fates of the 16 loop-free universes with 14 vertices at E = 8 (two
   vertices short of 8 disjoint edges) were re-derived with the Python
   reference: all agree.
6. The all-orders classes were computed by two different routes (the move
   graph above, and the sets of possible aeon endings) and agree on every
   state for E <= 9.
7. No universe that the min order keeps alive is classed doomed, and none that
   it freezes is classed immortal (E <= 10).
8. Independent audit, 2026-12-16 ([audit/](audit/README.md)). A second
   implementation, written without the engine's code and with a different
   canonical-form search, reproduces every row of the result files for
   E <= 10 (49 rows, 638 fields) and all 767 live attractors. nauty and a
   fresh Burnside count confirm the state lists, and the two canonical-form
   algorithms agree on all 36 million states.

## Reading it (interpretation, not result)

* A cyclic universe of this kind loses its past quickly and then stops
  losing it. "Where did our big bang come from?" has a finite, mostly
  forgotten answer: an observer inside can at best learn which recurring
  pattern they are in, not which of the many earlier histories fed it. This
  held under every fixed update order tried (settling took 14 to 48 cycles
  at E = 9, depending on the order).
* The forgetting is relative to an observer who sees only structure. A
  simulator that keeps vertex labels can still rewind every splice step.
* Heat death or eternal return is not decided by the laws here. For 97% of
  universes with 9 edges both are possible, and the order in which matches
  are applied chooses. In Wolfram-model terms the rule is not causally
  invariant and the long-run fate inherits that. In the CCC analogy, the
  choice of foliation matters all the way to whether there is a next aeon.
* There is no sink-versus-source asymmetry. The contrast reported earlier
  belongs to the update order.

## Limits

Small universes (E <= 10). Three deterministic update orders, none with any
physical meaning, plus the all-orders classification, which says what can
happen and not how likely it is. Two reseed rules that are mirror images, so
effectively one. No continuum limit and nothing resembling a conformal
factor. Open next steps: actual probabilities under a random update order
(an absorbing Markov chain on the move graph), reseed rules that are not
mirror images of each other, and why immortal states come and go with E
(none at all at E = 7).
