# Deeper checks of the random-order result

2026-12-18, audited and corrected 2026-12-20 ([`AUDIT.md`](AUDIT.md)). This folder does not extend the crossover map of
[`CCC_CROSSOVER.md`](../CCC_CROSSOVER.md) beyond E = 10 edges. It asks of each claim in the section
"If the order is left to chance": is it a theorem, is it certified, does it
depend on a convention, and who has checked it besides the program that
produced it. No number published there had to be changed.

The short version:

* **Proved in Lean** (against the semantics of the main development): every
  aeon terminates; the fat-path lemma; a doubling clock with E edges exists
  exactly when E is even or divisible by a Fermat number.
* **Exact:** P(recur for ever) is a known fraction for E = 2 to 8; for
  example 0 at E = 7 and 77322349043/596789889696000 at E = 8.
* **Certified:** for E = 9 and 10 it lies in an interval of relative width
  below 2e-12, checked universe by universe by programs that use nauty and
  share no code with the one that produced it.
* **The headline depends on the starting measure.** For a random labelled
  multigraph on 10 points it is 1.7e-5 at E = 10 instead of 3.2e-5. At E = 8
  it is about 230 times smaller than the published figure on 8 points and
  about 2,100 times smaller on 10. What does not depend on any
  convention: which universes can recur at all, the clocks, the zero at E = 7.
* **The tail has an exact rate.** The chance of surviving one more big bang
  tends to a Perron root λ: (1 + √13)/6 at E = 4, 0.72836 at E = 10.
* **About 60% of the bits of the starting universe survive the first big
  bang, and between 2.6 and 2.95 bits survive all of them** (E = 3 to 7).
* **The order matters first for a loop and a path of two edges.**
* **The Penrose analogy** holds for one of his conditions (information loss
  on top of a locally invertible rule) and contradicts the defining one
  (endless succession). Section 10 says how to keep it.

## 0. The claims, and what verifies each

*Proved*: checked by the Lean kernel (one claim by hand, marked). *Certified*:
exact arithmetic, verified by a checker that shares no code with the program
that produced the result. *Computed*: one or two programs, no certificate.
*Conjectured*: tested, not established.

| # | Claim | Status | What verifies it |
|---|---|---|---|
| 1 | Every aeon terminates, after at most as many splices as the starting state has loops. | proved | Lean: `no_infinite_aeon`, `multiStepIso_length_le`, `aeon_exists` |
| 2 | A match is exactly a loop together with a non-loop edge that avoids it; a splice changes nothing else. | proved | Lean: `concreteStep_event`, `concreteStep_of_match` |
| 3 | Fat-path lemma: after the restart of a fat path (k, j, l) with k, j >= 1 the aeon has one ending, whatever the order. | proved | Lean: `fat_phi`, with `fat_aeon_double`, `fat_aeon_reset`, `fat_aeon_frozen` |
| 4 | The fat paths that return to themselves are exactly the states of the doubling clocks. | proved | Lean: `periodic_iff` |
| 5 | A doubling clock with E edges exists exactly when E is even or divisible by a Fermat number. | proved | Lean: `clock_exists_iff_fermat`. The other E are OEIS A292315. |
| 6 | Control rule `{(a,a)} -> {(a,a')}`: a universe freezes exactly when it has no loop and every vertex has an outgoing edge. | proved by hand (section 11) | reproduced by the unmodified solver for E = 1 to 5 |
| 7 | There are 2, 11, 52, 296, 1724, 11060, 74527, 533046, 3999187, 31412182 universes with 1 to 10 edges. | certified | equal to OEIS A052171, a table computed by others; C++ and Python enumerations; Wolfram for E <= 6; audit: no two listed universes are isomorphic (nauty), and the counts by number of vertices equal OEIS A136564 for E <= 7 |
| 8 | P(never freezes), every universe equally likely: 2/11, 23/52, 7237081/41718240 for E = 2, 3, 4, and the fractions in `certificates/` for E = 5, 6. | certified | substitution by `ccc_exact_check.py` and by `ccc_exact_check.wl` in a Wolfram kernel, both for E <= 6; solved again from the rule text in Wolfram Language for E <= 5, same list of probabilities |
| 9 | At E = 7 every universe freezes with probability 1, for every order with positive probabilities and every starting measure. | certified | a distance to a frozen universe for each of the 74,527, checked with nauty |
| 10 | At E = 8, P(never freezes) = 77322349043/596789889696000 (1 in 7,718.2). | certified | finite sum over move data that the nauty checkers verified in full |
| 11 | At E = 9 it lies between 1.204378043745683e-4 and 1.204378043746111e-4 (1 in 8,303.0); at E = 10 between 3.197460501460207e-5 and 3.197460501464923e-5 (1 in 31,274.8). | certified | `ccc_cert_check.cpp` (nauty): every universe, no failure; `ccc_cert_check.py`: half of the universes at E = 9, no failure |
| 12 | For E <= 10 the closed classes without a frozen universe are eleven doubling clocks and one exception at E = 4. | certified | read off the move data verified under 11; `ccc_small_v.cpp` agrees on up to four vertices; audit: a second four-vertex program agrees |
| 13 | The tail rate at E = 4 is λ = (1 + √13)/6; at E = 5 it is 0.744668189194847..., algebraic of degree 27. | certified | exact transfer matrix and root enclosures by Arb in Python; inside the C++ bounds |
| 14 | λ lies in [0.7387133942690160, 0.7387133942690753], [0.7402599594526273, 0.7402599594526477], [0.7351572372735488, 0.7351572372735517], [0.7231752628635791, 0.7231752628636226], [0.7283599121338241, 0.7283599121338292] for E = 6 to 10. | computed, with outward rounding | `ccc_deep.cpp`; the population's survival ratio agrees to 13 digits; audit: a second implementation (numpy, scipy) finds the same classes and the same roots to 13 digits for E = 4 to 10 |
| 15 | λ and the limiting distribution of the undecided universes do not depend on the starting measure. | computed | same result from the uniform and the labelled start, E = 4 to 10; audit: the left Perron vector from a linear solve gives the same summary numbers for E = 4 to 8 |
| 16 | Bits of the start left after k cycles (section 8). | computed | exact rational recomputation for E <= 4; audit: a second implementation gives the same three decimals for E = 4, 5, 6 |
| 17 | P(never freezes) for a random labelled multigraph (section 2). | computed | weights obtained two ways and checked against an exact identity; exact for E <= 5; audit: recomputed with nauty's weights for E <= 10 and every n from 3 to 100 |
| 18 | On at most four vertices and E = 11 to 16, and on at most three vertices and E <= 24, the closed classes without a frozen universe are exactly the doubling clocks. | computed | prediction registered before the run; state counts equal OEIS A050929; audit: a second program (nauty canonical forms) finds the same counts and classes on four vertices for E = 2 to 15 |
| 19 | The order matters first for a loop and a path of two edges; five more overlaps fail once an edge is attached; the smallest universes whose fate depends on the order have 4 edges and freeze with probability 1/2. | computed | complete lists for E <= 4 |
| 20 | Every number of "If the order is left to chance" in `CCC_CROSSOVER.md` is reproduced. | computed | `ccc_deep.cpp` prints the same rows |
| 21 | For every E other than 4, the closed classes without a frozen universe are exactly the doubling clocks; so for E in A292315 every universe freezes with probability 1. | conjectured | no counterexample within 12 and 18 |
| 22 | The Penrose analogy holds for information loss and fails for endless succession. | judgment | section 10 |

## 1. Definitions

These were fixed before anything in this folder was computed. The Lean
versions are in [`proofs/DiscreteJacobian/Crossover/Defs.lean`](../proofs/DiscreteJacobian/Crossover/Defs.lean),
written against the semantics of [`proofs/DiscreteJacobian/Semantics.lean`](../proofs/DiscreteJacobian/Semantics.lean).

**Labelled state.** A finite list of edges, each an ordered pair of natural
numbers (`State := List Edge`, `Edge := Nat × Nat`). The order of the list
carries no meaning (`MultisetEq`), and neither do the names of the vertices
(`Iso`). A loop is an edge `(v, v)`. Parallel edges are separate occurrences.
A vertex exists only as an end of an edge, so there are no isolated vertices.

**Universe.** An isomorphism class of labelled states with E edges. There are
2, 11, 52, 296, 1724, 11060, 74527, 533046, 3999187, 31412182 of them for
E = 1..10.

**Match and splice.** The rule is `{(a,a),(b,c)} -> {(a,b),(c,a)}` with a, b, c
pairwise different (Lean: `splice`, applied by the injective matching
`ConcreteStep` of the main development). A match is one loop occurrence
`(a,a)` together with one non-loop edge occurrence `(b,c)` that avoids `a`.
The splice removes those two occurrences and adds `(a,b)` and `(c,a)`. Two
parallel copies of an edge give two matches. A state with no match is
*matchless* (`Matchless`).

**Aeon.** A maximal run of splices: `AeonEnds s t` means that t is matchless
and is reached from s by splices. An aeon can have several endings.

**Restart (sink rule).** For a state s, let out(v) be the number of non-loop
edges that leave v. The restart replaces every non-loop edge `(u, v)` with
out(v) = 0 by the loop `(v, v)`, all edges judged on s itself, and leaves
every other edge alone (`restartSink`). The source rule is the mirror image.
Everything below uses the sink rule; the mirror statement holds for the
source rule.

**Frozen, big bang, cycle.** A state is *frozen* if it is matchless and the
restart leaves it unchanged (`FrozenSink`). A *big bang* is a restart that
changes the state. A *cycle* is one aeon followed by one restart.

**Random order.** At every step one match of the current labelled state is
chosen, each with the same probability. On universes this is a Markov chain:
from a universe with W matches, the successor t is reached with probability
w(t)/W, where w(t) is the number of matches whose result is isomorphic to t;
a matchless universe that is not frozen moves to its restart with
probability 1; a frozen universe stays. (The other convention used once in
`CCC_CROSSOVER.md`, every *distinct successor* equally likely, is a different
chain on the same move graph.)

**Fates.** For a universe s: f(s) = P(s ever freezes), z(s) = 1 - f(s). As in
`CCC_CROSSOVER.md`, s is *immortal* if no frozen universe can be reached from
it, *doomed* if every order freezes it, and *contingent* otherwise (some
order freezes it, some order keeps it going for ever). These three depend on
the move graph only. Under the random order z(s) > 0 exactly when s can reach
an immortal universe; a contingent universe that cannot (a deliberately
chosen order could keep it circling, chance cannot) freezes with probability
1. A *closed class* is a set of universes that can all reach one another and
that the chain can never leave; the ones
without a frozen universe are what "recurring for ever" means. *Undecided*
means neither frozen nor immortal.

**Starting measures.** (U) every universe equally likely, the convention of
`CCC_CROSSOVER.md`. (L_n) a random labelled multigraph: E arrows thrown one
after another on n labelled points, tail and head independent and uniform, so
loops and parallel arrows are allowed. Under L_n the universe c has
probability a(c) n(n-1)...(n-V+1) / n^(2E), with V its number of vertices and
a(c) = E!/|Aut(c)|, where Aut(c) also permutes parallel arrows.

**Tail rate.** Q is the map "one big bang, then one aeon" on the undecided
matchless universes: Q(m, m') is the probability that the aeon after the
restart of m ends in m'. Its spectral radius is written λ (lambda); the
number of universes still undecided after k big bangs shrinks like λ^k. The
*quasi-stationary distribution* is the limit of the distribution of the
undecided universes at the end of aeon k.

**Information.** X is the starting universe under (U), S_k the universe after
k cycles (a frozen universe stays where it is). I_k = I(X; S_k) is their
mutual information in bits; I_0 = log2 of the number of universes.

## 2. Which claims depend on which choices

Three choices were made in `CCC_CROSSOVER.md`: the restart rule (sink), what a
random order is (every match equally likely), and the starting measure (every
universe equally likely). A claim is *structural* if it holds for every order
that gives each match a positive probability and for every starting measure;
otherwise it is *numerical*. The sink and source rules are mirror images, and
both starting measures used here are symmetric under the mirror, so every
number below is the same for the source rule.

| Claim | Depends on the order probabilities | Depends on the starting measure |
|---|---|---|
| every aeon ends, after at most as many splices as there are loops | no | no |
| which universes are frozen, doomed, contingent, immortal | no | no |
| the closed classes; the doubling clocks; no clock at E = 7 | no | no |
| the fat-path lemma | no | no |
| at E = 7 every universe freezes with probability 1 | no | no |
| a universe has P(never freezes) > 0 exactly when it can reach an immortal universe | no | no |
| the value of P(freeze) for one universe (1/2 for the two smallest contingent ones) | yes | no |
| the tail rate λ and the quasi-stationary distribution | yes | no, as long as the start gives the leading class or anything upstream of it a positive probability |
| share of contingent universes (97.9% at E = 10) | no | yes: it is a count of classes |
| P(recur for ever), mean number of big bangs, P(no big bang at all) | yes | yes |
| bits of the start that survive | yes | yes |

So the headline of the random-order section, "1 universe in 31,275 recurs for
ever at E = 10", is numerical twice over. Here it is again for a random
labelled multigraph on n points, next to the published convention.

| E | every universe equally likely | random labelled multigraph on n = E points | ratio |
|---|---|---|---|
| 3 | 0.4423 | 0.3704 | 0.84 |
| 4 | 0.1735 | 0.2022 | 1.2 |
| 5 | 0.038 | 0.03191 | 0.84 |
| 6 | 0.0126 | 0.00788 | 0.63 |
| 7 | 0 | 0 |  |
| 8 | 0.0001296 | 5.548e-07 | 0.0043 |
| 9 | 0.0001204 | 2.241e-05 | 0.19 |
| 10 | 3.197e-05 | 1.674e-05 | 0.52 |

The zero at E = 7 is the same in both columns, as it must be. For E = 3 to 6
and at E = 10 the two conventions agree within a factor of two. At E = 9 the
labelled figure is 5 times smaller, and at E = 8 it is about 230 times
smaller. Varying n shows why the cases differ:

| n | 3 | 4 | 5 | 6 | 8 | 10 | 12 | 15 | 20 | 30 | 50 | 100 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| E = 8 | 0.01 | 0.00058 | 6e-05 | 9.7e-06 | 5.5e-07 | 6.2e-08 | 1e-08 | 1.2e-09 | 6.8e-11 | 1.2e-12 | 7.9e-15 | 8e-18 |
| E = 9 | 0.0045 | 0.00044 | 0.00011 | 4.8e-05 | 2.4e-05 | 2.2e-05 | 2.1e-05 | 2e-05 | 2e-05 | 1.8e-05 | 1.6e-05 | 1.1e-05 |
| E = 10 | 0.0029 | 0.00012 | 2.7e-05 | 1.8e-05 | 1.6e-05 | 1.7e-05 | 1.7e-05 | 1.8e-05 | 1.8e-05 | 1.7e-05 | 1.5e-05 | 1.1e-05 |

For E = 9 and 10 the probability settles once n is about 8: it stays between
1.0e-5 and 2.5e-5 for every n from 8 to 100 at E = 9, and between 1.0e-5 and
1.8e-5 at E = 10 (computed for each of these n in the audit, with nauty's
weights), against 1.2e-4 and 3.2e-5 for the published convention.
For E = 8 it falls like n^-10. The reason is structural. At E = 8
only 262 universes (56 of them immortal already, none with more than 6
vertices) can reach the one clock
(8 = 4 x 2, two bundles of four parallel arrows) at all, and a random
multigraph on many points almost never is one of them. At E = 9 and 10 every
contingent universe can reach a clock (3,887,816 and 30,747,992 universes).

The weights of the labelled measure were obtained in two independent ways
(counting the ways to build each universe arrow by arrow during the
enumeration, and E!/|Aut| with nauty's automorphism counts for E <= 9, and for
E = 10 in the audit), they
satisfy the exact identity "sum over universes of a(c) n(n-1)...(n-V+1) equals
n^(2E)" for n = 1 to 20, and for E <= 3 they were checked by listing all
n^(2E) throws for n = 3 and 4.

## 3. What the Lean kernel has checked

Five new files under [`proofs/DiscreteJacobian/Crossover/`](../proofs/DiscreteJacobian/Crossover/),
1061 lines, Lean 4.36.0, no Mathlib, no `sorry`, no `native_decide`. Every
theorem below depends only on the three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); `proofs/VerifyCrossoverAxioms.lean`
prints them. That file is a build target of its own in `proofs/lakefile.toml`,
so the default `lake build` compiles the new modules. They are deliberately
not imported by `proofs/DiscreteJacobian.lean`, which
`run_certifying_pipeline.sh` writes afresh on every run. The pipeline passes
with the new files in place; its source scan covers them.

All statements are about labelled states and the repository's
own `ConcreteStep`, so they hold before any isomorphism reduction. In the rows
on fat paths, a, b, c are three different vertices and k >= 1. Where a restart
is involved j >= 1 as well: with j = 0 the restart would turn the edges a->b
into loops instead.

| Theorem | Statement |
|---|---|
| `concreteStep_loops` | a splice lowers the number of loops by exactly one |
| `no_infinite_aeon` | there is no infinite sequence of splices (up to isomorphism at every step) |
| `multiStepIso_length_le` | a run of k splices from s has k at most the number of loops of s |
| `aeon_exists` | every state has at least one aeon ending |
| `concreteStep_event` | a splice removes one `(x,x)` and one `(y,z)` with x, y, z different and adds `(x,y)`, `(z,x)`; nothing else changes |
| `concreteStep_of_match` | conversely, every loop with a non-loop edge that avoids it is a match |
| `fat_matchless` | the fat path (k, j, l), which is k edges a->b, j edges b->c and l loops on b, has no match (any k, j, l) |
| `restartSink_fat` | for j >= 1, its restart turns the j edges b->c into j loops on c and changes nothing else |
| `fat_aeon_double` | if 1 <= j <= l, every aeon after that restart ends in the fat path (k, 2j, l-j) |
| `fat_aeon_reset` | if l < j and k + l <= j, every such aeon ends in the fat path (k+2l, k, j-k-l) on b, c, a |
| `fat_aeon_frozen` | if l < j < k + l, every such aeon ends in the same frozen triangle: k+l-j edges a->b, j+l edges b->c, j-l edges c->a |
| `fat_phi` | the three cases as one statement, for k, j >= 1: restart and aeon act on fat paths as the map `phi` on triples, for any order |
| `clock_periodic` | every triple (k, k 2^i, k 2^m - k 2^i) with k >= 1 and i <= m returns to itself under `phi` |
| `periodic_iff` | a triple with k, j >= 1 returns to itself under `phi` exactly when it is (k, k 2^i, k 2^m - k 2^i) for some i <= m |
| `clock_exists_iff_fermat` | for E >= 1, a periodic fat path with E edges and k, j >= 1 exists exactly when E is even or divisible by some 2^(2^r) + 1 |

What is *not* proved in Lean: that the closed classes without a frozen
universe are only these clocks (false at E = 4, open beyond the ranges of
section 4), and nothing about probabilities.

To check:

```
cd proofs
lake build
lake env lean VerifyCrossoverAxioms.lean
```

## 4. Closed classes without a frozen universe

These are the only ways to recur for ever. The claim under test was: *they
are the doubling clocks, plus one exception at E = 4*.

**E <= 10, any number of vertices.** Exactly twelve classes: eleven doubling
clocks and the exception.

| E | class | states | vertices | big bangs per lap |
|---|---|---|---|---|
| 2 | clock 1 x 2 | 2 | 3 | 1 |
| 3 | clock 1 x 3 | 5 | 3 | 2 |
| 4 | clock 2 x 2 | 3 | 3 | 1 |
| 4 | the exception | 9 | 4 | 3 |
| 5 | clock 1 x 5 | 10 | 3 | 3 |
| 6 | clock 2 x 3 | 9 | 3 | 2 |
| 6 | clock 3 x 2 | 4 | 3 | 1 |
| 8 | clock 4 x 2 | 5 | 3 | 1 |
| 9 | clock 1 x 9 | 19 | 3 | 4 |
| 9 | clock 3 x 3 | 14 | 3 | 2 |
| 10 | clock 2 x 5 | 21 | 3 | 3 |
| 10 | clock 5 x 2 | 6 | 3 | 1 |

They are read off the checked move data by [`ccc_closed_classes.py`](ccc_closed_classes.py): the
strongly connected classes of the immortal universes with no move out. A
doubling clock "k x (2^n + 1)" is the cycle of fat paths
(k, k 2^i, E - k - k 2^i), i = 0..n; one lap has n + 1 big bangs, the middle
bundle doubling at each until it overflows. The exception at E = 4 has nine
states on four vertices, three big bangs per lap, and is not made of fat
paths.

**At most four vertices, E = 11 to 16: a prediction that could have failed.**
The claim had never been tested on four vertices beyond E = 10. Before any
such run, the prediction "only doubling clocks, one for each way of writing
E = k (2^n + 1); nothing at all at E = 11 and E = 13" was written to
[`PREDICTION.md`](PREDICTION.md) (SHA-256 `108df6b4322def59ca37c6b68a46b3a40811a4cafc529e69f6875d458ef7a015`)
and sent to the repository owner, with the conditions that would refute it.
Then [`ccc_small_v.cpp`](ccc_small_v.cpp) was run. It is a separate program: states are 4 x 4
matrices of edge counts, the canonical form is the smallest matrix over all
24 relabellings, and classes are found by plain reachability.

| E | states on at most 4 vertices | immortal | clocks predicted | clocks found | other closed classes |
|---|---|---|---|---|---|
| 11 | 324,659 | 0 | 0 | 0 | 0 |
| 12 | 729,022 | 204 | 2 | 2 | 0 |
| 13 | 1,567,139 | 0 | 0 | 0 | 0 |
| 14 | 3,242,954 | 87 | 1 | 1 | 0 |
| 15 | 6,479,759 | 283 | 2 | 2 | 0 |
| 16 | 12,547,894 | 271 | 1 | 1 | 0 |

The prediction held in every row. The numbers of states equal OEIS A050929
("directed multigraphs with loops on 4 nodes with n arcs") for every E from
2 to 16, which checks the enumeration independently. In the audit of
2026-12-20 a second program, [`audit/audit_v4.cpp`](audit/audit_v4.cpp) (nauty canonical forms, the
rule on edge lists), found the same numbers of states, frozen states and
immortal states and the same classes for every E from 2 to 15.

**At most three vertices, E <= 24.** Only clocks, 27 of them
([`ccc_clocks.py`](../ccc_clocks.py) in the previous round; `ccc_small_v.cpp` built with `-DV=3`
gives the same counts of states, frozen states, immortal states and classes
for every E).

**Proved.** Among fat paths, the ones that return to themselves are exactly
the clock states (`periodic_iff`), and a clock with E edges exists exactly
when E is even or divisible by a Fermat number (`clock_exists_iff_fermat`).
The numbers of edges without a clock are 1, 7, 11, 13, 19, 23, 29, 31, 37,
41, 43, 47, 49, 53, 59, ...: OEIS A292315, "positive integers not divisible
by any number of the form 2^n + 1 for n >= 0". A quarter of all E are of this
kind (the entry gives the density 1/4).

**Still a conjecture.** *For every E other than 4, the closed classes without
a frozen universe are exactly the doubling clocks.* It would follow that for
E in A292315 every universe freezes with probability 1, as it does at E = 7.
No counterexample exists with E <= 10, or with at most four vertices and
E <= 16, or with at most three vertices and E <= 24. A counterexample would
have to be a closed class that is not a cycle of fat paths; the only one
known is the nine-state class at E = 4.

## 5. Where the order matters

Two matches of a state can interfere only if they share an edge occurrence: a
splice reads and writes nothing but its own two edges, so two matches on four
different edges commute. The minimal configurations in which two splices
compete are therefore one loop with two edges, or one edge with two loops.
[`ccc_critical_pairs.py`](ccc_critical_pairs.py) lists all eight and applies both splices:

| | configuration | the two results | verdict | smallest state in which the two results differ |
|---|---|---|---|---|
| S1 | loop, two disjoint edges: `(0,0) 1→2 3→4` | `2→0, 3→4, 4→1` both times, up to isomorphism | symmetric alone | `(0,0) 1→2 3→4 0→1` |
| S2 | loop, two edges out of one vertex: `(0,0) 1→2 1→3` | `1→2, 2→3, 3→0` both times, up to isomorphism | symmetric alone | `(0,0) 1→2 1→3 0→2` |
| S3 | loop, two edges into one vertex: `(0,0) 1→3 2→3` | `1→2, 2→3, 3→0` both times, up to isomorphism | symmetric alone | `(0,0) 1→3 2→3 0→1` |
| S4 | loop, a path of two edges: `(0,0) 1→2 2→3` | `2→0, 3→1, 3→2` and `1→0, 2→3, 3→0` | **the order matters** | itself |
| S5 | loop, two parallel edges: `(0,0) 1→2 1→2` | `0→1, 1→2, 2→0` both times | identical | none |
| S6 | loop, a two-cycle: `(0,0) 1→2 2→1` | `1→0, 2→0, 2→1` both times, up to isomorphism | symmetric alone | `(0,0) 1→2 2→1 0→1` |
| E1 | edge, loops on two vertices: `(0,0) (1,1) 2→3` | `(0,0), 2→3, 3→1` both times, up to isomorphism | symmetric alone | `(0,0) (1,1) 2→3 (0,0)` |
| E2 | edge, two loops on one vertex: `(0,0) (0,0) 1→2` | `1→2, 2→0, (2,2)` both times | identical | none |

(The results are shown in the canonical labelling the script prints, so the
vertex names on the right are not those on the left.)

Since every aeon terminates (section 3), Newman's lemma says the order could
only matter if some pair of competing splices cannot be brought back together.
There is exactly one such pair that fails on its own:

> **a loop and a directed path of two edges.** From `(0,0), (1,2), (2,3)` the
> two splices give `2→0→1, 2→3` (a vertex with two outgoing edges) and
> `1→2, 0→2, 3→0` (a vertex with two incoming edges). Neither has a loop left,
> so both are aeon endings, and they are not isomorphic.

Five other pairs give isomorphic results when the three edges stand alone, but
the isomorphism has to swap vertices, and one extra edge attached to one of
those vertices breaks it (the last column gives the smallest such state).
In the language of graph rewriting these five are critical pairs that are
joinable but not strongly joinable, which is the situation Plump identified in
1993 as the reason why joinable critical pairs do not give confluence for
graphs (section 9). The remaining two pairs (parallel edges, two loops on one
vertex) give identical results; that is why parallel copies never create
order dependence by themselves, and it is what makes the fat-path lemma work.

Smallest universes in which it shows, from the complete lists:

* an aeon with two different endings: none with 2 edges; with 3 edges exactly
  two of the 52 universes, `(0,0), (1,1), (3,2)` and `(0,0), (2,3), (3,1)`,
  the second being the critical pair itself;
* a fate that depends on the order: none with 3 edges or fewer; with 4 edges
  139 of the 296 universes. The two smallest have three vertices,
  `(0,0), (1,2), (2,0), (2,1)` and `(1,0), (1,1), (2,0), (2,2)`, and each
  freezes with probability exactly 1/2: one of its two endings is frozen,
  the other falls into the 2 x 2 clock at the next big bang.

## 6. Probabilities: exact where feasible, certified intervals elsewhere

P(never freezes) for a universe drawn uniformly from the classes:

| E | universes | P(never freezes) | one in | how |
|---|---|---|---|---|
| 2 | 11 | 2/11 = 0.1818181818 | 5.50 | exact: linear solve, certificate checked by substitution |
| 3 | 52 | 23/52 = 0.4423076923 | 2.26 | exact: linear solve, certificate checked by substitution |
| 4 | 296 | 7237081/41718240 = 0.1734752233 | 5.76 | exact: linear solve, certificate checked by substitution |
| 5 | 1,724 | 3.79975159284641771935e-2... (a fraction with a 41-digit denominator) | 26.32 | exact: linear solve, certificate checked by substitution |
| 6 | 11,060 | 1.25973240346716438031e-2... (a fraction with a 332-digit denominator) | 79.38 | exact: linear solve, certificate checked by substitution |
| 7 | 74,527 | 0 | none | exact: no universe is immortal |
| 8 | 533,046 | 77322349043/596789889696000 = 0.0001295637717 | 7,718.21 | exact: finite sum |
| 9 | 3,999,187 | between 1.204378043745683e-4 and 1.204378043746111e-4 | 8,303.0 | certified interval |
| 10 | 31,412,182 | between 3.197460501460207e-5 and 3.197460501464923e-5 | 31,274.8 | certified interval |

**Exact, E = 2 to 6.** [`ccc_exact.py`](ccc_exact.py) solves the chain in rational
arithmetic (python-flint) from the explicit weighted move graph of the Python
reference, one strongly connected class at a time, and writes a certificate:
for every universe its probability as a fraction, its kind (frozen, immortal,
transient) and its distance to a frozen universe. A certificate is checked by
substitution alone, with no equation solved:
[`ccc_exact_check.py`](ccc_exact_check.py) (its own canonical form and its own move generator)
and [`ccc_exact_check.wl`](ccc_exact_check.wl) (32 lines of Wolfram Language; states identified
by `CanonicalGraph`). The certificates are in [`certificates/`](certificates/).

**Exact, E = 7.** No universe with 7 edges is immortal, so all of them freeze
with probability 1. The certificate is a distance: every universe that is
not frozen has a move to a universe that is strictly nearer to a frozen one
(largest distance 32 moves). That holds for every order with positive
probabilities and every starting measure.

**Exact, E = 8.** Only 262 of the 533,046 universes can reach the clock at
all, and they contain no cycle outside it, so the probability is a finite
sum: [`ccc_exact_small_support.py`](ccc_exact_small_support.py) gives
77322349043/596789889696000. The shortcut is not available at E = 4, 5, 6, 9
and 10, where the universes that can reach a clock contain cycles (the
script stops at the first one).

**Certified intervals, E = 9 and 10 (and again E = 2 to 8).** With
`--deep`, [`ccc_deep.cpp`](ccc_deep.cpp) produces for every universe s two integers
qz(s) and qf(s) with

    1 - qf(s) / 2^58   <=   P(s never freezes)   <=   qz(s) / 2^58 .

Why these are bounds. P(never freezes) is the probability of reaching the
set I of immortal universes, P(freezes) that of reaching a frozen one, and
the two add up to 1 because a finite chain cannot avoid both for ever. For a
target set A, let h_n(s) be the probability of reaching A from s within n
steps. If a function g >= 0 is at least 1 on A and, at every other state, at
least the weighted mean of its values on the successors, then g >= h_n for
all n by induction on n (h_0 is 1 on A and 0 elsewhere; h_{n+1}(s) is the
weighted mean of h_n over the successors), so g bounds the probability of
ever reaching A. qz/2^58 is such a function for A = I and qf/2^58 for the
frozen universes. They are produced by iterating "weighted mean, rounded up"
in 64-bit integers from the trivial bound, so the inequalities hold exactly,
and they are then verified by substitution, state by state.

The intervals are narrow because the iteration was run until no integer
changed: the widest single interval is 42 units of 2^-58 at E = 10.

**Who checked the certificates.** The program that produced them also
checks them, which proves little: the three deliberately wrong builds of
section 11 pass their own check too. The check that counts is
[`ccc_cert_check.py`](ccc_cert_check.py), and for the large sizes the same checks in C++,
[`ccc_cert_check.cpp`](ccc_cert_check.cpp). Neither shares code with `ccc_deep.cpp`. Each recomputes
every match, every successor and every restart from the rule text on the
labelled edge list, identifies each successor with a record of the file by
isomorphism decided by nauty, and tests every inequality in exact integers.
The two agree with each other, down to the number of failures they report on
the planted-bug certificates of section 11.
Coverage: `ccc_cert_check.cpp` has checked every universe for E = 2 to 10 and
found no failure; at E = 10 that is 31,412,182 universes, 218,460,407 matches
and 161,225,993 successor links recomputed, the last number being exactly the
size of the move data. `ccc_cert_check.py` has checked every universe for E =
2 to 8 and 1,999,594 of the 3,999,187 at E = 9 (every universe whose index is
0 or 1 modulo 4), also without a failure
([`results/cert_check_cpp.jsonl`](results/cert_check_cpp.jsonl),
[`results/cert_check_python.jsonl`](results/cert_check_python.jsonl)).

What the two checkers do not test: that the list of universes is complete
and free of repeats. A repeated universe would be harmless for the bounds of
each state, and a missing one would show up as a successor that cannot be
found only if some listed universe leads to it. The audit of 2026-12-20
closed this gap: [`audit/audit_nauty.cpp`](audit/audit_nauty.cpp) takes nauty's canonical form of every
record and finds no two alike for any E from 2 to 10. With the count equal to
OEIS A052171 (section 11), the lists are complete.

## 7. The tail of the big bangs: a Perron root

Among the universes that are still undecided after k big bangs (neither
frozen nor immortal), the fraction that survives the next one tends to a constant λ. It is
the spectral radius of Q (section 1), and Q is block triangular along the
strongly connected classes of the undecided universes, so λ is the largest
Perron root of those classes.

| E | undecided classes with more than one state | leading class: states (without a match) | λ, lower bound | λ, upper bound | 1 - λ |
|---|---|---|---|---|---|
| 4 | 5 | 8 (3) | 0.7675918792439981 | 0.7675918792439983 | 23.24% |
| 5 | 11 | 141 (58) | 0.7446681891948055 | 0.7446681891948659 | 25.53% |
| 6 | 24 | 830 (331) | 0.7387133942690160 | 0.7387133942690753 | 26.13% |
| 7 | 80 | 5,971 (2,484) | 0.7402599594526273 | 0.7402599594526477 | 25.97% |
| 8 | 395 | 40,117 (17,243) | 0.7351572372735488 | 0.7351572372735517 | 26.48% |
| 9 | 2,098 | 309,387 (129,443) | 0.7231752628635791 | 0.7231752628636226 | 27.68% |
| 10 | 12,686 | 2,406,567 (1,035,471) | 0.7283599121338241 | 0.7283599121338292 | 27.16% |

**How the bounds are obtained.** For a class C and a vector x > 0 on its
matchless universes, min (Qx)/x <= root of C <= max (Qx)/x (the
Collatz-Wielandt quotients). The proof needs two lines. If Qx <= μx with
x > 0, then Q^n x <= μ^n x, every entry of Q^n is at most μ^n max(x)/min(x),
and the spectral radius is at most μ. If Qx >= μx with x >= 0 not zero, then
Q^n x >= μ^n x, the norm of Q^n is at least μ^n, and the spectral radius is
at least μ. `ccc_deep.cpp` finds x by a shifted power iteration inside each
class and then evaluates the two quotients twice more, once with every
floating-point operation rounded down and once rounded up, so the printed
bounds are rigorous for the move data used.

**Exact values.** For E = 4 the leading class has three matchless universes
and its root is the positive root of 3x² - x - 1, that is
λ = (1 + √13)/6 = 0.76759187924399821... For E = 5 it is a root of an
irreducible polynomial of degree 27, 0.744668189194847591110... Both were
computed from the exact transfer matrix ([`ccc_small_exact.py`](ccc_small_exact.py),
python-flint, certified root enclosures) and lie inside the C++ bounds.

**A second implementation.** In the audit of 2026-12-20,
[`audit/audit_chain.py`](audit/audit_chain.py) and [`audit/audit_perron_block.py`](audit/audit_perron_block.py) (numpy and scipy, working
from the checked move data alone) found the same numbers of classes, the same
leading classes and the same roots to 13 digits for E = 4 to 10. They use no
directed rounding, so the rigorous bounds are still those of the table.

**What it says.** `CCC_CROSSOVER.md` reported that at E = 10 the chance of
freezing at a given big bang rises from 18% to 27% (26.8% at the 59th). The
limit of that rise is 1 - λ = 27.164%. The limit does not depend on the
starting measure: started from a random labelled multigraph on 10 points
instead, the population has the same λ and the same limiting distribution.

**Quasi-stationary distribution.** The distribution of the undecided
universes at the end of aeon k converges to the left Perron vector of Q. It is
not concentrated: at E = 10 its effective number of states (1 over the sum
of squared shares) is about 121,000, and only 17% of it sits inside the
leading class; the rest is in universes downstream of that class, on their
way to freezing.

| E | effective number of states | entropy (bits) | share inside the leading class |
|---|---|---|---|
| 4 | 10.1 | 3.67 | 5.2% |
| 5 | 12.2 | 4.51 | 15.6% |
| 6 | 161.8 | 7.96 | 68.8% |
| 7 | 1,093.8 | 10.96 | 38.5% |
| 8 | 4,363.5 | 13.60 | 12.3% |
| 9 | 27,839.7 | 16.26 | 40.0% |
| 10 | 121,076.8 | 19.25 | 16.8% |

The limit was computed by following the population for 400 big bangs (300
for the labelled start) and
then removing, by one step of mu <- (mu Q - r mu)/(λ - r), the part that
still decays like the root r of each competing class within 10% of λ (at
E = 6 and E = 9 such a class is within 1.5% of the leading one, and plain
iteration would need thousands of steps). After that, one more big bang
changes the normalized distribution by less than 1e-13 in total, and the
survival ratio equals λ to 13 digits. In the audit the left Perron vector was
obtained a second way, by a sparse linear solve instead of a long iteration;
it reproduces the three columns of the table for E = 4 to 8.

## 8. How much of the start survives a big bang

X is the starting universe (uniform over the classes), S_k the universe after
k cycles. I(X; S_k) is the number of bits about X that an observer of S_k
still has. It can only go down with k (S_k is computed from S_{k-1} alone).

| E | at the start | after 1 cycle | 2 | 3 | 5 | 10 | 20 | 40 |
|---|---|---|---|---|---|---|---|---|
| 2 | 3.459 | 1.823 | 1.823 | 1.823 | 1.823 | 1.823 | 1.823 | 1.823 |
| 3 | 5.700 | 3.495 | 2.967 | 2.695 | 2.624 | 2.606 | 2.606 | 2.606 |
| 4 | 8.209 | 5.153 | 4.285 | 3.929 | 3.522 | 3.044 | 2.945 | 2.936 |
| 5 | 10.752 | 6.548 | 5.065 | 4.099 | 3.175 | 2.762 | 2.682 | 2.676 |
| 6 | 13.433 | 8.007 | 5.910 | 4.629 | 3.445 | 2.904 | 2.781 | 2.769 |
| 7 | 16.185 | 9.524 | 6.732 | 4.990 | 3.597 | 3.072 | 2.940 | 2.928 |

Reading it:

* The first cycle keeps about 60% of the bits (9.52 of 16.19 at E = 7). The
  second keeps between 70% and 84% of what is left (E = 4 to 7), and after
  five cycles between 3.1 and 3.6 bits remain for those sizes.
* The loss does not go on for ever. Almost every universe ends frozen, and
  the frozen state it ends in still depends on where it started. In the
  limit between 2.6 and 2.95 bits survive for E = 3 to 7 (the table stops at
  40 cycles, where the values still fall by about 0.00002 per cycle). That
  limit is the mutual information between the start and the final resting state (or, for
  the few that recur, the clock and its phase).
* These are properties of the pair (order convention, starting measure).
  Under a different prior on the start the numbers change.

Exactness. The joint distributions are those of the exact chain (no
sampling); `ccc_deep.cpp` evaluates them in double precision. For E = 2, 3, 4
[`ccc_small_exact.py`](ccc_small_exact.py) recomputes them as exact rationals for twelve cycles
and the largest difference is 5e-13 bits. In the audit a second
implementation ([`audit/audit_chain.py`](audit/audit_chain.py)) reproduced the rows for E = 4, 5 and
6 to the three decimals shown.

## 9. What is already known under another name

| Here | In the literature |
|---|---|
| "every aeon ends" plus "does the order matter?" | termination and confluence of an abstract rewriting system. Newman's lemma (1942): a terminating system is confluent if and only if it is locally confluent. The splice rule terminates and is not locally confluent. |
| the eight overlaps of section 5 | critical pairs. For graphs the classical test fails: Plump (1993) showed that joinable critical pairs do not imply confluence for (hyper)graph rewriting and that confluence of terminating systems is undecidable; the sufficient condition is *strong* joinability. Five of the eight overlaps are joinable but not strongly joinable. |
| "the order does not matter" where it holds (fat paths, parallel copies) | the abelian property of chip-firing and sandpiles (Björner, Lovász and Shor 1991) and of abelian networks (Bond and Levine 2016), where the final state is independent of the order of firings. The fat-path lemma says the splice rule is abelian on fat paths and nowhere near abelian in general. |
| order dependence in a Wolfram model | failure of causal invariance (Wolfram 2020). |
| "one match chosen uniformly at random" | the embedded jump chain of a stochastic graph transformation system with one rule at unit rate (Heckel, Lajios and Menge 2006; Behr 2021), also the Gillespie simulation of rule-based models. Equal weight per match is the mass-action convention there; "every distinct successor equally likely" is not. Danos, Heindel, Honorato-Zimmer and Stucki (2014) treat such systems as Markov chains on graphs and call a graph to which no rule applies a normal form. |
| P(freeze), P(recur for ever) | absorption probabilities of a finite absorbing Markov chain (Kemeny and Snell 1960). The hitting probability is the smallest non-negative solution of the averaging equations (for instance Norris 1997, Theorem 1.3.2), which is what makes the one-sided certificates of section 6 work. |
| the tail rate λ and the limiting distribution of the undecided | quasi-stationary distributions: Darroch and Seneta (1965) for an irreducible transient set, van Doorn and Pollett (2009) and Champagnat and Villemonais (2022) for the reducible case that applies here; the bounds are the Collatz (1942) and Wielandt (1950) quotients. |
| information can only fall along the cycles | the data-processing inequality. |
| numbers of universes | OEIS A052171 (all), A136564 (by number of vertices), A050929 (four nodes). A052171 cites Novelli, Thibon and Thiéry (2004) on Hopf algebras of graphs. |
| numbers of edges without a clock | OEIS A292315. |

What I could not find under another name: the fat-path lemma and the doubling
clocks of this particular rule, and of course the numbers. That is a
statement about a handful of searches, not about the literature.

Sources. Newman: "On theories with a combinatorial definition of
equivalence", Annals of Mathematics 43 (1942). Plump: "Hypergraph
rewriting: critical pairs and undecidability of confluence", in *Term Graph
Rewriting* (Wiley 1993), and "Checking graph-transformation systems for
confluence", ECEASST (2010), https://eprints.whiterose.ac.uk/195071/ . Björner,
Lovász, Shor: European J. Combin. 12 (1991). Bond, Levine: "Abelian networks
I", https://arxiv.org/abs/1309.3445 . Heckel, Lajios, Menge: "Stochastic graph
transformation systems", Fundamenta Informaticae 74 (2006). Behr: "On
stochastic rewriting and combinatorics via rule-algebraic methods",
https://arxiv.org/abs/2102.02364 . Danos et al.: "Approximations for stochastic
graph rewriting", ICFEM 2014, https://infoscience.epfl.ch/record/210229 .
Darroch, Seneta: J. Appl. Probab. 2 (1965). van Doorn, Pollett: Markov
Process. Related Fields 15 (2009). Champagnat, Villemonais:
https://arxiv.org/abs/2201.10151 . Kemeny, Snell: *Finite Markov Chains*
(1960). Norris: *Markov Chains* (1997). Wolfram: "A class of models with the
potential to represent fundamental physics", Complex Systems 29 (2020).
Novelli, Thibon, Thiéry: "Algèbres de Hopf de graphes", C. R. Acad. Sci.
Paris 339 (2004). OEIS: https://oeis.org/A052171 ,
https://oeis.org/A136564 , https://oeis.org/A050929 , https://oeis.org/A292315 .
The papers of 1942 to 1965 were not read in the original for this note; the
two facts taken from them are proved above in the form used (sections 6
and 7).

## 10. The Penrose analogy, judged against his own conditions

What Penrose asks for, from his 2006 EPAC paper (the first written account),
with the later statements on information loss (his 2014 paper) and on the
unending sequence of aeons (Meissner and Penrose 2025). The 2006 paper says
"phase" where the later ones say "aeon"; the later word is used here
throughout:

1. **The problem is the Second Law.** The big bang has to be an extremely
   special state, with the gravitational degrees of freedom not excited: the
   Weyl curvature vanishes at the initial singularity.
2. **The remote future has no clocks.** Only massless, conformally invariant
   content is left, and such content cannot keep time, so the universe loses
   track of scale.
3. **The crossover is conformal.** The stretched remote future of one aeon is
   identified with the squashed big bang of the next. The conformal geometry
   (the light cones, nine of the ten components of the metric) passes
   through; only the scale is lost. He offers this as a proposal, not as a
   derivation.
4. **Information must be lost.** In the 2006 paper black holes evaporate in
   the end and the information paradox is only mentioned. In the 2014 account
   that evaporation is "key to the 2nd Law" and requires information loss,
   against unitarity.
5. **Something observable passes.** Gravitational radiation of one aeon
   leaves a mark on the next.
6. **Every aeon has a successor.** The remote future of each one becomes
   the big bang of the next (2006); Meissner and Penrose (2025) speak of an
   unending sequence of aeons. Nothing says that aeons repeat: Tod (2024)
   notes that no periodicity is assumed.

Against that, the splice model:

| Penrose | Splice model | Match? |
|---|---|---|
| 2. no clocks at the end of an aeon | no match at the end of an aeon: nothing can happen | loose. "No event" is not "no scale". |
| 3. the crossover keeps the conformal structure and drops the scale | the restart keeps every edge that does not point into a sink and turns the others into loops | none. The model has no geometry, and nothing marks what is kept as the analogue of light cones. |
| 3. the crossover itself loses nothing but scale | the restart is many-to-one | opposite. In the model the loss happens at the crossover (and where branches merge inside an aeon); in his scheme it happens in black holes, long before. |
| 4. information loss is needed | a locally invertible rule, yet 6.7 of 16.2 bits are gone after one cycle at E = 7 and all but about 3 after ten | **yes, this is the real point of contact**: the model shows that loss of information is compatible with a rule that is invertible step by step. It does not show that the loss is needed for anything. |
| 1. a special start, zero Weyl curvature | nothing | absent |
| 5. an imprint passes through | the surviving bits of section 8 | definable, but no physical reading is claimed |
| 6. every aeon has a successor | almost every universe freezes after about five big bangs; at E = 7, 11 and 13 (the last two checked on up to four vertices) none goes on for ever | **contradicts** |
| 6. aeons need not repeat | the only universes that go on for ever are exact clocks (one to four big bangs per lap for E <= 10) | **contradicts** |

**Verdict.** Keep the analogy as the name of one mechanism: a many-to-one
restart sitting on top of a locally invertible rule, as a toy for the
question whether information can be lost without any local irreversibility.
That is what the title of the Wolfram Community thread says, and it holds.
Do not use it as a model of conformal cyclic cosmology. It has no counterpart
for conditions 1, 3 and 5, and its typical behaviour (freezing after a few
restarts, or else ticking like a clock) is the opposite of condition 6,
which is the defining feature of his proposal. In `CCC_CROSSOVER.md` the
words "aeon" and "big bang" are harmless as defined terms; phrases that read
as cosmology ("new big bangs for ever") should be kept out of any summary,
and this table belongs next to the first use of his name.

A related published criticism is worth knowing: Eckstein (2023) argues that
the loss of degrees of freedom Penrose assumes is not compatible with the
quantum notion of entropy and proposes a unitary version of the scheme. The
splice model has nothing to say on that; it is classical and finite.

How this was read. The EPAC paper through a fetched copy of the proceedings
PDF; the 2014 paper from its abstract; *Cycles of Time* could not be opened
here, so nothing above rests on the book alone, and the page where he ties
information loss to the Second Law (Part 3) should be checked against a
printed copy before it is quoted. In the audit of 2026-12-20 each item of the
list was put to the text of the EPAC paper again as a separate question.
Items 1, 2, 3 and 5 are there, the nine of ten components of the metric
included. The word "aeon", a link between black-hole evaporation and the
Second Law, and a plain statement that the sequence never ends are not, which
is why items 4 and 6 now name the later papers (the 2014 and 2025 papers read
from their abstracts, Tod's review from an excerpt).

Sources: R. Penrose, "Before the big bang: an outrageous new perspective and
its implications for particle physics", Proc. EPAC 2006,
https://proceedings.jacow.org/e06/PAPERS/THESPA01.pdf ; R. Penrose, "On the
gravitization of quantum mechanics 2: conformal cyclic cosmology", Found.
Phys. 44 (2014) 873, https://doi.org/10.1007/s10701-013-9763-z ; M. Eckstein,
"Conformal cyclic cosmology, gravitational entropy and quantum information",
Gen. Relativ. Gravit. 55 (2023) 26, https://doi.org/10.1007/s10714-023-03070-2 ;
K. A. Meissner, R. Penrose, "The physics of conformal cyclic cosmology",
https://arxiv.org/abs/2503.24263 ; P. Tod, "Conformal methods in mathematical
cosmology", Phil. Trans. R. Soc. A 382 (2024) 20230043,
https://arxiv.org/abs/2309.08367 .

## 11. What shows it is right, other than its author

**The Lean kernel** for section 3.

**Wolfram Language, from the rule text.** [`wolfram_regenerate.wl`](wolfram_regenerate.wl) restates the rule
as two `ReplaceList` patterns, lets `ResourceFunction["MultiwaySystem"]` run
every aeon, and identifies states with `CanonicalGraph`. For E = 1 to 6 it
returns the same numbers of universes (2, 11, 52, 296, 1724, 11060), of
matchless ones (2, 10, 36, 161, 758, 4363), of frozen ones (1, 3, 7, 25, 83,
398), of matches (0, 1, 24, 296, 3024, 28790) and of aeon endings (2, 11, 54,
400, 3690, 42480) as the Python reference, and the same SHA-256 over the
per-universe lines "state | matches | frozen | restart | endings"
([`results/fingerprint_wolfram.json`](results/fingerprint_wolfram.json), [`results/fingerprint_python.json`](results/fingerprint_python.json)).

**The exact chain solved a second time, in Wolfram Language.** [`wolfram_exact.wl`](wolfram_exact.wl)
builds the chain from the rule text (pattern matcher, `CanonicalGraph`,
`VertexInComponent`) and solves it with `LinearSolve` over the rationals,
reading nothing from the Python or C++ side. For E = 2, 3, 4, 5 it returns the
same numbers of frozen, immortal and transient universes, the same mean
probability of freezing (9/11, 29/52, 34481159/41718240, and at E = 5 the
same fraction with a 41-digit denominator), the same number of distinct
probabilities (2, 2, 38, 459), and the same SHA-256 of the list of all
probabilities sorted by value ([`results/exact_python_vs_wolfram.json`](results/exact_python_vs_wolfram.json)).
E = 6 gave no result: three attempts (one on 2026-12-18, two in the audit)
each ended with a gateway error of the hosted kernel, although the 11,060
universes alone are listed there in 21 seconds. The cause was not established.

**Certificate check in Wolfram Language.** [`ccc_exact_check.wl`](ccc_exact_check.wl), 32 lines,
verifies a certificate of `ccc_exact.py` by substitution, without solving
anything. It was run in a Wolfram kernel on all five certificates, E = 2 to
6: no failures, and the same mean probabilities as the Python side
([`results/wolfram_certificate_check.json`](results/wolfram_certificate_check.json)). For E = 5 and 6 the kernel loaded the
checker and the certificates from this repository as first committed
(commit 4dba1ac):
`checkCertificate[Import["https://raw.githubusercontent.com/walkthroughwonder/discrete-jacobian/4dba1ac21ad8/deeper/certificates/E5.json", "RawJSON"]]`.

**nauty.** [`ccc_cert_check.py`](ccc_cert_check.py) and [`ccc_cert_check.cpp`](ccc_cert_check.cpp) (section 6) decide every
isomorphism with nauty and share no code with `ccc_deep.cpp`; [`ccc_labelled_check.py`](ccc_labelled_check.py) recomputes the
weights of the labelled measure from nauty's automorphism counts.

**OEIS.** Numbers of universes for E = 1 to 10: A052171. By number of
vertices for E = 2 to 6: the rows of A136564. On at most four vertices for
E = 2 to 16: A050929. Numbers of edges without a clock: A292315, whose own
comment gives the Fermat-number form proved here in Lean.

**A prediction that could have failed** (section 4): registered before the
run, held for all six values of E.

**A control rule with a known answer.** Replace the splice rule by
`{(a,a)} -> {(a,a')}`, a' a new vertex, and keep everything else. Known
answer: *a universe freezes if and only if it has no loop and every vertex
has an outgoing edge; every other universe has a big bang in every cycle for
ever; no universe depends on the order.* Proof: the matches are the loops and
no two share an edge, so an aeon has one ending, in which every loop `(a,a)`
has become an edge from a to a new vertex of its own and no loop is left. The
restart then turns into loops exactly the edges that point into vertices
without outgoing edges. If the start has a loop, or a vertex without an
outgoing edge, the ending has such an edge, the restart changes the state,
and the result has a loop again, so the same happens in every later cycle.
Otherwise the aeon is empty and the restart changes nothing. The unmodified
exact solver, with only the match function swapped
([`ccc_small_exact.py control`](ccc_small_exact.py)), returns exactly that for E = 1 to 5:
0 of 2, 1 of 11, 3 of 52, 15 of 296 and 62 of 1724 universes freeze, none is
contingent, no difference from the known answer.

**Planted bugs.** `ccc_deep.cpp` can be built wrong on purpose
(`-DPLANT_BUG=1`: parallel copies counted as one match; `2`: loops count as
outgoing edges in the restart; `3`: the second new edge of a splice written
the wrong way round). Each wrong program produces certificates that pass its
own check with 0 violations for every E from 2 to 6. Both independent
checkers reject all three, with the same numbers of failures (bug 1 cannot
show at E = 2, where no universe has two parallel matches):

| planted bug | violations found by the wrong program itself, E = 2..6 | failures found by `ccc_cert_check.py`, E = 3, 4, 5, 6 | by `ccc_cert_check.cpp` |
|---|---|---|---|
| 1: parallel copies counted once | 0, 0, 0, 0, 0 | 2, 32, 319, 2747 | 2, 32, 319, 2747 |
| 2: loops count as outgoing edges | 0, 0, 0, 0, 0 | 12, 27, 51, 84 | 12, 27, 51, 84 |
| 3: second new edge reversed | 0, 0, 0, 0, 0 | 15, 134, 964, 6694 | 15, 134, 964, 6694 |

**Simulation.** 40,000,000 random labelled multigraphs on 10 points were
followed for E = 9 and as many for E = 10 (`ccc_deep --simulate 10 40000000
--min-e 8 --labelled 10 --cycles 60`), and the numbers that froze after
exactly k big bangs were compared with the chain started from the labelled
measure. Chi-square 39.5 at E = 9 and 60.9 at E = 10, on 52 cells each; the
largest single deviation is 2.5 standard errors; still running after 60 big
bangs: 853 and 627 universes, where the chain expects 865.9 and 672.9
([`results/sim_compare.json`](results/sim_compare.json)).

**Two programs, one answer.** `ccc_deep.cpp` without `--skip-old` prints the
rows of `ccc_random_results.jsonl` again: for E = 2 to 8,
20 of 21 rows are identical character for character, and the
remaining one agrees to within 1e-15.
The numbers of immortal universes on three and on four vertices from
`ccc_small_v.cpp` equal those of the committed all-orders analysis for
E = 2 to 10.

**Audit of 2026-12-20.** Every command of section 12 was run again from a
fresh public clone, the results marked "computed" were recomputed by second
implementations, and a fresh Monte Carlo written from the rule text was
compared with the exact chain. What was found, and what was corrected in this
file, is in [`AUDIT.md`](AUDIT.md); the programs are in [`audit/`](audit/).

## 12. Reproduce

```
# Needs: Lean 4.36 (elan), g++ with OpenMP, Python 3 with numpy, pynauty and
# python-flint (pip install numpy pynauty python-flint). NAUTY below stands for
# a built nauty 2.8.8 source directory (nauty.h and nauty.a); the pynauty
# source package contains one. Run from the top of the repository.
mkdir -p CERT BUG1

# Lean (about a minute for the whole project, 20 seconds for the new files)
(cd proofs && lake build && lake env lean VerifyCrossoverAxioms.lean)

# exact chain and certificates, E <= 6 in seconds
python3 deeper/ccc_exact.py 5 deeper/certificates/E5.json
python3 deeper/ccc_exact_check.py deeper/certificates/E5.json

# everything with --deep; E <= 8 takes about 5 minutes, E = 9 and 10 about
# 35 minutes and 5 GB of memory; --cert-dir needs 3 GB of disk for E = 10
g++ -O2 -fopenmp -frounding-math -std=c++17 -o ccc_deep deeper/ccc_deep.cpp
./ccc_deep 8 --deep --cert-dir CERT --forward-labelled 8 --forward-steps 400 > deep_E2_8.jsonl
./ccc_deep 10 --min-e 9 --deep --skip-old --cert-dir CERT --forward-labelled 10 --forward-steps 400 > deep_E9_10.jsonl

# independent check of the certificates, one E per call. Python (pynauty):
# E = 8 takes 3 minutes, E = 9 about 30. C++ (nauty 2.8.8): E = 9 takes 2 to 4
# minutes, E = 10 about 30 (add "1 2" and "2 2" to split it over two processes).
python3 deeper/ccc_cert_check.py CERT 8
g++ -O2 -std=c++17 -I NAUTY -o ccc_cert_check deeper/ccc_cert_check.cpp NAUTY/nauty.a && ./ccc_cert_check CERT 10
python3 deeper/ccc_closed_classes.py CERT 2 3 4 5 6 7 8 9 10
python3 deeper/ccc_exact_small_support.py CERT 8
python3 deeper/ccc_labelled_check.py CERT 8 8 10

# small exact cases, control rule, critical pairs
python3 deeper/ccc_small_exact.py all --max-e 5 --deep deep_E2_8.jsonl
python3 deeper/ccc_critical_pairs.py

# universes on at most four vertices (the registered prediction)
g++ -O2 -std=c++17 -DV=4 -o ccc_small_v4 deeper/ccc_small_v.cpp && ./ccc_small_v4 2 16

# tests of the tests
g++ -O2 -fopenmp -frounding-math -std=c++17 -DPLANT_BUG=1 -o bug1 deeper/ccc_deep.cpp
./bug1 6 --deep --skip-old --info-max-e 0 --cert-dir BUG1 && python3 deeper/ccc_cert_check.py BUG1 5   # must fail
```

The Wolfram files run in any Wolfram Language 13 or later kernel:
`Get["deeper/wolfram_regenerate.wl"]; fingerprint[5]`,
`Get["deeper/wolfram_exact.wl"]; exactSolve[5]` and
`Get["deeper/ccc_exact_check.wl"]; checkCertificate[Import["deeper/certificates/E4.json", "RawJSON"]]`.

## 13. Limits

* Nothing beyond E = 10, by design. The conjecture of section 4 is the one
  statement here about larger E, and it is a conjecture.
* "Certified" means: exact arithmetic, verified by a checker that shares no
  code with the producer. It does not mean formally verified. The Lean kernel
  has checked the statements of section 3 and nothing about probabilities.
* The Perron bounds use directed rounding in one C++ program. For E = 4 and 5
  the exact algebraic root was computed separately and lies inside them. For
  E = 4 to 10 a second implementation agrees to 13 digits (audit of
  2026-12-20), but it is floating point without directed rounding: the only
  rigorous bounds are the C++ ones.
* The quasi-stationary distribution and the mutual information are
  floating-point results of the exact chain. The information values were
  checked against exact rationals for E <= 4 only; a second floating-point
  implementation agrees for E <= 6 (information) and E <= 8 (quasi-stationary
  distribution).
* The labelled measure is one family of alternatives to "every universe
  equally likely". Other natural ones (a fixed number of vertices, simple
  graphs only, a growth process) were not tried.
* The literature section rests on a handful of searches. The Penrose section
  rests on the EPAC paper and an abstract, not on the book.
* In Wolfram Language the substitution checker was run for E <= 6 and the
  exact chain solved from the rule text for E <= 5; the solver gave no result
  for E = 6 there.
