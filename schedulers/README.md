# Reversible schedulers

*Which rewrite rules can be run without losing information?*

Turning one edge around, `ab -> ba`, can be undone if one knows which edge
was turned. The state does not say so: the star with two edges out of its
centre and the star with two edges into its centre both become the path
with two edges, whichever edge is turned. This folder asks for which rules
nothing has to be remembered, provided that the place of every update is
well chosen.

**Status.** All theorems below are proved in Lean 4 without Mathlib. They
have not been peer reviewed. The proofs, the programs and the text were
produced by Claude (Anthropic) in sessions directed by Edwin Rosero.

## Words

* A **state** is a finite multiset of directed edges, up to isomorphism.
  Loops and parallel edges are allowed; a vertex exists only as an end of an
  edge.
* A **rule** `L -> R` replaces a copy of L by a copy of R. `aa bc -> ab ca`
  is the splice rule of this repository. Different letters stand for
  different vertices. Letters that occur only in R are **created**, letters
  that occur only in L are **forgotten**.
* A **scheduler** for a rule chooses one successor for every state to which
  the rule applies, isomorphic ones for isomorphic states. The policies
  f_min and f_max of this repository are two examples.
* A scheduler is **reversible** if it never sends two different states to
  the same state. Then every run can be traced back from its last state
  alone.

## Results

1. **All schedulers** of a rule are reversible exactly if R = L + N, where N
   shares no vertex with L: the rule leaves L alone and adds a fixed
   separate piece, possibly none.
   Types on the vertices and induced matches do not change this. It is
   different if a rule may act only where the matched vertices have no other
   edge: then no rule merges two states (`Sched/Escape.lean`).
2. **Forgetting and symmetry.** A rule with connected L that forgets a
   vertex has no reversible scheduler. Neither has a rule without loops in
   L that forgets nothing and makes its place more symmetric than it was:
   the automorphisms of R induce more permutations of the old vertices than
   L has automorphisms.
3. **Rules that run down.** If L is connected and every run halts, there is
   no reversible scheduler. The same holds for any L if the rule creates no
   vertex and loses loops or loses other edges. So a rule with connected L
   and a reversible scheduler loses no edges and has infinite runs. This is
   false for some rules with an L that is not connected:
   `aa aa aa aa aa bc -> bc bd dx da da` loses an edge in every step, all
   its runs halt, and it has a reversible scheduler.
4. **Rules that go round.** A leaf is a vertex that belongs to one edge
   only. It is a source leaf if the edge leaves it and a sink leaf if the
   edge enters it. Let L be connected. If L has no symmetry apart from its
   loops, or no source leaf, or no sink leaf, a rule with a reversible
   scheduler adds edges or changes nothing. What remains are the rules in
   which L has a symmetry and leaves of both kinds. No exception is known,
   see [SYMMETRY.md](SYMMETRY.md).
5. **Forced merging.** Under the splice rule, k²(k² − 1) different states
   with k³ + k² edges have the same state as their only successor. So every
   scheduler merges about E^(4/3) states with E edges into one. The loss
   adds up: for every n there are about E^(4n/3)/n! states with E edges from
   which every run reaches the same state after n steps.
6. **Feed the largest.** A rule that only adds an edge at an old vertex, and
   whose copies do not get in each other's way, has a reversible scheduler:
   always act where most copies of that edge are already present. Five more
   rules have reversible schedulers of a similar kind.
7. **Fair schedulers.** After its first step the scheduler of result 6 acts
   at the same place forever. This is not the price of reversibility: every
   rule of result 6 that only adds an edge also has a reversible scheduler
   under which every run uses each of its places infinitely often. But it
   can be. The rule `ab -> ac db`, which cuts an edge, has reversible
   schedulers, and under each of them some run never cuts one of its edges.
8. **The complete list.** Up to the names of the vertices there are 1501
   rules with one or two edges on each side. 17 are reversible under every
   scheduler, 18 under some but not all, and 1466 under none.

The 17 rules are the 13 rules `L -> L` and `aa -> aa bb`, `aa -> aa bc`,
`ab -> ab cc`, `ab -> ab cd`. The 18 rules are

    aa -> aa aa   aa -> aa ab   aa -> aa ba   aa -> ab bb   aa -> ba bb
    ab -> ab aa   ab -> ab bb   ab -> ab ab   ab -> ab ac   ab -> ab cb
    ab -> ab bc   ab -> ab ca   ab -> ac cb   ab -> ac db   ab -> ac ba
    ab -> ba bc   ab -> ba ca   ab -> ba cb

The 1466 certificates are small. Most of them consist of two states with the
same only successor. One pair of rules is deceptive: `aa bb -> aa ab` and its
reversal pass every test up to seven edges and fail at eight.

The exact statements are in [lean/README.md](lean/README.md), and
`lean/audit.txt` shows them as Lean prints them.

**Computed, not proved.** For the 13,034 rules with one or two edges on the
left and three on the right the search for certificates went up to seven
edges. It found none for 276 of the 877 rules with one edge on the left and
for 272 of the 12,157 rules with two.

Result 4 holds without the assumption on symmetry and leaves if L has at
most seven edges and no loops, or at most six edges with loops. Two separate
programs agree on each of these rules. The lists and the programs are in
[code/symmetric](code/symmetric).

## Relation to the July theorem and the sweeps

The "Rigidity Theorem" of July says that a rule which is locally invertible
and shows no history ambiguity merges no states. It is right, and proved
here (`rigidity_step`), but no rule that changes anything satisfies its
hypotheses in every state (`rigidity_rules`). Result 1 is what remains true
for rules; results 2 to 8 say what happens beyond it. See
[PROOF_rigidity.md](../PROOF_rigidity.md).

`code/july_sweep.py` compares the July sweeps with the complete list, rule by
rule. They agree. See the section of 2026-12-23 in
[RESULTS.md](../RESULTS.md).

## Contents

| Folder | |
|---|---|
| [SYMMETRY.md](SYMMETRY.md) | result 4 for left sides with symmetries: the proof in words, further theorems by hand, and what the programs say about small rules |
| [lean/](lean) | the proofs: `lake build` (about two minutes), then `lake env lean Audit.lean` |
| [code/](code) | the programs that found the certificates and computed the numbers, with their output |
