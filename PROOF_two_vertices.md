# Two vertices: one past, two histories

*A rule can determine the state before every step and still leave open in
which order its steps depended on each other. This happens on graphs with
two vertices, for exactly three small rules.*

**Status.** Every statement with a Lean name is proved in Lean 4 without
Mathlib, in [schedulers/lean/Sched/August.lean](schedulers/lean/Sched/August.lean)
and [schedulers/lean/Sched/Escape.lean](schedulers/lean/Sched/Escape.lean).
Nothing here has been peer reviewed. The theorems of Sections 1 to 4 are from
August 2026. The Lean proofs on graphs, Sections 5 and 6 and this text are
from December 2026. They were produced by Claude (Anthropic) in sessions
directed by Edwin Rosero.

## Words

A **state** is a finite multiset of directed edges, up to renaming of the
vertices; loops and parallel edges are allowed. A **rule** L → R replaces a
copy of L by a copy of R; different variables stand for different vertices.
In Sections 1 to 3 every rule has the two variables 0 and 1, and both occur
on both sides. A side is then given by four numbers, those of the edges 00,
01, 10 and 11. The exchange σ of the two variables reverses this list. The
**change** of a rule is Δ = R − L.

## 1. The criterion

**Theorem** (`criterion`). For a rule with the two variables 0 and 1 on both
sides the following are equivalent.

1. For every target with at most two vertices all predecessors are the same
   state.
2. Δ = σΔ.

There is no bound on the number of edges.

*Proof.* (2 ⇒ 1) The rule keeps its vertices, so a predecessor has the same
two vertices p and q as the target T, and the step used both of them. It can
be read in two ways only, with 0, 1 at p, q or at q, p. The two predecessors
are T − Δ and T − σΔ, and these are equal.

(1 ⇒ 2) Let T consist of R, σR and one more loop at 0. If the last step made
R, the state before was S₁ = L + σR + 00. If it made σR, it was
S₂ = R + σL + 00. By (1) there is an isomorphism from S₁ to S₂. If it is the
identity, then L + σR = R + σL, that is Δ = σΔ. If it is σ, then
σL + R + 11 = R + σL + 00, which is false. ∎

## 2. Three rules

**Theorem** (`three_rules`, `in_grammar`, `three_different`, `grammar_136`).
Take the rules with three edges on each side, with both variables on both
sides, with an edge between 0 and 1 on the left, and with L ≠ R. Up to the
exchange of 0 and 1 there are 136 of them. Exactly three satisfy the
criterion:

| Rule | L | R | Δ |
|---|---|---|---|
| R₅₃ | 00 01 10 | 00 00 11 | (+1, −1, −1, +1) |
| R₇₇ | 00 01 11 | 01 01 10 | (−1, +1, +1, −1) |
| R₁₂₄ | 01 01 10 | 00 01 11 | (+1, −1, −1, +1) |

*Proof.* Δ = σΔ and |L| = |R| give Δ = (x, −x, −x, x) with x ≠ 0. If x > 0,
then L contains x copies of 01 and of 10, so x = 1, and the third edge of L
is a loop (R₅₃) or joins 0 and 1 (R₁₂₄). If x < 0, then L contains both
loops, so x = −1, and the third edge joins 0 and 1 because some edge has to
(R₇₇). In each case the two possible third edges of that kind are exchanged
by σ. ∎

## 3. Two histories

An event uses up three edges and makes three new ones. It depends on an
earlier event if it uses an edge that the earlier one has made.

**Theorem** (`two_orders`). For each of the three rules there are a start
with six edges and two complete histories of two events each that lead to the
same end. In the first history no event depends on the other. In the second
one the second event depends on the first.

*Proof.* The start is L taken twice. Each of the rules makes an edge of a
kind that it also needs: 00 for R₅₃, 01 for the other two. The second event
can take this edge from the start or from what the first event has made.
Edges of one kind are interchangeable, so the end is the same. For R₅₃ it is
4 × 00 + 2 × 11. ∎

**Theorem** (`chain_below_six`, `same_number`). With at most five edges every
event depends on the one just before it, so every history is a chain. The
number of events is determined by start and end. So six edges are needed.

*Proof.* The number of edges stays the same. After an event at most two of at
most five edges are older than this event, but the next event uses three.
Each event changes the number of loops by the same amount, +2 or −2. ∎

## 4. More than two vertices

With three vertices each of the three rules has a target with two different
predecessors (`three_vertices`). For R₅₃ the target 00 00 11 11 22 comes from
00 00 11 12 21 and from 00 01 10 11 22.

**Theorem** (`global_failure`). If a rule of any size has the same variables
on both sides and L ≠ R, then some target has two different predecessors.

This is a special case of `every_scheduler_iff` ([schedulers/](schedulers)),
which also covers rules that create or forget vertices: *all predecessors of
every target are the same state exactly if R = L + N, where N shares no
vertex with L.* Such a rule only adds a fixed separate piece, possibly none.

## 5. What gets around this, and what does not

| Change of the setting | Unique predecessors? | Lean |
|---|---|---|
| Types on the vertices, with any restriction on the types that an edge may join | No. Still only the rules R = L + N | `typed_induced` |
| Induced matches: no further edge between matched vertices | No, not even together with types | `typed_induced` |
| Rules that create or forget vertices | No, except for adding a separate piece | `every_scheduler_iff` |
| A negative condition: matched vertices have no further edge at all | Yes, for every rule | `whole_components` |
| Rules that replace the whole state | Yes, but such a rule acts on a single state | `whole_components` |
| The place of the last step is known | Yes, exactly for the rules with semantic D1; this is their definition | |
| Fewer states | Sometimes. On two vertices: the criterion of Section 1 | `criterion` |

*Idea for the first two lines.* Take two disjoint copies of the rule and
attach to every old vertex of the first copy many new vertices by single
edges, a different number for each old vertex. These edges are copies of
edges of the rule, so the types allow them, and they do not join matched
vertices, so the matches stay induced. The degrees identify the old vertices
of the first copy. If the two predecessors are isomorphic, both sides have the same edges
between old vertices, and old vertices have the same degree on both sides.

## 6. Garden of Eden

Question Q4 of [DEFINITIONS.md](DEFINITIONS.md) asks whether, for sets of
rules that are closed under reversal, "every state can be reached" is
equivalent to "no two states are merged".

**Answer for one step at a time: no** (`reaches_all`,
`merges`, `both_ways`). The three rules

    ab → ba        aa → aa aa        aa aa → aa

are closed under reversal, and each of them can be undone at a known place.
Every state with at least one edge can be reached: if it has an edge that is
not a loop, from the state with this edge turned, and if it has a loop, from
the state with this loop doubled. But the star with two
edges out of its centre and the star with two edges into its centre both
become the path with two edges. Conversely, if neither a rule nor its reverse
merges two states, the rule changes nothing.

**The same holds for infinite graphs** (`Infinite.reaches_all`,
`Infinite.merges`). A step changes only one or two edges, so the argument never
uses that the graph is finite. Put the same infinite path next to both stars:
the two infinite graphs differ in two edges only, and they are merged.

**Steps at all places at once on a graph that never changes: known.** If only
labels on the vertices change, these are cellular automata. On the Cayley graph
of a group, "every configuration can be reached" is equivalent to "no two
configurations that differ in finitely many places are merged" exactly if the
group is amenable (grids are, free groups are not). This is due to Moore and
Myhill for grids, to
[Ceccherini-Silberstein, Machì and Scarabotti](https://doi.org/10.5802/aif.1686)
for all amenable groups, and to Bartholdi for the converse
([2010](https://doi.org/10.4171/JEMS/196),
[2019](https://doi.org/10.4171/JEMS/900)). Even an automaton that merges
nothing at all can miss a configuration. OpenAI gave an example in a preprint
dated 23 September 2026 ([link](https://github.com/openai/math/blob/main/preprints/A-Counterexample-to-Kaplanskys-Direct-Finiteness-Conjecture-in-Characteristic-Two-September-23-2026/paper.pdf)),
which disproves a conjecture of Gottschalk from 1973.
[Jaikin-Zapirain](https://arxiv.org/abs/2611.08268) gives his own account of the
algebra behind it and extends it.

**Open, as far as we know:** steps at all places at once that change the graph
itself.
