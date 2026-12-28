# Two vertices: one past, two histories

*A rule can determine the state before every step and still leave open in
which order its steps depended on each other. This happens on graphs with
two vertices, for exactly three small rules.*

**Status.** Every statement with a Lean name is proved in Lean 4 without
Mathlib, in the files August.lean, Escape.lean, Infinite.lean and
TwoVertices.lean of [schedulers/lean/Sched](schedulers/lean/Sched).
Nothing here has been peer reviewed. The theorems of Sections 1 to 4 are from
August 2026. The Lean proofs on graphs, Sections 5 to 7 and this text are
from December 2026. They were produced by Claude (Anthropic) in sessions
directed by Edwin Rosero.

## Words

A **state** is a finite multiset of directed edges, up to renaming of the
vertices; loops and parallel edges are allowed. A **rule** L → R replaces a
copy of L by a copy of R; different variables stand for different vertices.
In Sections 1 to 3 and 7 every rule has the two variables 0 and 1, and both
occur on both sides. A side is then given by four numbers, those of the edges 00,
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

## 7. If the place may be chosen

Section 1 asks which rules never merge two states, wherever they act. A state
on two vertices often has two possible moves, and then a good choice can
help. A **scheduler** picks one result for every state that can move. It is
**good on two vertices** if two different states with at most two vertices
that can move never get the same result. The Lean names in this section begin
with `TwoVertices.`

Write ℓ for the four numbers of L, and Δ = R − L as before.

**Theorem** (`some_iff`, `balanced_iff`). A rule with the two variables 0 and
1 on both sides has a scheduler that is good on two vertices if and only if

    (Δ00 − Δ11)(ℓ00 − ℓ11) ≥ 0   and   (Δ01 − Δ10)(ℓ01 − ℓ10) ≥ 0.

In words: if L has fewer loops at one vertex than at the other, then Δ is not
larger there. The same holds for the edges 01 and 10.

*Proof that this is enough* (`heavier_good`). Put α = Δ00 − Δ11 and
β = Δ01 − Δ10. A move puts 0 and 1 on the two vertices of the state, so there
are at most two moves. If the state has the numbers u when it is read in this
way, let the weight of the move be α(u00 − u11) + β(u01 − u10). The other
move has the opposite weight. *The scheduler takes the heavier move if both
are possible.*

Suppose that two states make the moves u and v and get the same result. Then
v + Δ is u + Δ or σ(u + Δ). In the first case v = u, and the two states are
the same. In the second case v = σu − δ with δ = Δ − σΔ = (α, β, −β, −α). We
show that then both states had both moves. For u this means u11 ≥ ℓ00 and
u00 ≥ ℓ11, and the same for 01 and 10. If α > 0, then ℓ00 ≥ ℓ11 by the
condition, so u11 = v00 + α ≥ ℓ00 and u00 ≥ ℓ00 ≥ ℓ11. If α = 0, then
u11 = v00 ≥ ℓ00 and u00 = v11 ≥ ℓ11. If α < 0, exchange 0 and 1. The numbers
at 01 and 10 follow in the same way from β, and v is treated like u. So both
moves have at least the weight 0. But the weight of v is −2(α² + β²) minus the
weight of u. Hence α = β = 0 and v = σu, which is the same state as u. ∎

*Proof that this is needed* (`balanced_of_good`). Suppose that ℓ00 < ℓ11 and
α > 0. If ℓ00 > ℓ11 and α < 0, exchange 0 and 1. For the second product use
the edges 01 and 10 in place of the loops. Let n = ℓ11 − ℓ00 and take the
states G(0), …, G(2n) with

    G(k) = (ℓ00 + (2n − k)α,  b − kβ,  b + kβ,  ℓ00 + kα)

and a large number b. Call the move with 0 at the first vertex straight and
the other one crossed.

- Every G(k) can move, because one vertex has at least ℓ00 + nα ≥ ℓ11 loops
  and the other one at least ℓ00.
- The crossed move of G(k) and the straight move of G(k + 1) have the same
  result, because G(k + 1) = G(k) − δ.
- G(k) and G(k + 1) are different states, because 2n − k − 1 is never k.
- G(0) has no straight move and G(2n) has no crossed move, because one vertex
  has only ℓ00 < ℓ11 loops.

A good scheduler has to take the crossed move of G(0). So it cannot take the
straight move of G(1) and has to take the crossed one, and so on up to G(2n),
which has none. ∎

**The 136 rules** (`every_iff`, `numbers`, `the_17`). Every scheduler is good
on two vertices exactly if Δ = σΔ, which is the criterion of Section 1. So of
the 136 rules of Section 2, 3 are good under every scheduler, 14 more under
some scheduler, and 119 under none. The 17 good rules have the same three left
sides as the rules of Section 2:

| L | R, every scheduler | R, some scheduler |
|---|---|---|
| 00 01 10 | 00 00 11 | 00 00 01, 00 00 10, 00 01 01, 00 10 10 |
| 00 01 11 | 01 01 10 | 00 00 01, 00 01 01, 01 01 01, 01 01 11, 01 11 11 |
| 01 01 10 | 00 01 11 | 00 00 01, 00 01 01, 01 01 01, 01 01 11, 01 11 11 |

This is special to two vertices. If graphs with more vertices are allowed,
none of the 136 rules has a scheduler that never merges two states. That is
computed, not proved in Lean
([verify_three.py](schedulers/code/three/verify_three.py)).

**The July theorem on two vertices** (`july_iff`). The theorem in
[PROOF_rigidity.md](PROOF_rigidity.md) needs a rule that is semantically D1
and history-unambiguous. On graphs of all sizes this holds for every step only
if the rule changes nothing. For the steps on two vertices it holds exactly if
Δ = σΔ. So there the theorem has examples that change something, and among the
136 rules these are the three rules of Section 2.

*Proof.* If the hypotheses hold for every step, the July theorem gives (1) of
Section 1, and so Δ = σΔ. Conversely, every way to read R in the target of a
step is a step that ends there, and by Section 1 it comes from the same
state. ∎
