# The Rigidity Theorem (formerly the weak-form conjecture)

*2026-07-27. The "conjecture" turns out to be a theorem with an elementary
proof — the definitions, once forced into their final shape by the Phase 1–2
experiments, contain it.*

**Correction, 2026-12-23.** The theorem below is right, and it is now
proved in Lean 4 (`rigidity_step` in
[schedulers/lean/Sched/July.lean](schedulers/lean/Sched/July.lean)).
But the consequence for rules that was drawn from it is empty: *the
hypotheses hold at every state only if the two sides of the rule are
equal.* Every rule that changes anything is history-ambiguous in some
state. So the theorem explains why the sweeps never found a collision
without ambiguity, but it does not describe a class of safe rules. The
proof is in the last section, together with a collision of the one rule
that had looked like an example.

**Theorem.** Let ρ be a rewrite rule that is semantically D1 and
history-unambiguous at a state S₁ (for a given application). If a state S₂
admits an application of ρ whose result is isomorphic to the result of that
application of S₁, then S₂ ≅ S₁.

Consequently, for rules satisfying the hypotheses at every state: the
one-step successor relation is injective up to isomorphism — no policy
collisions (under any updating policy), no INDEPENDENT pairs, no DOWNSTREAM
pairs, and no one-step R2 merges of distinct states. *[2026-12-23: correct,
but only rules with equal sides satisfy the hypotheses at every state.]*

**Proof.** Let a₁ : S₁ → T₁ be the given application with comatch region c₁,
and a₂ : S₂ → T₂ an application with comatch c₂, with an isomorphism
φ : T₂ → T₁.

By the DPO undo fact (verified in `core.undo_at_comatch_ok` for every rule),
the reverse rule ρ⁻¹ has a match in T₂ supported on c₂ whose application
yields S₂ exactly. Matching and application commute with isomorphisms, so
ρ⁻¹ has a match in T₁ supported on φ(c₂) whose result is isomorphic to S₂.

Compare supports inside T₁:

- **If φ(c₂) = c₁** (same edge-instance set): semantic D1 at a₁ says all
  reverse-matches supported exactly on c₁ yield one predecessor, and DPO
  says one of them yields S₁. Hence S₂ ≅ S₁.
- **If φ(c₂) ≠ c₁**: history-unambiguity at a₁ says every reverse-match
  supported on a region other than c₁ yields a predecessor isomorphic to
  S₁. Hence S₂ ≅ S₁. ∎

**Remarks.**

1. The hypothesis is *local*: unambiguity is only needed at the specific
   application whose result is shared. The global statement follows by
   quantifying.
2. This explains the perfect empirical record (zero unambiguous colliders
   across 238 rules × four tiers): it could not have been otherwise. The
   experiments were rediscovering a theorem.
3. The empirical labels "unambiguous" are probe-bounded approximations of
   the theorem's hypothesis; a rule labeled unambiguous in range might be
   ambiguous at larger states. *[2026-12-23: each of them is.]* The theorem
   itself is exact and unbounded.
4. *(Superseded 2026-08-03 — see WITNESS_ANALYSIS.md.)* The converse is
   now CLOSED at the successor-relation level: for the studied class,
   a replayable witness with non-isomorphic predecessor is literally a
   one-step relation-merge, and conversely (Proposition B). The naive
   converse fails for a different reason than first suspected — witness
   replay can be blocked by fresh-vertex re-binding (the "phantom
   witness" obstruction, Proposition A's complement). What remains open
   is the POLICY dichotomy: does independent ambiguity (D-IA) force a
   min-successor collision of mutually unreachable states at some tier?
5. The proof is two case-splits over an exhaustive support comparison; a
   Lean formalization is plausible once matching/application are formalized
   generically (a bigger infrastructure lift than the concrete splice
   proof, but well-defined). *[Done 2026-12-23.]*
6. **Hypothesis made explicit (2026-08-03).** The step "DPO says one of
   them yields S₁" uses that some *fresh* reverse-match supported on the
   comatch recovers the source — true when vars(L) ⊆ vars(R) (syntactic
   D1), because then the reverse rule freshens no variable and the
   retained-binding undo is realized by a fresh match. For rules outside
   syntactic D1 the step can fail (the reverse of the replay obstruction
   in WITNESS_ANALYSIS.md §2). Every rule in the swept class passes the
   syntactic-D1 gate before semantic D1 is tested, so nothing claimed is
   affected; the theorem statement should be read with "semantically D1"
   meaning the gated combination (syntactic + semantic), as implemented.

**Status.** Proved in Lean 4 without Mathlib (2026-12-23), together with
everything in the next section. Not externally reviewed.

## What the theorem says about rules (2026-12-23)

**Proposition.** Let ρ : L → R be a rule with vars(L) ⊆ vars(R). If ρ is
semantically D1 and history-unambiguous at every state, then R = L. (Lean:
`rigidity_rules`.)

*Proof.* **Step 1: R = L + N, where N shares no vertex with L.** By the
theorem, two states with isomorphic successors are isomorphic. Let
x₁, …, x_k be the variables of L and B = |L| + |R| + 1. Take two disjoint
copies L¹, R¹ and L², R² of the rule, and let M consist of i·B loops at the
first copy x_i¹ of x_i, for each i. The states M + L¹ + R² and M + R¹ + L²
have the common successor M + R¹ + R², so there is an isomorphism between
them. It fixes every x_i¹, since in both states this is the only vertex
with at least i·B and at most i·B + |L| + |R| loops. Comparing the edges
between these vertices shows that L and R have the same edges between
variables of L. Comparing the degrees of the x_i¹ shows that the remaining
edges of R, which form N, contain no variable of L.

**Step 2: N is empty.** Suppose that N has a vertex v. Let N′ be a second
copy of N, let v′ be the copy of v, and let P consist of B loops at v′. In
the state S = L + N′ + P the rule can act on L and add N as a separate
piece. The result S + N can also be read as if N′ were the new piece. This
reading suggests the predecessor L + N + P. In both states v′ is the only
vertex with at least B loops. In L + N + P it has exactly these B loops and
no other edge, but in S it has at least one more edge. So the two states
are not isomorphic, and ρ is ambiguous at S. ∎

If only those readings count that a step can really have produced (the
piece that is read as new must not be attached to anything), step 2 falls
away, and the rules that are left are exactly the rules R = L + N. These
are also the rules for which every updating policy is injective (result 1
in [schedulers/](schedulers)).

**The last candidate.** At (≤4 vertices, ≤4 edges) one rule of the sweep
was still unambiguous, {(a,a),(b,b)} → {(a,b),(b,a)}. With one more edge it
is ambiguous, and it collides:

    S₁ = {(0,0),(0,1),(1,0),(2,2),(3,2)}   ─┐
                                            ├─→  {(0,1),(0,2),(1,0),(2,0),(3,1)}
    S₂ = {(0,0),(0,1),(1,0),(2,1),(3,3)}   ─┘

In S₂ the vertex 3 carries a loop and no other edge. S₁ has no such vertex,
so S₁ ≇ S₂. Each state has exactly two loops, so there is only one result.
The result has no loop, so it is terminal, and neither state can be reached
from the other. The collision is independent, and it does not depend on the
policy. Certificate: `schedulers/code/fusecert_4_5.json`, confirmed by
`phase1/verify_independent.py`; Lean: `fuse_collision`.

**What can be said about rules instead.** Whether a rule merges states
depends on the places at which it is applied. [schedulers/](schedulers)
asks for which rules the places can be chosen so that no two states are
merged, gives general theorems, and answers the question for all 1501 rules
with one or two edges on each side.

**On two vertices** the theorem has examples. If only graphs with at most two
vertices are allowed, the hypotheses hold at every state for exactly three of
the 136 rules in [PROOF_two_vertices.md](PROOF_two_vertices.md) (Section 7
there; Lean: `TwoVertices.july_iff`).
