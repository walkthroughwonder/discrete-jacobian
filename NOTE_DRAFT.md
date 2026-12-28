# Locally invertible graph rewriting need not be globally injective:
# explicit certificates and a machine-checked splice collision

*Draft v1, 2026-07-27; Section 5 corrected 2026-12-23. Author: Edwin Rosero (walkthroughwonder), with
AI assistance (Claude, Anthropic) disclosed throughout. Status: public
working draft — not peer reviewed; comments and corrections welcome via
repository issues.*

## Abstract

A polynomial map with everywhere-invertible differential can fail to be
globally injective: the July 2026 counterexample to the Jacobian conjecture
realizes this with a generically 3-to-1 map ℂ³ → ℂ³. We study the discrete
analogue for hypergraph rewriting. We define a semantic notion of local
invertibility for double-pushout-style rewrite rules (every application is
uniquely undoable from its result and comatch region) and exhibit explicit,
minimal certificates that it does not imply injectivity of the induced
evolution on isomorphism classes — even for rules preserving both edge and
vertex counts, and even when every state involved has a unique successor up
to isomorphism, so that no updating-policy choice is involved. The flagship
"splice" collision (one rule, two 3-edge states) is formalized in Lean 4
and checked against Mathlib with no unproven obligations. An exhaustive
sweep of 489 small rules identifies *history ambiguity*, the existence of
a reverse-match at a support other than the comatch yielding a different
predecessor, as necessary for collision, first empirically (zero
exceptions across all tiers) and then by an elementary theorem about
single steps. The theorem does not single out safe rules, because every
rule that changes anything is history-ambiguous in some state. What can be
said about rules depends on the places at which they are applied: of the
1501 rules with one or two edges on each side, 17 have injective evolution
under every choice of the places, 18 under some choice, and 1466 under
none. We position
the results as sharpness witnesses for the sufficient reversibility
conditions of Arrighi, Costes and Maignan, and state the Moore–Myhill
question for dynamic topology, which appears to be open.

## 1. Introduction

[Motivation: Jacobian counterexample (Alpöge 2026); the mechanism is a
branched cover — local invertibility everywhere, global branch collision.
Question: does the analogous local-to-global inference hold for graph
rewriting? For cellular automata on fixed geometry, partitioned/block
constructions show locally-permutation structure forces global bijectivity;
for *dynamic* topology the question appears unexamined.]

Contributions, calibrated (the mathematics is elementary once seen; the
value is in locating the boundary precisely):

- **C1.** A definitional framework separating three grades of local
  invertibility (syntactic D1, semantic D1, context-preservation), with
  witnesses that each gate does real work.
- **C2.** Minimal explicit counterexamples: semantically locally-invertible,
  census-preserving rules whose evolution on isomorphism classes merges
  non-isomorphic, mutually-unreachable states. The flagship is
  machine-checked in Lean 4 / Mathlib (zero sorries), including
  policy-independence and unconditional unreachability via terminality.
- **C3.** Exhaustive small-scale empirics (489 rules; 238 semantic-D1
  survivors) with a two-implementation verification pipeline, identifying
  history ambiguity as empirically necessary for collision.
- **C4.** The dynamic-topology Garden-of-Eden question, with positioning
  against the causal-graph-dynamics and space-time-reversible-rewriting
  literature.
- **C5.** (December 2026) For all rules with one or two edges on each side,
  the answer to the question whether the places of the updates can be
  chosen so that the evolution is injective, with general theorems behind
  it, all proved in Lean 4 ([schedulers/](schedulers)).

## 2. Definitions

[States: finite multisets of ordered edges over anonymous vertices,
considered up to isomorphism — the standard semantics for Wolfram-model
rewriting and consistent with CGD's "pointed graphs modulo." Named-graph
nuance stated explicitly per review item A2: on named graphs the successor
is not even single-valued; uniqueness and the collision both live at the
isomorphism level.]

**Rules and application** (DPO-style, injective matching). [Standard.]

**Syntactic D1**: vars(L) ⊆ vars(R) — no matched vertex forgotten.
**Semantic D1**: additionally, every reverse-match supported exactly on the
comatch region yields the same predecessor. [Chain-step witness shows the
gap between the two.] We note plainly: this is *our* definition of local
invertibility; Arrighi-style context-preservation is strictly stronger and
excludes the rules below — that exclusion is the subject of §6.

**Collision classes**: policy-independent vs policy-relative;
INDEPENDENT (mutually unreachable) vs DOWNSTREAM; orbit-artifact guard.
[Definitions as in the program's DEFINITIONS.md, tightened.]

**History ambiguity**: a rule is history-ambiguous if some application's
result admits a reverse-match at a support different from the comatch whose
predecessor is not isomorphic to the source.

## 3. The splice collision (main example)

Rule: {(a,a),(b,c)} → {(a,b),(c,a)}, a,b,c distinct. Edge- and
vertex-preserving; semantic D1.

States S₁ = {(0,0),(1,2),(1,3)}, S₂ = {(0,0),(1,2),(3,2)}.

**Theorem.** S₁ ≇ S₂; each has successors, all four applications yield
directed 4-paths (one isomorphism class); successors are terminal, hence
S₁, S₂ are mutually unreachable unconditionally. Evolution on isomorphism
classes is therefore well-defined at S₁, S₂ and not injective.

[Proof: PROOF_flagship.md, three steps, no computation needed. Lean 4
formalization: SpliceCollision.lean — theorems splice_collision,
S1_not_iso_S2, succ_S1_iso_P4, succ_S2_iso_P4, succ_S1_terminal; compiles
against Mathlib with zero sorries.]

Mechanism: the P₄ image does not remember which interior vertex was the
spliced loop. The forgotten comatch is the discrete monodromy — the exact
analogue of the forgotten branch in the ℂ³ counterexample.

## 4. Exhaustive small-scale sweep

[Methodology: rule classes A/B/B+; two D1 gates; orbit-artifact and
downstream classification; independent verifier sharing no code with the
searcher. Methods footnote per review item A6: the verifier initially
rejected all certificates due to a bug in the *verifier's* canonical form;
the disagreement between implementations is what surfaced it; verifier
self-tests added; full pipeline and logs published for third-party re-run.]

Numbers (all tier-stamped, "in range" only):
- 489 rules → 238 semantic-D1 non-identity survivors.
- Tier (≤4v, ≤3e): 52 rules collide (86 INDEPENDENT pairs, corrected 2026-10-30 from 77; 32 from
  edge-count-preserving rules; 12 rules fully census-preserving AND
  policy-independent). 13 certificates machine-verified.
- Tier (≤5v, ≤3e): same 52 colliders; zero unambiguous colliders.
- Tier (≤4v, ≤4e): collisions explode to 182/238 with one extra edge of
  probe room; still zero unambiguous colliders. Only one rule remains
  history-unambiguous at this tier — {(a,a),(b,b)} → {(a,b),(b,a)}, "fuse
  two loops into a 2-cycle" — and it is rigid, as the conjecture requires.
  Its unambiguity has a structural explanation: its RHS symmetry (a ↔ b)
  acts trivially on the predecessor, so distinct reverse-readings agree.
  [Corrected 2026-12-23: this is true in range only. At (≤4v, ≤5e) the rule
  is ambiguous, and it collides: `schedulers/code/fusecert_4_5.json`. The symmetry
  explains why the two readings at the same place agree, not why there
  should be no readings elsewhere.]
- R2 (multiway): 87/226 systems show merges of mutually-unreachable seeds
  (92 of all 238; the first run left out twelve by mistake, see RESULTS.md);
  of 123 examples, 100 share a one-step successor and 23 have no one-step
  meeting point (deep-merge candidates). [Corrected 2026-08-11: an earlier
  draft said 55/68 from a min-policy-image comparison, which inflated the
  deep count; the sound test is one-step successor-set intersection.] One
  deep merge is certified and independently replayed (cert_deep_r2.json,
  re-issued 2026-08-11: the rule {(a,b)} → {(a,a),(b,a)}, two seeds two
  steps each to a common witness, exact one-step successor sets disjoint;
  eleven-check verification including earliest-intersection deepness. The
  first exemplar, the "unsplice" rule of 2026-07-27, was withdrawn after
  an audit showed its futures met after one step.)

## 5. History ambiguity: a theorem about steps, not about rules

[Rewritten 2026-12-23. The July version drew a conclusion about rules that
is empty; see the correction in PROOF_rigidity.md.]

Empirics: history ambiguity is necessary for collision in every tier tested
(zero false negatives across 238 rules × 4 tiers); it is not sufficient
(ambiguous-but-rigid rules persist through tier (5,4)).

**Theorem (one step).** Let S₁ → T be an application of a rule that is
semantically locally invertible and history-unambiguous at this
application. If a state S₂ has a successor isomorphic to T, then S₂ ≅ S₁.

*Proof sketch* (full proof: PROOF_rigidity.md): suppose two applications
have isomorphic results. Transport the DPO undo of the second application
along the isomorphism into the first result, and compare its support with
the first comatch: if equal, semantic D1 forces the predecessors to agree;
if different, history-unambiguity forces the same. Either way the sources
are isomorphic. The empirical record (zero unambiguous colliders) is
thereby explained rather than merely observed. Lean 4: `rigidity_step`.

**No consequence for rules.** The hypotheses hold at every state only for
rules whose two sides are equal (proof in PROOF_rigidity.md, Lean 4:
`rigidity_rules`). So there is no class of history-unambiguous rules to
which the theorem could be applied, and the sweeps could only find rules
that are unambiguous *in range*. The successor relation itself is injective
exactly for the rules R = L + N that add a fixed separate piece N.

**Does ambiguity force collision?** One extra edge of probe room converts
most rules that did not collide into colliders (52 → 182 of 238 from tier
(4,3) to (4,4)), yet the 55 rules that remain at (4,4) all survive the
richer (5,4) tier (333 states; positive control: the splice shows 23
collision images there). [Answered since. On the level of the successor
relation, an ambiguity that can be replayed is the same as a merge
(WITNESS_ANALYSIS.md, 2026-08-03). Under a fixed policy it does not force
a collision: five edge-growing rules stay injective under f_min at every
size (PROOF_q5_min_coherence.md, 2026-12-17).]

**What can be said about rules.** Let a *scheduler* choose one successor
for every state to which the rule applies, isomorphic ones for isomorphic
states. The results of [schedulers/](schedulers), all proved in Lean 4:
all schedulers of a rule are injective on isomorphism classes exactly if
R = L + N as above. If L is connected and some scheduler is injective,
then the rule forgets no vertex, loses no edges and has infinite runs. If
the rule only adds an edge at an old vertex and does not interfere with
itself, then the scheduler that always acts where most copies of that edge
are already present is injective, and there is another injective scheduler
under which every run uses each of its places infinitely often. Of the 1501
rules with one or two edges on each side, 17 are injective under every
scheduler, 18 under some, and 1466 under none.

## 6. Positioning and the open question

[Per POSITIONING.md: Arrighi–Costes–Maignan give sufficient local
conditions (context-preservation + operator injectivity) for space-time
reversibility; the splice violates context-preservation; our certificates
show the failure is genuine, not an artifact of proof technique — i.e.
sharpness witnesses. Arrighi–Martiel–Perdrix impose global bijectivity
(their Def. 7) and derive structure; their intro explicitly cites the
pre-injectivity/surjectivity (Garden-of-Eden) literature for fixed Cayley
graphs and pivots to bijectivity-assumed questions.]

**Open question (Garden of Eden for dynamic topology).** For a suitable
class of rewriting systems closed under reversal (D2), is surjectivity of
the evolution equivalent to pre-injectivity? To our knowledge no result of
this type exists for rewriting that modifies its own underlying geometry.
[Added December 2026: for one update at a time the answer is no, on finite and
on infinite graphs, see PROOF_two_vertices.md, Section 6. Open, as far as we
know, for updates at all places at once that change the graph.]

## 7. Limitations

Definition-relative (A1); bounded sweeps with tier-stamped claims only
(A5); isomorphism-level semantics with the named-graph nuance (A2);
elementary mechanism, calibrated claims (A4); multi-step (R2) monodromy
certified end-to-end for a single exemplar only (cert_deep_r2.json,
re-issued 2026-08-11 after an audit refuted the first exemplar; the
certified pair comes from fresh seed enumeration under a logged rule,
not from the logged examples), with all 23 logged deep-merge
candidates unaudited at that depth.

## Reproducibility

[Repo: code (searcher, independent verifier with self-tests), 13 + 1
certificates, sweep logs for every tier, Lean proof, and this document's
full provenance. All experiments single-machine, minutes-scale.]
