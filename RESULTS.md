# RESULTS — Discrete Jacobian Program (first findings, 2026-07-26)

## Headline (internal claim, pre-external-review)

**Fully census-preserving (edge- AND vertex-preserving), semantically
locally-invertible rewrite rules exist whose one-step evolution is
non-injective on isomorphism classes — with policy-independent collisions
between unconditionally mutually-unreachable states.** The D3-strict
rigidity hypothesis is FALSE: 18 of 105 fully census-preserving semantic-D1
rules collide, 12 of those collisions are also policy-independent, and the
phenomenon does not even require loops-to-fresh-vertices (loop-free pure
rewiring examples exist, e.g. cert_d3strict.json).

## THE flagship (cert_flagship.json) — maximal strength on every axis

Rule (**splice**): `{(a,a), (b,c)} → {(a,b), (c,a)}` — "splice the loop at
a into the edge b→c, giving c→a→b." Census-preserving on both counts, no
fresh vertices, semantic-D1.

    S1 = {(0,0), (1,2), (1,3)}   loop ⊔ out-star     ─┐
                                                      ├─→  P₄ (directed path)
    S2 = {(0,0), (1,2), (3,2)}   loop ⊔ in-star      ─┘

All four concrete applications (two per state) yield directed 4-paths —
unique successor up to iso, so the collision is POLICY-INDEPENDENT. S1 ≇ S2
(out-degree invariant). Successors contain no loop, so they are terminal:
mutual unreachability is UNCONDITIONAL (hand argument, no BFS bounds).
Full proof: PROOF_flagship.md. Lean formalization: lean/SpliceCollision.lean
(theorem `splice_collision` + `succ_S1_terminal`) — **compiles with zero
sorries against Mathlib (verified 2026-07-26)**: the collision, the
non-isomorphism, the successor-uniqueness-up-to-iso, and terminality are
all machine-checked.

The mechanism, sharpened: the P₄ image does not remember WHICH interior
vertex was the spliced loop. Two distinct (state, match) histories produce
isomorphic results; the forgotten match is the discrete monodromy.

## Secondary example (cert_0)

Rule (count-preserving, semantic-D1):

    {(a,a), (a,b)}  →  {(a,b), (c,c)}      (c fresh)

"A loop anchored at a vertex with an outgoing edge detaches and re-anchors
at a fresh vertex."

Colliding states (canonical, mutually unreachable, non-isomorphic):

    S  =  {(0,0), (0,1), (1,2)}     loop at the START of a 2-path
    S' =  {(0,0), (0,1), (2,0)}     loop at the MIDDLE of a 2-path

Both have exactly one applicable match, and both evolve to the same state:

    F(S) = F(S') = {(0,0), (1,2), (2,3)}    (2-path + isolated loop)

## The mechanism: anchor-forgetting

Locally the application is fully invertible: the reverse rule applied at the
comatch uniquely restores the loop to its anchor. Globally the information
"which vertex of the path carried the loop" is destroyed, because the loop —
the only marker distinguishing the anchor — moves to an *anonymous fresh
vertex*. The comatch knows the anchor; the state does not. This is exactly
the discrete form of the program's slogan (the successor forgets the match =
monodromy), realized by fresh-vertex anonymity rather than branched covering.

Structural notes:

- In the images, the rule can never fire again (the loop sits on an isolated
  vertex, which has no outgoing edge), so each colliding state's forward set
  is exactly {image}: mutual unreachability holds *unconditionally* here, not
  just within BFS bounds. (Hand argument; should be written out formally.)
- The rule is edge-count-preserving (2 → 2) — the nearest discrete analogue
  of constant Jacobian available in our census sense. It is not
  vertex-count-preserving (+1 fresh, −0; the old anchor keeps its edge).

## Sweep statistics (all bounds explicit; "in range" claims only)

- 489 enumerated rules (classes A, B, B+) → 238 semantic-D1 non-identity
  survivors → **52 rules with genuine R1 collisions** at (≤4 vertices,
  ≤3 edges); 86 INDEPENDENT pairs (corrected 2026-10-30 from 77: the log truncates each rule to 6 pair records), 32 from count-preserving rules.
- 1,041 of 1,770 two-rule systems collide (largest: 12 independent pairs).
- 87 of 226 systems show R2 multiway merges of mutually-unreachable seeds.
  [Notes 2026-12-25. (1) The two samples were not chosen on purpose. The
  script takes `survivors[:60]` for the pairs, and until 2026-08-07 the order
  of that list depended on the timing of the run. With today's fixed order
  1,026 of the 1,770 pairs collide. (2) The 226 systems come from a slice:
  `[: 40 - len(r2_targets)]` was meant to stop at 40 systems, but with 52
  colliding rules it reads `[:-12]` and leaves out the last twelve. The same
  test on all 238 survivors gives **92 systems with merges** (60 of the 159
  different rules). The cap of 300 states per seed was never reached.
  (3) Class B+ is described as "exactly 1 fresh var". The enumeration also
  contains 75 rules (18 survivors) that create two or three vertices. All
  counts above are for the rules as enumerated.]
- Rules failing semantic D1 while passing syntactic D1 exist (chain-step:
  12 violating probe states) — the semantic gate is doing real work.

## Verification trail

- Searcher and verifier are separate implementations; the verifier REJECTED
  all 12 certificates on first run — caused by a double-relabeling bug in
  the *verifier's* canonical form, found and fixed (with new unit tests)
  on 2026-07-26. After the fix: 12/12 CONFIRMED, planted regression intact.
  Lesson recorded: a passing round-trip test can pass by coincidence; the
  verifier needs self-tests too.
- Certificate inventory (CR11 audit, 2026-08-11): cert_flagship.json is
  the harvest output cert_9.json promoted verbatim (byte-identical), so
  the flagship was never a separate certificate. The redundant cert_9.json
  file was removed; the on-disk cert_*.json inventory (14 files) now
  matches the stated count of 14 distinct certificates = 13 R1 + 1 deep
  R2. (A harvest.py rerun recreates cert_9.json.)

## Caveats before any external claim

1. **Definition-relative.** "Locally invertible" = semantic D1 (result-side
   uniqueness at the comatch). A skeptic may argue the rule "moves" content
   and D1 should forbid fresh-vertex re-anchoring; the write-up must defend
   the definition (or present the result as: HERE is the exact definitional
   boundary where discrete local-global rigidity fails).
2. ~~Reading obligations outstanding~~ BOTH DISCHARGED: arXiv:2510.03296
   via POSITIONING.md (novelty gate passed, N3), and the Natural
   Computing 2020 CGD paper via CGD_BOUNDARY_NOTE.md (2026-08-03; the
   frozen line confirmed — local invertibility unasked in their
   framework, no GoE statement for dynamic topology exists there).
3. ~~Vertex count is not preserved~~ RESOLVED: D3-strict collisions exist
   (18 rules), including loop-free pure rewiring and policy-independent
   instances. The "anonymity needs fresh room" hypothesis is refuted; the
   splice flagship shows anonymity can hide in graph symmetry itself.
4. All sweeps bounded; the splice and cert_0 flagships lift their bounds by
   hand (terminal successors); other certificates remain bounds-relative.

## Next steps

- ~~N1: hand proof~~ DONE: PROOF_flagship.md (splice), plus Lean
  formalization lean/SpliceCollision.lean (compiling as of this writing).
- ~~N2: D3-strict sweep~~ DONE via log query: phenomenon survives, 18/105.
- ~~N3~~ DONE (POSITIONING.md): novelty gate PASSED. Arrighi–Costes–Maignan's
  sufficient conditions rest on context-preservation + DAG assumptions that
  exclude splice-type rules — our certificates are sharpness witnesses for
  their hypotheses ("drop context-preservation and reversibility MUST fail,
  even census-preservingly"). CGD line assumes global reversibility and
  derives local structure — our converse. Garden-of-Eden for dynamic
  topology confirmed unclaimed in both. Residual: skim CGD journal PDF
  definitions before submission.
- ~~N4~~ DONE — **CORRECTED 2026-08-11 (CR11 audit)**: of 123 R2 merge
  examples, **100 share a one-step successor** (multiway merge at depth 1)
  and only **23 have no one-step meeting point** (deep-merge candidates).
  The originally published 55/68 split compared min-policy images only
  (f_min equality), which inflates "genuinely deeper": differing min-images
  do not rule out a shared one-step successor. The sound test is
  successor-set intersection (analysis_n4n5.py, fixed and rerun).
  The first deep-merge exemplar (2026-07-27, the "unsplice" rule) was
  itself refuted by the audit — its two certificate paths passed through
  the SAME depth-1 state, a one-step R1 collision certified as deep, and
  the old nine-check replay never tested earliest intersection. It is
  withdrawn and replaced: cert_deep_r2.json now certifies the rule
  {(a,b)} → {(a,a),(b,a)}, two mutually-unreachable seeds reaching a
  common witness in 2 steps each with exact one-step successor sets
  disjoint; independently replayed, eleven checks (two new deepness
  checks included), CONFIRMED.
- Conjecture stress (2026-07-27): tiers (5,3) and (4,4) — ZERO violations
  of the weak form. At (4,4) collisions explode 52 → 182/238 and exactly
  one rule stays unambiguous ({(a,a),(b,b)} → {(a,b),(b,a)}, rigid; its RHS
  symmetry acts trivially on histories) [corrected 2026-12-23: in range
  only; at (4,5) it is ambiguous and collides, `schedulers/code/fusecert_4_5.json`]. BUT the 55 (4,4)-ambiguous-rigid
  holdouts ALL survive (5,4) (333 states; splice positive-control shows 23
  collision images there) — so the strong dichotomy is demoted to an open
  question and the refined target is *independent ambiguity*.
- ~~N5~~ DONE, and it produced the program's main conjecture. Define a rule
  to have **history ambiguity** if some image admits a reverse-match at a
  support other than the comatch yielding a predecessor not isomorphic to
  the original. Empirically, across all 238 semantic-D1 survivors at
  (≤4v, ≤3e):

      history ambiguity is NECESSARY for collision:
      52/52 colliding rules are ambiguous; 0 false negatives;
      all 56 unambiguous rules are rigid.

  (It is not sufficient: 130 ambiguous rules are rigid in range — e.g.
  doubled-edge LHS rules whose ambiguity is a benign multiset automorphism.)

  **RIGIDITY THEOREM (2026-07-27, formerly the Main Conjecture).** A
  semantically locally-invertible rule with no history ambiguity has
  injective one-step evolution on isomorphism classes — under every policy,
  and for the successor relation itself. Elementary five-line proof
  (PROOF_rigidity.md): transport the DPO undo of one application along the
  isomorphism of results and case-split on whether its support hits the
  other comatch — semantic D1 closes one case, unambiguity the other. The
  perfect empirical necessity record was a theorem in disguise.
  **[Corrected 2026-12-23: this holds for a single step. As a statement
  about rules it is empty, since every rule that changes anything is
  history-ambiguous in some state; see PROOF_rigidity.md and the section
  of 2026-12-23 below.]** Track B's
  remaining central problem is the CONVERSE (dichotomy): does independent
  ambiguity force eventual collision?

## 2026-08-03 — Witness-level dichotomy analysis (D-IA); the converse resolved at relation level, open at policy level

Full treatment: WITNESS_ANALYSIS.md; definitions: DEFINITIONS.md
addendum; code/data: phase1/independent_ambiguity.py, ia_*.jsonl.

- **Negative result (the replay obstruction).** The tempting converse
  argument "ambiguity ⟹ relation-level non-injectivity via DPO undo" is
  FALSE for vertex-creating rules: replaying the alternative predecessor
  forward freshens vars(R)\vars(L), so it need not reach the shared
  image at all (*phantom witnesses*: 774 of the holdouts' 3320 pairs,
  4591 of the colliders' 13817). Replay is automatic iff no fresh
  variables are needed (Proposition A).
- **Hypothesis surfaced.** PROOF_rigidity's "one of them yields S₁" step
  needs syntactic D1 (vars(L) ⊆ vars(R)) — satisfied by the entire gated
  class, so nothing retracts; now explicit as remark 6.
- **The relation-level dichotomy is CLOSED** (Proposition B): for the
  gated class, replayable witnesses correspond exactly to one-step
  relation-merges, preserving causal class; D-IA (a replayable AND
  causally independent witness) ⟺ an INDEPENDENT one-step merge.
- **Machine-check of Prop B: 182/182 colliders have D-IA** (forced by
  the proposition; zero exceptions, zero errors).
- **The 55 ambiguous-but-rigid holdouts partition exhaustively** into
  three rigidity mechanisms: 25 orbit-rewind only, 18 all-phantom, and
  **12 policy-shielded D-IA rules** — 274 certified independent
  relation-merges, 0 realized by min-successor in range, none excusable
  by census bounds. Colliders shield 4191 of their 8590 D-IA pairs too,
  but always leak at least one.
- **Q5 (answered since, see below).** Does policy shielding persist
  at all tiers for the 12 frontier rules (a policy-rigidity theorem), or
  break eventually (a collision)? The two heaviest frontier rules are
  the edge-growers {(a,b)} → {(a,b),(b,c)} and {(a,b)} → {(a,b),(c,a)}.
  **Answer: both happen.** The seven 2→2 rules break: they collide under
  f_min at (5,5) (2026-08-03, [Q5_NOTES.md](Q5_NOTES.md)). For the five
  edge-growers shielding persists at every size: f_min is injective on
  isomorphism classes of finite directed multigraphs (2026-12-17,
  [PROOF_q5_min_coherence.md](PROOF_q5_min_coherence.md), checked in Lean).

All claims (4,4)-probe-tier, reachability bounds as in the sweep;
propositions exact and unbounded.

## 2026-12-23: Which rules can be run without losing information

Everything is in [schedulers/](schedulers): statements in its README,
proofs in Lean 4.36.0 without Mathlib, programs, certificates.

- **The question.** A *scheduler* chooses one successor for every state to
  which the rule applies, isomorphic ones for isomorphic states. f_min and
  f_max are two examples. A scheduler is *reversible* if the resulting map
  is injective on isomorphism classes. Q5 asked for collisions of f_min;
  now the question is which rules have a reversible scheduler at all.
- **General theorems.** All schedulers are reversible exactly if
  R = L + N, where N shares no vertex with L. If L is connected, a rule
  with a reversible scheduler forgets no vertex, loses no edges and has
  infinite runs, and if L without its loops has no symmetry, it adds edges
  or changes nothing. If L is not connected, a rule can lose edges in every
  step and have a reversible scheduler nevertheless. For the splice rule,
  about E^(4/3) states with E edges have the same state as their only
  successor, and every further step adds to the loss.
- **Feed the largest.** A rule that only adds an edge at an old vertex and
  does not interfere with itself has a reversible scheduler: always act
  where most copies of that edge are already present. It also has a
  reversible scheduler under which every run uses each of its places
  infinitely often. The rule {(a,b)} → {(a,c),(d,b)} has reversible
  schedulers too, but none that is fair in this sense.
- **Complete list.** Of the 1501 rules with one or two edges on each side,
  17 are reversible under every scheduler, 18 under some, 1466 under none.
- **Three edges on the right** (computed, not proved). Of the 13,034 rules
  with one or two edges on the left and three on the right, 548 have no
  certificate up to seven edges: 276 of 877 with one edge on the left, 272
  of 12,157 with two.
- **The July theorem.** `rigidity_step` proves it for a single step;
  `rigidity_rules` shows that its hypotheses hold at every state only for
  rules with equal sides. See the correction in PROOF_rigidity.md.
- **Agreement with the sweeps** (`schedulers/code/july_sweep.py`). The 489
  entries of the July list are 312 different rules, because some occur
  under several names; the 238 survivors are 159, the 52 and 182 colliding
  ones 37 and 119. No rule that is reversible under every scheduler
  collides. Three rules collide under f_min although another scheduler is
  reversible: {(a,b)} → {(a,c),(b,a)}, {(a,b)} → {(b,a),(c,b)} and
  {(a,b)} → {(a,c),(c,b)}. The five edge-growers of Q5 are among the 18
  rules. 34 different rules show no collision at (4,4) but have no
  reversible scheduler: 20 of them fail with five edges, and 14 fail
  earlier by merging two states that can reach each other, which the July
  searcher leaves out on purpose (orbit artifacts).
- **Two notions of local invertibility.** The July gate (semantic D1) also
  counts readings of a result that no step can have produced, because an
  old vertex plays the part of a created one. The new list of 248 locally
  invertible rules counts only real steps. All 159 survivors are among the
  248; 46 rules of the July list are locally invertible in the new sense
  but were stopped by the gate.

## 2026-12-28: Rules with symmetries

Details in [schedulers/SYMMETRY.md](schedulers/SYMMETRY.md).

- **Theorem** (Lean, `Mirror.grow_or_same`). Let L be connected. If L has no
  symmetry apart from its loops, or no source leaf, or no sink leaf, then a
  rule L → R with a reversible scheduler adds edges or changes nothing. Until
  now only the first case was known. A leaf is a vertex that belongs to one
  edge only; the edge leaves a source leaf and enters a sink leaf.
- **Small rules** (computed by two separate programs, not proved in Lean).
  The same is true without any assumption on symmetry and leaves if L has at
  most seven edges and no loops, or at most six edges with loops.
- **Larger rules.** Two theorems by hand settle most of the other rules for
  every size: 144,779 of the 155,244 with six edges, a symmetry and leaves of
  both kinds, without loops. A proof for all of them is missing.
  *Added on 30 December:* a stronger counting theorem, also by hand, raises
  this to 152,058. The question itself is still open.
- For the 1501 rules with one or two edges on each side the general theorems
  now explain 1252 of the 1466 failures (before: 1250), and 945 of the 958
  with a connected left side. The other 13 replace one edge by two.
