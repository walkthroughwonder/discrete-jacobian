# The Discrete Jacobian Program

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.21630926.svg)](https://doi.org/10.5281/zenodo.21630926)

Can a locally invertible rewrite rule fail to be globally injective?
**Yes.** This repository contains the explicit certificates, an
exhaustive small-scale sweep and a machine-checked Lean 4 proof. It also
answers the question that follows: which rules can be run without losing
information if the place of every update is well chosen? The answer covers
all rules with one or two edges on each side ([schedulers/](schedulers)).

Inspired by the July 2026 counterexample to the Jacobian conjecture
(local invertibility everywhere, global 3-to-1 collision), this project
asks the analogous question for Wolfram-model-style hypergraph rewriting
and answers it with the **splice collision**:

    rule   {(a,a), (b,c)}  →  {(a,b), (c,a)}     "splice a loop into an edge"

    S₁ = {(0,0),(1,2),(1,3)}  (loop ⊔ out-star)  ─┐
                                                  ├─→  the directed 4-path
    S₂ = {(0,0),(1,2),(3,2)}  (loop ⊔ in-star)   ─┘

Edge- and vertex-count preserving, every application uniquely undoable at
its comatch, unique successor up to isomorphism (no policy involved) — and
the two non-isomorphic, mutually-unreachable states evolve to the same
state. The image forgets which vertex carried the loop: **the forgotten
match is the discrete monodromy.** (Unreachability, precisely: the JSON
certificate encodes only the bounded BFS recheck — 5000 states / 8
vertices; the unconditional claim is the terminality hand argument in
PROOF_flagship.md, with terminality machine-checked in Lean.)

## Status

⚠️ **Internal research draft.** Results are machine-verified but have not
undergone external peer review. The note (NOTE_DRAFT.md) is a working
draft. AI assistance (Claude, Anthropic) throughout, disclosed.

## Key artifacts

| File | What it is |
|---|---|
| [NOTE_DRAFT.md](NOTE_DRAFT.md) | The write-up (draft) |
| [PROOF_flagship.md](PROOF_flagship.md) | Hand proof of the splice collision |
| [lean/SpliceCollision.lean](lean/SpliceCollision.lean) | Lean 4 proof, compiles against Mathlib with zero sorries |
| [schedulers/](schedulers) | December 2026: which rules can be run so that no information is lost. General theorems and the complete list for the 1501 rules with one or two edges on each side, all proved in Lean 4 without Mathlib |
| [PROOF_rigidity.md](PROOF_rigidity.md) | The "Rigidity Theorem" of July: right for a single step, but empty as a statement about rules (corrected December 2026) |
| [PROOF_two_vertices.md](PROOF_two_vertices.md) | On graphs with two vertices exactly three small rules determine the state before every step, and each of them still allows histories with different causal order. If the place of a step may be chosen, 14 more rules of the same size can be run there without merging two states. What does and does not get around the obstruction on larger graphs, and a negative answer to the Garden of Eden question for steps at one place at a time. Proved in Lean 4 without Mathlib |
| [PROOF_q5_min_coherence.md](PROOF_q5_min_coherence.md) | Question Q5 answered: for the five edge-growing rules the least-successor map f_min never sends two non-isomorphic states to the same state, at any size, while f_max does. Hand proof, and checked in Lean (`proofs/DiscreteJacobian/Q5MinCoherence.lean`) |
| [RESULTS.md](RESULTS.md) | Full findings incl. sweep statistics and stress tiers |
| [DEFINITIONS.md](DEFINITIONS.md) | The definitional framework (D1 grades, collision classes, history ambiguity) |
| [ADVERSARIAL_REVIEW.md](ADVERSARIAL_REVIEW.md) | Six attacks on our own claims, and what survived |
| [POSITIONING.md](POSITIONING.md) | Relation to Arrighi et al. (CGD, space-time reversible rewriting) |
| [CCC_NOTE.md](CCC_NOTE.md) | Exploratory note: the splice rule as a toy aeon (Penrose CCC analogy) with exact information-loss counts to E = 6 |
| [CCC_CROSSOVER.md](CCC_CROSSOVER.md) | Follow-up note: repeated aeons and new big bangs (crossover map), exact to E = 10; code in `ccc_crossover.py`, `ccc_live.py`, `ccc_fast.cpp`; independent audit in [audit/](audit); random update order in `ccc_random.cpp` and `ccc_clocks.py`; what of that is proved, certified or convention-dependent in [deeper/](deeper/DEEPER.md) |
| [phase1/](phase1) | Searcher, independent verifier (self-tested), sweep logs, 14 certificates (13 R1 + 1 deep R2; cert_flagship.json is the harvest output once duplicated as cert_9.json — counted once, duplicate removed) |

## Headline numbers (tier-stamped; "in range" claims only)

- 489 rules enumerated → 238 semantically locally-invertible survivors.
- 52 collide at (≤4 vertices, ≤3 edges); **182** at (≤4, ≤4).
  (These four numbers count entries of the rule list, which contains some
  rules more than once under different variable names. Different rules:
  312, 159, 37 and 119.)
- History ambiguity is necessary for collision in every tier tested (zero
  exceptions). *Corrected December 2026:* this does not single out safe
  rules, because every rule that changes anything is ambiguous in some
  state. The one rule that was still unambiguous at (4,4),
  `{(a,a),(b,b)} → {(a,b),(b,a)}`, is ambiguous and collides at (4,5); see
  [PROOF_rigidity.md](PROOF_rigidity.md).
- Of the 1501 rules with one or two edges on each side, 17 are injective
  whatever the places of the updates, 18 are injective if the places are
  well chosen, and 1466 merge different states under every choice (no tier:
  proved for all sizes in [schedulers/](schedulers)).
- 13 R1 certificates + 1 deep R2 (multiway) certificate, all confirmed by
  an independently-implemented verifier. (The deep R2 certificate was
  re-issued 2026-08-11: a CR11 audit found the original reducible to a
  one-step merge; the replacement is verified with explicit
  earliest-intersection deepness checks.)

## Reproduce

```
cd phase1
python test_sanity.py          # engine sanity + planted-collision round trip
python verify_independent.py cert_flagship.json
python maxsweep.py             # full 3-stage sweep (~5 min on 14 cores)
```

These commands do not overwrite the committed evidence. `maxsweep.py`,
`sweep_phase2.py`, and `search.py` write to a `.rerun` sibling when their
default output already exists, so a rerun produces
`maxsweep_log.rerun.jsonl` alongside the original for comparison. Pass
`--out PATH` to choose a destination, or `--force` to overwrite
deliberately. `phase1/maxsweep_log.jsonl` in particular is pinned by
SHA-256 from `discrete-jacobian-research`
(`scripts/audit_finite_prefix_obstruction.py`), so overwriting it breaks an
audit in the other repository.

The Lean proof builds against the pinned environment in lean/ (Lean 4 v4.33.0-rc2, Mathlib 3dd956ad — committed lake-manifest.json):
`cd lean && lake exe cache get && lake build`.

The proofs in schedulers/ need Lean 4.36.0 only and take about two minutes:
`cd schedulers/lean && lake build && lake env lean Audit.lean`.

## License

MIT (see LICENSE). To cite this work, use the Zenodo DOI:
[10.5281/zenodo.21630926](https://doi.org/10.5281/zenodo.21630926)
(all versions; v1.0.0 specifically is 10.5281/zenodo.21630927).
