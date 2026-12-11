# Discrete Jacobian Certifying Specification Schema (`v1.0.0`)

This repository implements a **3-layer certifying architecture**:

```text
specifications/     Single formal specification of rewrite rules, policies, and sweep bounds
       │
       ▼
implementations/    Untrusted high-speed Rust engine (`dj_sweeper`, zero external crates)
       │            - Exhaustive canonical graph sweeps & bounded-BFS reachability
       │            - Emits explicit finite witnesses (matches, bijections, policy bounds)
       ▼
proofs/             Zero-dependency Lean 4.36.0 kernel verifier (entire Trusted Computing Base)
                    - Pure Lean 4 multiset/DPO rewrite semantics + invariants + branch-and-bound
                    - Certifies every witness directly via kernel `decide`
                    - Audited by `VerifyAxioms.lean` (0 sorry, 0 native_decide, 0 custom axioms)
```

## Trust Boundary Advantage

Unlike trusted-compiler code generation (where the compiler translating a spec into both C and Lean must itself be trusted not to introduce divergence), **`dj_sweeper` is completely outside the Trusted Computing Base**:

- Every theorem in `proofs/DiscreteJacobian/Certs/*.lean` is proved solely from the pure Lean 4 definitions in `Semantics.lean`, `Canonical.lean`, and `Witness.lean`.
- A bug in `dj_sweeper` can never produce a false Lean theorem; Lean's kernel rejects any invalid witness.
- No `native_decide` (`Lean.ofReduceBool`) is used anywhere.

## Rule Sweep Specification Format (`specifications/examples/*.spec.json`)

```json
{
  "name": "splice_5_4",
  "rule": [[["v0", "v0"], ["v1", "v2"]], [["v0", "v1"], ["v2", "v0"]]],
  "policy": "min-successor",
  "num_verts": 5,
  "num_edges": 4,
  "allow_multigraph": false,
  "bfs_max_states": 2000,
  "bfs_max_verts": 7
}
```

## Certified Theorem Predicates (`proofs/DiscreteJacobian/Witness.lean`)

1. **`ValidD1R1Collision r pol s1 s2 W`**:
   - `IsSyntacticD1 r` (`vars(LHS) ⊆ vars(RHS)`)
   - `¬ Iso s1 s2` (non-isomorphic predecessors, via `degProfile` / `wl1Profile`)
   - `IsCanonical W` (global minimum across all total bijections `ℕ → ℕ`, via image-first branch-and-bound)
   - `StepIso r s1 W ∧ StepIso r s2 W` (explicit witnessed rewrite steps)
   - `∀ t, StepIso r s1 t → PolicyBound pol W t` and `∀ t, StepIso r s2 t → PolicyBound pol W t` (universal policy optimality across ALL legal matches of `r`, via `stepIso_mem_allConcreteSuccessors`)
2. **`ValidR2DeepMerge r k1 k2 seed1 seed2 W`**:
   - `IsSyntacticD1 r`, `2 ≤ k1 ∧ 2 ≤ k2`, `¬ Iso seed1 seed2`
   - `MultiStepIso r k1 seed1 W ∧ MultiStepIso r k2 seed2 W`
   - **CR11 Deepness**: `∀ t1 t2, StepIso r seed1 t1 → StepIso r seed2 t2 → ¬ Iso t1 t2`
