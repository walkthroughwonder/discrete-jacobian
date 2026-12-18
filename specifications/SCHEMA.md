# Discrete Jacobian Certifying Specification Schema (`v1.1.0`)

This repository implements a **3-layer certifying architecture**:

```text
specifications/     Single formal specification of rewrite rules, policies, and sweep bounds
       │
       ▼
implementations/    Untrusted high-speed Rust engine (`dj_sweeper`, zero external crates)
       │            - Exhaustive canonical graph sweeps & bounded-BFS reachability
       │            - Semantic D1 sweep checks & full CR11 R2 verification
       │            - Emits explicit finite witnesses (matches, bijections, policy bounds,
       │              and unconditional independence proofs)
       ▼
proofs/             Zero-dependency Lean 4.36.0 kernel verifier (entire Trusted Computing Base)
                    - Pure Lean 4 multiset/DPO rewrite semantics + invariants + branch-and-bound
                    - Certifies global Semantic D1, D3 census preservation, policy optimality,
                      AND unconditional infinite-depth independence on ALL 50 cert modules
                    - Globally closes all 26 unbroken non-IA holdouts (`GlobalRigidity.lean`)
                      and proves global Q5 Min-Coherence & `f_min`/`f_max` policy separation
                      for all 5 growers (`Q5MinCoherence.lean`, `Q5PolicySeparation.lean`)
                    - Audited uncached via `lake env lean VerifyAxioms.lean` against strict
                      allowlist ⊆ {propext, Classical.choice, Quot.sound} + escape-hatch scan
```

## Trust Boundary Advantage

Unlike trusted-compiler code generation (where the compiler translating a spec into both C and Lean must itself be trusted not to introduce divergence), **`dj_sweeper` is completely outside the Trusted Computing Base**:

- Every theorem in `proofs/DiscreteJacobian/Certs/*.lean`, `GlobalRigidity.lean`, `Q5MinCoherence.lean`, and `Q5PolicySeparation.lean` is proved solely from the pure Lean 4 definitions in `Semantics.lean`, `Canonical.lean`, and `Witness.lean`.
- A bug in `dj_sweeper` can never produce a false Lean theorem; Lean's kernel rejects any invalid witness.
- No `native_decide` (`Lean.ofReduceBool`), no `sorry`, and no custom axioms are used anywhere.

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

## Certified Theorem Predicates (`proofs/DiscreteJacobian/Witness.lean` & `GlobalRigidity.lean`)

1. **`ValidR1Collision r pol s1 s2 W`**:
   - `¬ Iso s1 s2` (non-isomorphic predecessors, via `degProfile` / `wl1Profile`)
   - **`UnconditionallyIndependent r s1 s2`**: `∀ k ≥ 1, ¬ MultiStepIso r k s1 s2 ∧ ¬ MultiStepIso r k s2 s1` (unconditional infinite-depth mutual unreachability, via strict vertex growth, strict edge growth, terminal 1-step successors, or closed forward-cone invariants — zero BFS truncation!)
   - `IsCanonical W` (global minimum across all total bijections `ℕ → ℕ`, via image-first branch-and-bound)
   - `StepIso r s1 W ∧ StepIso r s2 W` (explicit witnessed rewrite steps)
   - `∀ t, StepIso r s1 t → PolicyBound pol W t` and `∀ t, StepIso r s2 t → PolicyBound pol W t` (universal policy optimality across ALL legal matches of `r`, via `stepIso_mem_allConcreteSuccessors`)
2. **`ValidD1R1Collision r pol s1 s2 W`**:
   - **`IsSemanticD1 r`**: Syntactic D1 (`vars(LHS) ⊆ vars(RHS)`) **AND** global result-side uniqueness across ALL finite states `s` (every reverse match supported on the exact comatch region recovers a predecessor isomorphic to `s`, proved by `checkGloballySemanticD1_sound`)
   - `ValidR1Collision r pol s1 s2 W`
3. **`ValidD3R1Collision r pol s1 s2 W`**:
   - **`IsD3Strict r`**: `IsSyntacticD1 r ∧ r.lhs.length = r.rhs.length ∧ ruleFreshVars r = []` (proved by `d3Strict_preserves_counts` to preserve BOTH `|E|` and `|V|` on every step)
   - `ValidD1R1Collision r pol s1 s2 W`
4. **`ValidR2DeepMerge r k1 k2 seed1 seed2 W`** (Full CR11 Specification):
   - `IsSemanticD1 r`, `2 ≤ k1 ∧ 2 ≤ k2`, `¬ Iso seed1 seed2`
   - `UnconditionallyIndependent r seed1 seed2` (which also entails `¬ StepIso r seed1 seed2 ∧ ¬ StepIso r seed2 seed1`)
   - `MultiStepIso r k1 seed1 W ∧ MultiStepIso r k2 seed2 W`
   - **Full Cumulative Cross-Depth CR11 Disjointness**: `∀ d1 d2, d1 < max k1 k2 → d2 < max k1 k2 → ∀ a b, MultiStepIso r d1 seed1 a → MultiStepIso r d2 seed2 b → ¬ Iso a b`
5. **Global Rigidity & Q5 Min-Coherence Closure (`proofs/DiscreteJacobian/GlobalRigidity.lean`, `Q5MinCoherence.lean`, `Q5PolicySeparation.lean`)**:
   - `all_25_orbit_replay_holdouts_globally_no_independent_collision`: proves globally across ALL finite multigraphs `(V, E)` that all 25 `orbit|replay` holdout rules (14 distinct) have local return order 2 or 3, so every colliding pair is mutually reachable in `k ∈ {2, 3}` steps and can NEVER be independent.
   - `holdout_49_globally_injective`: proves globally across ALL finite multigraphs `(V, E)` that `#49` (`{(0,1)} → {(0,1),(2,2)}`) satisfies `StepIso r49 s1 W ∧ StepIso r49 s2 W → Iso s1 s2`.
   - `q5_all_five_growers_fmin_globally_injective` + `q5_growers_fmin_nonvacuous`: proves the **Q5 Min-Coherence of Growth** conjecture for ALL FIVE `1→2` growers (`#50`–`#54`: `loop_head`, `loop_tail`, `double_edge`, `pend_out`, `pend_in`) globally across ALL finite multigraphs `(V, E)`: `IsFMinImage r s1 T → IsFMinImage r s2 T → Iso s1 s2` and `∀ s1 s2 W, ¬ ValidR1Collision r .minSucc s1 s2 W`.
   - `q5_min_vs_max_policy_separation`: certifies BOTH halves simultaneously for all five growers (`∃` unconditionally independent `f_max` collision AND `∀` global `f_min` injectivity).
