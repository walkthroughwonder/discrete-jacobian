/-
  DiscreteJacobian/Q5PolicySeparation.lean

  Headline Q5 Policy-Separation Theorem:
  Simultaneously certifies, inside the zero-dependency Lean 4.36.0 kernel, BOTH halves
  of the `f_min` vs. `f_max` dichotomy for ALL FIVE 1→2 D-IA frontier growers (#50–#54):
    1. Global `IsSemanticD1 r`
    2. `∃ s1 s2 W, ValidD1R1Collision r .maxSucc s1 s2 W` (genuine, unconditionally
       independent `f_max` collision witnessed by `Q5certMax44_{10,11,12}` and
       `Q5certPendmax_{5602,5603}`)
    3. `∀ s1 s2 T, IsFMinImage r s1 T → IsFMinImage r s2 T → Iso s1 s2` (global `f_min`
       injectivity across ALL finite directed multigraphs of arbitrary size `(V, E)`)
    4. `∀ s1 s2 W, ¬ ValidR1Collision r .minSucc s1 s2 W`

  Zero external dependencies (no Mathlib), zero `sorry`, zero `native_decide`,
  zero custom axioms.
-/

import DiscreteJacobian.Q5MinCoherence
import DiscreteJacobian.AllCerts

namespace DiscreteJacobian

theorem q5_min_vs_max_policy_separation :
    q5Growers5.length = 5 ∧
    ∀ entry ∈ q5Growers5,
      IsSemanticD1 entry.2 ∧
      (∃ s1 s2 W, ValidD1R1Collision entry.2 .maxSucc s1 s2 W) ∧
      (∀ s1 s2 T, IsFMinImage entry.2 s1 T → IsFMinImage entry.2 s2 T → Iso s1 s2) ∧
      (∀ s1 s2 W, ¬ ValidR1Collision entry.2 .minSucc s1 s2 W) := by
  refine ⟨rfl, ?_⟩
  intro entry hmem
  unfold q5Growers5 at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · have ⟨hs, hi, hn⟩ := grower_loop_head_fmin_globally_injective
    exact ⟨hs, ⟨_, _, _, Certs.Q5certMax4411.q5cert_max44_11_certified⟩, hi, hn⟩
  · have ⟨hs, hi, hn⟩ := grower_loop_tail_fmin_globally_injective
    exact ⟨hs, ⟨_, _, _, Certs.Q5certMax4410.q5cert_max44_10_certified⟩, hi, hn⟩
  · have ⟨hs, hi, hn⟩ := grower_double_edge_fmin_globally_injective
    exact ⟨hs, ⟨_, _, _, Certs.Q5certMax4412.q5cert_max44_12_certified⟩, hi, hn⟩
  · have ⟨hs, hi, hn⟩ := grower_pend_out_fmin_globally_injective
    exact ⟨hs, ⟨_, _, _, Certs.Q5certPendmax5603.q5cert_pendmax_56_03_certified⟩, hi, hn⟩
  · have ⟨hs, hi, hn⟩ := grower_pend_in_fmin_globally_injective
    exact ⟨hs, ⟨_, _, _, Certs.Q5certPendmax5602.q5cert_pendmax_56_02_certified⟩, hi, hn⟩

end DiscreteJacobian
