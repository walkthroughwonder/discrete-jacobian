/-
  DiscreteJacobian/Crossover/Match.lean

  One splice as a single match event on a labelled state, with no isomorphism
  reduction: which two edges are consumed, which two are produced, and what
  that does to every edge count. Conversely, any loop together with a
  non-loop edge that avoids the loop's vertex is a match.
-/
import DiscreteJacobian.Crossover.Termination

namespace DiscreteJacobian.Crossover

open DiscreteJacobian

/-- A splice consumes a loop `(x, x)` and an edge `(y, z)` with `x, y, z` pairwise
    distinct, and produces `(x, y)` and `(z, x)`. Every other edge is kept. -/
theorem concreteStep_event {s t : State} (h : ConcreteStep splice s t) :
    ∃ x y z : Nat, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x, x) ∈ s ∧ (y, z) ∈ s ∧
      (∀ e ∈ t, e ∈ s ∨ e = (x, y) ∨ e = (z, x)) ∧
      (∀ e : Edge, t.count e + [(x, x), (y, z)].count e = s.count e + [(x, y), (z, x)].count e) := by
  rcases h with ⟨used, bind, hlen, hnd, hlt, hmatch, hinj, _, hmeq⟩
  obtain ⟨h01, h02, h12⟩ := bind_distinct hinj
  have hsplit := concreteStep_lhs_split hlen hnd hlt hmatch
  have hl : splice.lhs.map (mapEdge bind) = [(bind 0, bind 0), (bind 1, bind 2)] := rfl
  have hr : splice.rhs.map (mapEdge bind) = [(bind 0, bind 1), (bind 2, bind 0)] := rfl
  rw [hl] at hsplit
  rw [hr] at hmeq
  refine ⟨bind 0, bind 1, bind 2, h01, h02, h12, ?_, ?_, ?_, ?_⟩
  · exact hsplit.subset (by simp)
  · exact hsplit.subset (by simp)
  · intro e he
    have he' : e ∈ removeIndices s used ++ [(bind 0, bind 1), (bind 2, bind 0)] :=
      (multisetEq_mem hmeq e).mpr he
    rcases List.mem_append.mp he' with h1 | h1
    · exact Or.inl (hsplit.subset (List.mem_append_left _ h1))
    · simp at h1
      rcases h1 with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
  · intro e
    have h1 := hsplit.count_eq e
    have h2 := hmeq e
    rw [List.count_append] at h1 h2
    omega

/-- Any loop and any non-loop edge avoiding the loop's vertex form a match. -/
theorem concreteStep_of_match {s : State} {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : (x, x) ∈ s) (h2 : (y, z) ∈ s) : ∃ t, ConcreteStep splice s t := by
  obtain ⟨i0, hi0lt, hi0⟩ := List.getElem_of_mem h1
  obtain ⟨i1, hi1lt, hi1⟩ := List.getElem_of_mem h2
  have hne : i0 ≠ i1 := by
    intro heq
    subst heq
    rw [hi0] at hi1
    have := (Prod.mk.inj hi1).1
    have := (Prod.mk.inj hi1).2
    omega
  let bind : Nat → Nat := fun v => if v = 0 then x else if v = 1 then y else z
  refine ⟨removeIndices s [i0, i1] ++ splice.rhs.map (mapEdge bind), [i0, i1], bind, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hne]
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · exact hi0lt
    · exact hi1lt
  · intro k idx pat hk hp
    match k with
    | 0 =>
      simp at hk
      simp [splice] at hp
      subst hk; subst hp
      simp [List.getElem?_eq_getElem hi0lt, hi0, mapEdge, bind]
    | 1 =>
      simp at hk
      simp [splice] at hp
      subst hk; subst hp
      simp [List.getElem?_eq_getElem hi1lt, hi1, mapEdge, bind]
    | k + 2 => simp at hk
  · rw [splice_allVars]
    intro u hu v hv huv
    simp at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [bind] at huv <;> first | rfl | omega
  · rw [splice_freshVars]
    intro v hv
    simp at hv
  · exact multisetEq_refl _

end DiscreteJacobian.Crossover
