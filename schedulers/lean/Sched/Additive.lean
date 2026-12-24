/-
  Sched/Additive.lean -- tools for rules `L ⟹ L + e` that add one edge: matches, steps, renamings.
-/
import Sched.Cancel
namespace Sched

/-! ### general tools -/

theorem exists_max {P : Nat → Prop} (h : ∃ n, P n) (B : Nat) (hB : ∀ n, P n → n ≤ B) :
    ∃ n, P n ∧ ∀ n', P n' → n' ≤ n := by
  classical
  induction B with
  | zero =>
    obtain ⟨n, hn⟩ := h
    exact ⟨n, hn, fun n' hn' => by have := hB n' hn'; omega⟩
  | succ B ih =>
    by_cases hs : P (B + 1)
    · exact ⟨B + 1, hs, hB⟩
    · exact ih (fun n hn => by
        have h1 := hB n hn
        have h2 : n ≠ B + 1 := fun h => hs (h ▸ hn)
        omega)

/-- An injective match of the left-hand side extends to a step. -/
theorem step_of_match {r : Rule} {G C : Graph} {m : Nat → Nat} (hm : InjOn m (V r.lhs))
    (hG : G.Perm (C ++ r.lhs.map (ren m))) :
    ∃ m', (∀ x, V r.lhs x → m' x = m x) ∧ StepAt r G (C ++ r.rhs.map (ren m')) C m' := by
  classical
  let m' : Nat → Nat := fun x => if V r.lhs x then m x else top G + x
  have h1 : ∀ x, V r.lhs x → m' x = m x := fun x hx => by simp only [m', ite_eq_left hx]
  have h2 : ∀ x, ¬ V r.lhs x → m' x = top G + x := fun x hx => by simp only [m', ite_eq_right hx]
  have hV : ∀ x, V r.lhs x → V G (m x) := fun x hx => (V_perm hG).2 (V_append.2 (Or.inr (V_map.2 ⟨x, hx, rfl⟩)))
  refine ⟨m', h1, ?_, ?_, ?_, List.Perm.refl _⟩
  · intro x y _ _ hxy
    by_cases hx : V r.lhs x <;> by_cases hy : V r.lhs y
    · rw [h1 x hx, h1 y hy] at hxy; exact hm x y hx hy hxy
    · rw [h1 x hx, h2 y hy] at hxy; have := lt_top (hV x hx); omega
    · rw [h2 x hx, h1 y hy] at hxy; have := lt_top (hV y hy); omega
    · rw [h2 x hx, h2 y hy] at hxy; omega
  · intro x hx hv
    rw [h2 x hx.2] at hv; have := lt_top hv; omega
  · rw [map_ren_congr h1]; exact hG

/-- Carry a step along a renaming that is injective on the result and on the source. -/
theorem StepAt.rename {r : Rule} {G H C : Graph} {m φ : Nat → Nat} (h : StepAt r G H C m)
    (hsub : ∀ v, V G v → V H v) (hφ : InjOn φ (V H)) :
    StepAt r (G.map (ren φ)) (H.map (ren φ)) (C.map (ren φ)) (fun x => φ (m x)) := by
  have hvar : ∀ x, r.var x → V H (m x) := by
    rintro x (hx | hx)
    · exact hsub _ ((V_perm h.src).2 (V_append.2 (Or.inr (V_map.2 ⟨x, hx, rfl⟩))))
    · exact (V_perm h.tgt).2 (V_append.2 (Or.inr (V_map.2 ⟨x, hx, rfl⟩)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    exact h.inj x y hx hy (hφ _ _ (hvar x hx) (hvar y hy) hxy)
  · intro x hx hv
    obtain ⟨v, hv, hvx⟩ := V_map.1 hv
    exact h.new x hx ((hφ _ _ (hsub v hv) (hvar x (Or.inr hx.1)) hvx) ▸ hv)
  · have := h.src.map (ren φ); rwa [List.map_append, map_ren_ren] at this
  · have := h.tgt.map (ren φ); rwa [List.map_append, map_ren_ren] at this

theorem StepAt.tgt_perm {r : Rule} {G H H' C : Graph} {m : Nat → Nat} (h : StepAt r G H C m) (hp : H.Perm H') :
    StepAt r G H' C m := ⟨h.inj, h.new, h.src, hp.symm.trans h.tgt⟩

theorem iso_map {G : Graph} {φ : Nat → Nat} (h : InjOn φ (V G)) : Iso G (G.map (ren φ)) :=
  ⟨φ, h, List.Perm.refl _⟩

/-- Two graphs that differ from the same graph by a leaf at the same vertex are isomorphic. -/
theorem leaf_swap {G1 G2 H : Graph} {v w1 w2 : Nat} (h1 : H.Perm (G1 ++ [(v, w1)])) (h2 : H.Perm (G2 ++ [(v, w2)]))
    (n1 : ¬ V G1 w1) (n2 : ¬ V G2 w2) : Iso G1 G2 := by
  by_cases hw : w1 = w2
  · subst hw
    exact Iso.of_perm ((List.perm_append_right_iff _).1 (h1.symm.trans h2))
  · have m2 : (v, w2) ∈ G1 := by
      have : (v, w2) ∈ G1 ++ [(v, w1)] := h1.mem_iff.1 (h2.mem_iff.2 (by simp))
      rcases List.mem_append.1 this with h | h
      · exact h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h; exact absurd h.2.symm hw
    have p1 := List.perm_cons_erase m2
    let D := G1.erase (v, w2)
    have p1 : G1.Perm ((v, w2) :: D) := p1
    have p2 : G2.Perm ((v, w1) :: D) := by
      have h3 : (G2 ++ [(v, w2)]).Perm (((v, w1) :: D) ++ [(v, w2)]) := by
        refine h2.symm.trans (h1.trans ((p1.append_right _).trans ?_))
        refine (List.perm_append_comm (l₂ := [(v, w1)])).trans ?_
        exact (List.Perm.cons _ (List.perm_append_comm (l₁ := [(v,w2)])))
      exact (List.perm_append_right_iff _).1 h3
    have hv1 : v ≠ w1 := fun h => n1 ((V_perm p1).2 (V_cons.2 (Or.inl (Or.inl h))))
    have hv2 : v ≠ w2 := fun h => n2 ((V_perm p2).2 (V_cons.2 (Or.inl (Or.inl h))))
    have d1 : ¬ V D w1 := fun h => n1 ((V_perm p1).2 (V_cons.2 (Or.inr h)))
    have d2 : ¬ V D w2 := fun h => n2 ((V_perm p2).2 (V_cons.2 (Or.inr h)))
    refine ⟨fun x => if x = w2 then w1 else x, ?_, ?_⟩
    · intro x y hx hy hxy
      have hx1 : x ≠ w1 := fun h => n1 (h ▸ hx)
      have hy1 : y ≠ w1 := fun h => n1 (h ▸ hy)
      by_cases h3 : x = w2 <;> by_cases h4 : y = w2 <;> simp only [h3, h4, ite_true, ite_false] at hxy
      · exact h3.trans h4.symm
      · exact absurd hxy.symm hy1
      · exact absurd hxy hx1
      · exact hxy
    · refine (p1.map _).trans (List.Perm.trans ?_ p2.symm)
      rw [List.map_cons, map_ren_id (G := D) (f := fun x => if x = w2 then w1 else x)
        (fun u hu => by have : u ≠ w2 := fun h => d2 (h ▸ hu)
                        simp only [this, ite_false])]
      simp only [ren, hv2, ite_false, ite_true]
      exact List.Perm.refl _

theorem iso_inverse {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') :
    ∃ ψ, InjOn ψ (V H') ∧ (H'.map (ren ψ)).Perm H ∧ (∀ v, V H v → ψ (φ v) = v) ∧
      (∀ v, V H' v → φ (ψ v) = v ∧ V H (ψ v)) := by
  obtain ⟨ψ, hψ⟩ := exists_leftInv hφ
  have hVH' : ∀ v, V H' v → ∃ u, V H u ∧ φ u = v := fun v hv => V_map.1 ((V_perm hp).2 hv)
  refine ⟨ψ, ?_, ?_, hψ, ?_⟩
  · intro x y hx hy hxy
    obtain ⟨u, hu, rfl⟩ := hVH' x hx
    obtain ⟨v, hv, rfl⟩ := hVH' y hy
    rw [hψ u hu, hψ v hv] at hxy; rw [hxy]
  · have h3 := (hp.symm).map (ren ψ)
    rw [map_ren_ren, map_ren_id (f := fun x => ψ (φ x)) (fun v hv => hψ v hv)] at h3
    exact h3
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := hVH' v hv
    exact ⟨by rw [hψ u hu], by rw [hψ u hu]; exact hu⟩

/-! ### rules that add one edge -/

/-- `m'` matches the left-hand side inside `G`. -/
def Fits (r : Rule) (G : Graph) (m : Nat → Nat) : Prop :=
  InjOn m (V r.lhs) ∧ ∃ C, G.Perm (C ++ r.lhs.map (ren m))

theorem rhs_split {r : Rule} {e : Edge} (he : r.rhs.Perm (r.lhs ++ [e])) {G H C : Graph} {m : Nat → Nat}
    (h : StepAt r G H C m) : H.Perm (G ++ [ren m e]) := by
  have h1 : (r.rhs.map (ren m)).Perm (r.lhs.map (ren m) ++ [ren m e]) := by
    have := he.map (ren m); rwa [List.map_append] at this
  refine h.tgt.trans ((h1.append_left C).trans ?_)
  rw [← List.append_assoc]
  exact h.src.symm.append_right _

theorem StepAt.fits {r : Rule} {G H C : Graph} {m : Nat → Nat} (h : StepAt r G H C m) : Fits r G m :=
  ⟨fun x y hx hy => h.inj x y (Or.inl hx) (Or.inl hy), C, h.src⟩

/-- Adding edges keeps the matches. -/
theorem Fits.mono {r : Rule} {G H D : Graph} {m : Nat → Nat} (h : Fits r G m) (hp : H.Perm (G ++ D)) : Fits r H m := by
  obtain ⟨h1, C, hC⟩ := h
  refine ⟨h1, C ++ D, hp.trans ((hC.append_right D).trans ?_)⟩
  rw [List.append_assoc, List.append_assoc]
  exact List.perm_append_comm.append_left C

theorem Fits.rename {r : Rule} {G G' : Graph} {m φ : Nat → Nat} (h : Fits r G m) (hφ : InjOn φ (V G))
    (hp : (G.map (ren φ)).Perm G') : Fits r G' (fun x => φ (m x)) := by
  obtain ⟨h1, C, hC⟩ := h
  have hV : ∀ x, V r.lhs x → V G (m x) := fun x hx => (V_perm hC).2 (V_append.2 (Or.inr (V_map.2 ⟨x, hx, rfl⟩)))
  refine ⟨fun x y hx hy hxy => h1 x y hx hy (hφ _ _ (hV x hx) (hV y hy) hxy), C.map (ren φ), hp.symm.trans ?_⟩
  have := hC.map (ren φ); rwa [List.map_append, map_ren_ren] at this

theorem Fits.vertex {r : Rule} {G : Graph} {m : Nat → Nat} (h : Fits r G m) {x : Nat} (hx : V r.lhs x) : V G (m x) := by
  obtain ⟨_, C, hC⟩ := h
  exact (V_perm hC).2 (V_append.2 (Or.inr (V_map.2 ⟨x, hx, rfl⟩)))

/-- The site of a match is `site m`, a pair of vertices (`(v,v)` for a vertex `v`).  Non-interference: a step creates no site of
    positive load, that is, a site of `H` with a positive load in `H` is already a site of `G`. -/
def NonInterfering (r : Rule) (site : (Nat → Nat) → Edge) (load : Graph → Edge → Nat) : Prop :=
  ∀ G H C m m', StepAt r G H C m → Fits r H m' → 0 < load H (site m') → ∃ m'', Fits r G m'' ∧ site m'' = site m'

end Sched
