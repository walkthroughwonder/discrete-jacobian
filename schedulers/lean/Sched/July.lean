/-
  Sched/July.lean -- the "Rigidity Theorem" of July 2026, and why it says nothing about rules.

  A *reading* of a graph `T` finds the right-hand side of the rule in it, `T = C + n(R)`, and suggests the predecessor
  `C + n(L)`.  Like the program `phase1/core.py` of July it does not ask whether the vertices that the rule creates
  are new.  A step `S ⟹ T` is unambiguous if every reading of `T` suggests a graph isomorphic to `S`.  This is the
  conjunction of the two hypotheses of July: "semantically D1" is about the readings at the place of the step, and
  "history-unambiguous" is about all others.

  `rigidity_step`    the theorem for a single step: if `S ⟹ T` is unambiguous, every graph with the successor `T` is `S`.
  `rigidity_rules`   the hypotheses hold for all steps of a rule only if `R = L`.  So the corollary about rules covers
                     the rules that change nothing, and no others.
  `fuse_collision`   the rule that seemed to be an example (two loops become a 2-cycle) merges two states with five edges.
-/
import Sched.Cancel
import Sched.Search
namespace Sched

/-- Every way to read the right-hand side of the rule in `T` suggests the predecessor `S`. -/
def Unambiguous (r : Rule) (S T : Graph) : Prop :=
  ∀ (C : Graph) (n : Nat → Nat), InjOn n (V r.rhs) → T.Perm (C ++ r.rhs.map (ren n)) →
    Iso S (C ++ r.lhs.map (ren n))

/-- **Rigidity, for one step.** -/
theorem rigidity_step {r : Rule} (keep : ∀ x, V r.lhs x → V r.rhs x) {S₁ T₁ S₂ T₂ : Graph}
    (h₁ : Unambiguous r S₁ T₁) (h₂ : Step r S₂ T₂) (hi : Iso T₂ T₁) : Iso S₁ S₂ := by
  obtain ⟨C, m, h⟩ := h₂
  obtain ⟨φ, hφ, hp⟩ := hi
  have hR : ∀ x, V r.rhs x → V T₂ (m x) := fun x hx =>
    (V_perm h.tgt).2 (V_append.2 (Or.inr (V_map.2 ⟨x, hx, rfl⟩)))
  have hC : ∀ x, V C x → V T₂ x := fun x hx => (V_perm h.tgt).2 (V_append.2 (Or.inl hx))
  have hT : T₁.Perm (C.map (ren φ) ++ r.rhs.map (ren (fun x => φ (m x)))) := by
    have h1 := h.tgt.map (ren φ)
    rw [List.map_append, map_ren_ren] at h1
    exact hp.symm.trans h1
  have h3 := h₁ (C.map (ren φ)) (fun x => φ (m x))
    (fun x y hx hy hxy => h.inj x y (Or.inr hx) (Or.inr hy) (hφ _ _ (hR x hx) (hR y hy) hxy)) hT
  refine h3.trans (Iso.symm ⟨φ, ?_, ?_⟩)
  · intro x y hx hy hxy
    have aux : ∀ v, V S₂ v → V T₂ v := by
      intro v hv
      rcases V_append.1 ((V_perm h.src).1 hv) with hv | hv
      · exact hC v hv
      · obtain ⟨u, hu, rfl⟩ := V_map.1 hv
        exact hR u (keep u hu)
    exact hφ x y (aux x hx) (aux y hy) hxy
  · have h1 := h.src.map (ren φ)
    rw [List.map_append, map_ren_ren] at h1
    exact h1

/-- If all steps of a rule are unambiguous, the rule only adds a separate piece. -/
theorem onlyAdds_of_unambiguous {r : Rule} (keep : ∀ x, V r.lhs x → V r.rhs x)
    (h : ∀ S T, Step r S T → Unambiguous r S T) : OnlyAdds r :=
  onlyAdds_of_injective fun G _ H _ s s' hi => rigidity_step keep (h G H s) s' hi.symm

/-- **All steps of a rule are unambiguous if and only if the rule changes nothing.** -/
theorem rigidity_rules {r : Rule} (keep : ∀ x, V r.lhs x → V r.rhs x) :
    (∀ S T, Step r S T → Unambiguous r S T) ↔ r.rhs.Perm r.lhs := by
  constructor
  · intro h
    obtain ⟨N, hN, hold⟩ := onlyAdds_of_unambiguous keep h
    cases hNe : N with
    | nil => rw [hNe, List.append_nil] at hN; exact hN
    | cons e N' =>
      exfalso
      -- a second copy of `N`, moved by `t`, with `B` loops at one of its vertices `t + v`
      have hv : V N e.1 := ⟨e, by rw [hNe]; exact List.mem_cons_self, Or.inl rfl⟩
      let t := top (r.lhs ++ r.rhs)
      have ht : ∀ x, V r.rhs x → x < t := fun x hx => lt_top (V_append.2 (Or.inr hx))
      have hNR : ∀ x, V N x → V r.rhs x := fun x hx => (V_perm hN).2 (V_append.2 (Or.inr hx))
      let sh : Nat → Nat := fun x => t + x
      let B := r.lhs.length + N.length + 1
      let P : Graph := List.replicate B (t + e.1, t + e.1)
      have hP : ∀ x, V P x → x = t + e.1 := by
        rintro x ⟨d, hd, hx⟩
        have := (List.mem_replicate.1 hd).2
        subst this
        rcases hx with hx | hx <;> exact hx.symm
      let S : Graph := (N.map (ren sh) ++ P) ++ r.lhs
      let T : Graph := (N.map (ren sh) ++ P) ++ r.rhs
      have hid : ∀ G : Graph, G.map (ren id) = G := fun G => map_ren_id (f := id) (fun _ _ => rfl)
      have hs : Step r S T := by
        refine ⟨N.map (ren sh) ++ P, id, fun _ _ _ _ h => h, ?_, by rw [hid], by rw [hid]⟩
        intro x hx hv'
        have hxt := ht x hx.1
        rcases V_append.1 hv' with h1 | h1
        · rcases V_append.1 h1 with h2 | h2
          · obtain ⟨y, _, hy⟩ := V_map.1 h2
            simp only [sh, id] at hy; omega
          · have := hP _ h2
            simp only [id] at this; omega
        · exact hx.2 h1
      -- the other reading: `N` is the copy that was there before
      let n : Nat → Nat := fun x => if (verts r.lhs).contains x then x else t + x
      have nL : ∀ x, V r.lhs x → n x = x := fun x hx => by simp only [n, contains_verts.2 hx, ite_true]
      have nN : ∀ x, V N x → n x = t + x := by
        intro x hx
        have h0 : (verts r.lhs).contains x = false := by
          rw [Bool.eq_false_iff]; intro hc; exact hold x hx (contains_verts.1 hc)
        simp only [n, h0]; rfl
      have ninj : InjOn n (V r.rhs) := by
        intro x y hx hy hxy
        have h1 := ht x hx
        have h2 := ht y hy
        by_cases a : (verts r.lhs).contains x = true <;> by_cases b : (verts r.lhs).contains y = true
        · simp only [n, a, b, ite_true] at hxy; exact hxy
        · simp only [n, a, b, ite_true] at hxy; simp only [Bool.false_eq_true, ite_false] at hxy; omega
        · simp only [n, a, b, ite_true] at hxy; simp only [Bool.false_eq_true, ite_false] at hxy; omega
        · simp only [n, a, b] at hxy; simp only [Bool.false_eq_true, ite_false] at hxy; omega
      have hT : T.Perm ((N ++ P) ++ r.rhs.map (ren n)) := by
        have h1 : (r.rhs.map (ren n)).Perm (r.lhs ++ N.map (ren sh)) := by
          have h2 := hN.map (ren n)
          rw [List.map_append, map_ren_id nL, map_ren_congr (g := sh) nN] at h2
          exact h2
        rw [List.perm_iff_count]
        intro d
        have c1 := hN.count_eq d
        have c2 := h1.count_eq d
        simp only [T, List.count_append] at c1 c2 ⊢
        omega
      have hi := h S T hs (N ++ P) n ninj hT
      rw [map_ren_id nL] at hi
      -- the vertex with the loops has other edges in `S`, but none in the graph that the other reading suggests
      obtain ⟨f, hf, hp⟩ := hi
      have hw : V S (t + e.1) := V_append.2 (Or.inl (V_append.2 (Or.inl (V_map.2 ⟨e.1, hv, rfl⟩))))
      have notL : ¬ V r.lhs (t + e.1) := fun hx => by have := ht _ (keep _ hx); omega
      have notN : ¬ V N (t + e.1) := fun hx => by have := ht _ (hNR _ hx); omega
      have hfix : f (t + e.1) = t + e.1 := by
        apply Classical.byContradiction
        intro hne
        have h1 : ((N ++ P) ++ r.lhs).count (f (t + e.1), f (t + e.1)) = S.count (t + e.1, t + e.1) := by
          rw [← hp.count_eq]; exact count_map_ren hf (t + e.1, t + e.1) ⟨hw, hw⟩ S (fun _ h => h)
        have h2 : P.count (f (t + e.1), f (t + e.1)) = 0 := by
          rw [List.count_eq_zero]; intro hm
          exact hne (congrArg Prod.fst (List.mem_replicate.1 hm).2)
        have h3 := loops_le N (f (t + e.1), f (t + e.1))
        have h4 := loops_le r.lhs (f (t + e.1), f (t + e.1))
        have h5 : P.count (t + e.1, t + e.1) = B := List.count_replicate_self
        simp only [S, List.count_append, h2, h5, B] at h1
        omega
      have hd : degAt ((N ++ P) ++ r.lhs) (t + e.1) = degAt S (t + e.1) := by
        have h1 := degAt_map hf hw (G := S) (fun _ h => h)
        rw [hfix, degAt_perm hp] at h1
        exact h1
      have hpos : 0 < degAt (N.map (ren sh)) (t + e.1) := degAt_pos (V_map.2 ⟨e.1, hv, rfl⟩)
      simp only [S, degAt_append, degAt_eq_zero notL, degAt_eq_zero notN] at hd
      omega
  · intro h S T hs C n _ hT
    obtain ⟨C', m, h'⟩ := hs
    have h1 : S.Perm T := h'.src.trans (((h.symm.map (ren m)).append_left C').trans h'.tgt.symm)
    exact Iso.of_perm (h1.trans (hT.trans ((h.map (ren n)).append_left C)))

/-! ### the rule that turns two loops into a 2-cycle -/

/-- `a→a, b→b  ⟹  a→b, b→a`, the only rule of the July sweep that showed no ambiguity in graphs with at most four
    vertices and four edges -/
def fuse : Rule := ⟨[(0,0),(1,1)], [(0,1),(1,0)]⟩

/-- Two states with four vertices and five edges that are not isomorphic and have the same graph as their only
    successor. -/
theorem fuse_collision :
    failCert fuse [[(0,0),(1,0),(2,3),(3,2),(3,3)], [(0,2),(1,1),(2,3),(3,2),(3,3)]] [[(0,2),(1,3),(2,3),(3,1),(3,2)]] = true := by
  decide

theorem fuse_not_reversible : ¬ ∃ s : Scheduler fuse, s.Reversible := no_reversible_scheduler fuse_collision

end Sched
