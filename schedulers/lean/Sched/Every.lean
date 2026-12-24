/-
  Sched/Every.lean -- when is EVERY scheduler reversible?
  Exactly when the rule leaves its left-hand side alone and adds a fixed separate piece
  (possibly empty):  R = L + N  with N on created vertices only.
-/
import Sched.Basic
namespace Sched

/-! ### numbers of loops and degrees -/

def loopsAt (G : Graph) (v : Nat) : Nat := G.count (v, v)

/-- number of edge ends at `v` -/
def degAt (G : Graph) (v : Nat) : Nat :=
  G.countP (fun e => e.1 == v) + G.countP (fun e => e.2 == v)

theorem countP_map_ren_fst {f : Nat → Nat} {P : Nat → Prop} (hf : InjOn f P) {v : Nat} (hv : P v) :
    ∀ G : Graph, (∀ u, V G u → P u) →
      (G.map (ren f)).countP (fun e => e.1 == f v) = G.countP (fun e => e.1 == v)
  | [], _ => rfl
  | d :: G, hG => by
    have ih := countP_map_ren_fst hf hv G (fun u hu => hG u (V_cons.2 (Or.inr hu)))
    rw [List.map_cons, List.countP_cons, List.countP_cons, ih]
    have : (f d.1 == f v) = (d.1 == v) := by
      by_cases h : d.1 = v
      · simp [h]
      · have : f d.1 ≠ f v := fun hh => h (hf _ _ (hG _ (V_cons.2 (Or.inl (Or.inl rfl)))) hv hh)
        rw [beq_eq_false_iff_ne.2 this, beq_eq_false_iff_ne.2 h]
    show _ + (if (f d.1 == f v) = true then 1 else 0) = _
    rw [this]

theorem countP_map_ren_snd {f : Nat → Nat} {P : Nat → Prop} (hf : InjOn f P) {v : Nat} (hv : P v) :
    ∀ G : Graph, (∀ u, V G u → P u) →
      (G.map (ren f)).countP (fun e => e.2 == f v) = G.countP (fun e => e.2 == v)
  | [], _ => rfl
  | d :: G, hG => by
    have ih := countP_map_ren_snd hf hv G (fun u hu => hG u (V_cons.2 (Or.inr hu)))
    rw [List.map_cons, List.countP_cons, List.countP_cons, ih]
    have : (f d.2 == f v) = (d.2 == v) := by
      by_cases h : d.2 = v
      · simp [h]
      · have : f d.2 ≠ f v := fun hh => h (hf _ _ (hG _ (V_cons.2 (Or.inl (Or.inr rfl)))) hv hh)
        rw [beq_eq_false_iff_ne.2 this, beq_eq_false_iff_ne.2 h]
    show _ + (if (f d.2 == f v) = true then 1 else 0) = _
    rw [this]

theorem degAt_map {f : Nat → Nat} {P : Nat → Prop} (hf : InjOn f P) {v : Nat} (hv : P v) {G : Graph}
    (hG : ∀ u, V G u → P u) : degAt (G.map (ren f)) (f v) = degAt G v := by
  simp only [degAt, countP_map_ren_fst hf hv G hG, countP_map_ren_snd hf hv G hG]

theorem degAt_perm {G H : Graph} (h : G.Perm H) (v : Nat) : degAt G v = degAt H v := by
  simp only [degAt, h.countP_eq]

theorem degAt_append (G H : Graph) (v : Nat) : degAt (G ++ H) v = degAt G v + degAt H v := by
  simp only [degAt, List.countP_append]; omega

theorem degAt_eq_zero {G : Graph} {v : Nat} (h : ¬ V G v) : degAt G v = 0 := by
  have h1 : G.countP (fun e => e.1 == v) = 0 := by
    rw [List.countP_eq_zero]; intro e he hh; exact h ⟨e, he, Or.inl (by simpa using hh)⟩
  have h2 : G.countP (fun e => e.2 == v) = 0 := by
    rw [List.countP_eq_zero]; intro e he hh; exact h ⟨e, he, Or.inr (by simpa using hh)⟩
  simp only [degAt, h1, h2]

theorem degAt_pos {G : Graph} {v : Nat} (h : V G v) : 0 < degAt G v := by
  obtain ⟨e, he, h | h⟩ := h
  · have : 0 < G.countP (fun e => e.1 == v) := List.countP_pos_iff.2 ⟨e, he, by simpa using h⟩
    simp only [degAt]; omega
  · have : 0 < G.countP (fun e => e.2 == v) := List.countP_pos_iff.2 ⟨e, he, by simpa using h⟩
    simp only [degAt]; omega

theorem count_eq_zero_of_not_V {G : Graph} {e : Edge} (h : ¬ V G e.1 ∨ ¬ V G e.2) : G.count e = 0 := by
  rw [List.count_eq_zero]
  intro he
  rcases h with h | h
  · exact h (V_fst he)
  · exact h (V_snd he)

theorem loops_le (G : Graph) (e : Edge) : G.count e ≤ G.length := List.count_le_length

/-! ### a marking that makes chosen vertices recognisable: `B * (x+1)` loops at `x` -/

def marks (B : Nat) (xs : List Nat) : Graph := xs.flatMap (fun x => List.replicate (B * (x + 1)) (x, x))

theorem marks_count_loop (B : Nat) {x : Nat} : ∀ {xs : List Nat}, xs.Nodup → x ∈ xs →
    (marks B xs).count (x, x) = B * (x + 1)
  | y :: ys, hnd, hx => by
    rw [List.nodup_cons] at hnd
    simp only [marks, List.flatMap_cons, List.count_append]
    by_cases h : x = y
    · subst h
      have h0 : (ys.flatMap (fun x => List.replicate (B * (x + 1)) (x, x))).count (x, x) = 0 := by
        rw [List.count_eq_zero]
        intro hm
        obtain ⟨z, hz, hzz⟩ := List.mem_flatMap.1 hm
        have := (List.mem_replicate.1 hzz).2
        have : x = z := congrArg Prod.fst this
        exact hnd.1 (this ▸ hz)
      rw [h0, List.count_replicate_self]; omega
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.1 hx with rfl | h'
        · exact absurd rfl h
        · exact h'
      have ih := marks_count_loop B hnd.2 hx'
      simp only [marks] at ih
      have : (List.replicate (B * (y + 1)) (y, y)).count (x, x) = 0 := by
        rw [List.count_eq_zero]
        intro hm
        have := (List.mem_replicate.1 hm).2
        exact h (congrArg Prod.fst this)
      rw [this, ih]; omega

theorem marks_mem {B : Nat} {xs : List Nat} {e : Edge} (h : e ∈ marks B xs) : ∃ x ∈ xs, e = (x, x) := by
  obtain ⟨z, hz, hzz⟩ := List.mem_flatMap.1 h
  exact ⟨z, hz, (List.mem_replicate.1 hzz).2⟩

theorem marks_count_other {B : Nat} {xs : List Nat} {e : Edge} (h : e.1 ≠ e.2 ∨ e.1 ∉ xs) :
    (marks B xs).count e = 0 := by
  rw [List.count_eq_zero]
  intro hm
  obtain ⟨x, hx, rfl⟩ := marks_mem hm
  rcases h with h | h
  · exact h rfl
  · exact h hx

/-! ### the variables of a graph as a list without repetition -/

def verts (G : Graph) : List Nat := (List.range (top G)).filter (fun v => G.any (fun e => e.1 == v || e.2 == v))

theorem mem_verts {G : Graph} {v : Nat} : v ∈ verts G ↔ V G v := by
  constructor
  · intro h
    have := (List.mem_filter.1 h).2
    obtain ⟨e, he, hv⟩ := List.any_eq_true.1 this
    refine ⟨e, he, ?_⟩
    simpa [Bool.or_eq_true] using hv
  · intro h
    refine List.mem_filter.2 ⟨List.mem_range.2 (lt_top h), ?_⟩
    obtain ⟨e, he, hv⟩ := h
    exact List.any_eq_true.2 ⟨e, he, by simpa [Bool.or_eq_true] using hv⟩

theorem verts_nodup (G : Graph) : (verts G).Nodup := List.nodup_range.filter _

/-- The rule adds a fixed separate piece and does nothing else. -/
def OnlyAdds (r : Rule) : Prop := ∃ N : Graph, r.rhs.Perm (r.lhs ++ N) ∧ ∀ x, V N x → ¬ V r.lhs x

/-- If a graph determines its predecessor, the rule only adds a separate piece. -/
theorem onlyAdds_of_injective {r : Rule}
    (hinj : ∀ G G' H H', Step r G H → Step r G' H' → Iso H H' → Iso G G') : OnlyAdds r := by
  -- two disjoint copies of the rule: copy 1 at the variables themselves, copy 2 shifted by `t`
  let t := top (r.lhs ++ r.rhs)
  have ht : ∀ x, r.var x → x < t := by
    intro x hx
    exact lt_top (V_append.2 hx)
  let B := r.lhs.length + r.rhs.length + 1
  let xs := verts r.lhs
  let M := marks B xs
  let sh : Nat → Nat := fun x => t + x
  have hM : ∀ v, V M v → V r.lhs v := by
    rintro v ⟨e, he, hv⟩
    obtain ⟨x, hx, rfl⟩ := marks_mem he
    rcases hv with rfl | rfl <;> exact mem_verts.1 hx
  let G1 := (M ++ r.rhs.map (ren sh)) ++ r.lhs
  let G2 := (M ++ r.rhs) ++ r.lhs.map (ren sh)
  let H := (M ++ r.rhs.map (ren sh)) ++ r.rhs
  have hid : ∀ G : Graph, G.map (ren id) = G := fun G => map_ren_id (f := id) (fun _ _ => rfl)
  have s1 : Step r G1 H := by
    refine ⟨M ++ r.rhs.map (ren sh), id, fun _ _ _ _ h => h, ?_, by rw [hid], by rw [hid]⟩
    intro x hx hv
    rcases V_append.1 hv with hv | hv
    · rcases V_append.1 hv with hv | hv
      · exact hx.2 (hM _ hv)
      · obtain ⟨y, _, hy⟩ := V_map.1 hv
        have := ht x (Or.inr hx.1)
        simp only [sh, id] at hy; omega
    · exact hx.2 hv
  have s2 : Step r G2 H := by
    refine ⟨M ++ r.rhs, sh, ?_, ?_, List.Perm.refl _, ?_⟩
    · intro x y _ _ h; simp only [sh] at h; omega
    · intro x hx hv
      rcases V_append.1 hv with hv | hv
      · have h1 : V (r.lhs ++ r.rhs) (sh x) := by
          rcases V_append.1 hv with hv | hv
          · exact V_append.2 (Or.inl (hM _ hv))
          · exact V_append.2 (Or.inr hv)
        have := lt_top h1
        simp only [sh, t] at this; omega
      · obtain ⟨y, hy, hxy⟩ := V_map.1 hv
        have : y = x := by simp only [sh] at hxy; omega
        exact hx.2 (this ▸ hy)
    · simp only [H, List.append_assoc]
      exact List.Perm.append_left M List.perm_append_comm
  obtain ⟨f, hf, hp⟩ := hinj G1 G2 H H s1 s2 (Iso.refl H)
  -- `f` fixes every old variable of copy 1, because it preserves the number of loops
  have hcnt : ∀ e : Edge, V G1 e.1 → V G1 e.2 → G2.count (ren f e) = G1.count e := by
    intro e h1 h2
    rw [← hp.count_eq, count_map_ren hf e ⟨h1, h2⟩ G1 (fun _ h => h)]
  have hx1 : ∀ x, V r.lhs x → V G1 x := fun x hx => V_append.2 (Or.inr hx)
  have hfix : ∀ x, V r.lhs x → f x = x := by
    intro x hx
    have h1 := hcnt (x, x) (hx1 x hx) (hx1 x hx)
    have hMx : M.count (x, x) = B * (x + 1) := marks_count_loop B (verts_nodup _) (mem_verts.2 hx)
    have lo : B * (x + 1) ≤ G1.count (x, x) := by
      simp only [G1, List.count_append, hMx]; omega
    have hi : G1.count (x, x) < B * (x + 1) + B := by
      have a1 : (r.rhs.map (ren sh)).count (x, x) = 0 := by
        apply count_eq_zero_of_not_V
        refine Or.inl fun hv => ?_
        obtain ⟨y, _, hy⟩ := V_map.1 hv
        have := ht x (Or.inl hx)
        simp only [sh] at hy; omega
      have a2 := loops_le r.lhs (x, x)
      simp only [G1, List.count_append, hMx, a1, B]
      omega
    by_cases hw : V r.lhs (f x)
    · -- both are marked: the numbers of loops lie in disjoint intervals
      have hMy : M.count (f x, f x) = B * (f x + 1) := marks_count_loop B (verts_nodup _) (mem_verts.2 hw)
      have lo2 : B * (f x + 1) ≤ G2.count (f x, f x) := by
        simp only [G2, List.count_append, hMy]; omega
      have hi2 : G2.count (f x, f x) < B * (f x + 1) + B := by
        have a1 : (r.lhs.map (ren sh)).count (f x, f x) = 0 := by
          apply count_eq_zero_of_not_V
          refine Or.inl fun hv => ?_
          obtain ⟨y, _, hy⟩ := V_map.1 hv
          have := ht (f x) (Or.inl hw)
          simp only [sh] at hy; omega
        have a2 := loops_le r.rhs (f x, f x)
        simp only [G2, List.count_append, hMy, a1, B]
        omega
      simp only [ren] at h1
      have e1 : B * (x + 1) < B * (f x + 1 + 1) := by rw [Nat.mul_add B (f x + 1) 1]; omega
      have e2 : B * (f x + 1) < B * (x + 1 + 1) := by rw [Nat.mul_add B (x + 1) 1]; omega
      have e1' := Nat.lt_of_mul_lt_mul_left e1
      have e2' := Nat.lt_of_mul_lt_mul_left e2
      omega
    · -- unmarked vertices have fewer than `B` loops
      have a0 : M.count (f x, f x) = 0 := marks_count_other (Or.inr fun h => hw (mem_verts.1 h))
      have a1 := loops_le (r.rhs) (f x, f x)
      have a2 := loops_le (r.lhs.map (ren sh)) (f x, f x)
      rw [List.length_map] at a2
      simp only [ren, G2, List.count_append, a0] at h1
      have : B ≤ B * (x + 1) := by rw [Nat.mul_add]; omega
      omega
  -- compare multiplicities on the old variables, and degrees
  have hedge : ∀ e : Edge, V r.lhs e.1 → V r.lhs e.2 → r.rhs.count e = r.lhs.count e := by
    intro e h1 h2
    have h := hcnt e (hx1 _ h1) (hx1 _ h2)
    have he : ren f e = e := by simp only [ren, hfix _ h1, hfix _ h2]
    have z1 : (r.rhs.map (ren sh)).count e = 0 := by
      apply count_eq_zero_of_not_V
      refine Or.inl fun hv => ?_
      obtain ⟨y, _, hy⟩ := V_map.1 hv
      have := ht e.1 (Or.inl h1); simp only [sh] at hy; omega
    have z2 : (r.lhs.map (ren sh)).count e = 0 := by
      apply count_eq_zero_of_not_V
      refine Or.inl fun hv => ?_
      obtain ⟨y, _, hy⟩ := V_map.1 hv
      have := ht e.1 (Or.inl h1); simp only [sh] at hy; omega
    rw [he] at h
    simp only [G1, G2, List.count_append, z1, z2] at h
    omega
  have hdeg : ∀ x, V r.lhs x → degAt r.rhs x = degAt r.lhs x := by
    intro x hx
    have h : degAt G2 (f x) = degAt G1 x := by
      rw [← degAt_perm hp, degAt_map hf (hx1 x hx) (fun _ h => h)]
    rw [hfix x hx] at h
    have z1 : degAt (r.rhs.map (ren sh)) x = 0 := by
      apply degAt_eq_zero
      intro hv
      obtain ⟨y, _, hy⟩ := V_map.1 hv
      have := ht x (Or.inl hx); simp only [sh] at hy; omega
    have z2 : degAt (r.lhs.map (ren sh)) x = 0 := by
      apply degAt_eq_zero
      intro hv
      obtain ⟨y, _, hy⟩ := V_map.1 hv
      have := ht x (Or.inl hx); simp only [sh] at hy; omega
    simp only [G1, G2, degAt_append, z1, z2] at h
    omega
  -- the edges of `R` between old variables are exactly `L`; the others avoid the old variables
  let p : Edge → Bool := fun e => (verts r.lhs).contains e.1 && (verts r.lhs).contains e.2
  have hpt : ∀ e, p e = true ↔ V r.lhs e.1 ∧ V r.lhs e.2 := by
    intro e
    simp only [p, Bool.and_eq_true, List.contains_iff_mem, mem_verts]
  have hsplit : (r.rhs.filter p ++ r.rhs.filter (fun e => !p e)).Perm r.rhs := List.filter_append_perm p r.rhs
  have hO : (r.rhs.filter p).Perm r.lhs := by
    rw [List.perm_iff_count]
    intro e
    by_cases hpe : p e = true
    · rw [List.count_filter hpe]
      exact hedge e ((hpt e).1 hpe).1 ((hpt e).1 hpe).2
    · have h1 : (r.rhs.filter p).count e = 0 := by
        rw [List.count_eq_zero]; intro hm; exact hpe (List.mem_filter.1 hm).2
      have h2 : r.lhs.count e = 0 := by
        rw [List.count_eq_zero]; intro hm; exact hpe ((hpt e).2 ⟨V_fst hm, V_snd hm⟩)
      rw [h1, h2]
  refine ⟨r.rhs.filter (fun e => !p e), hsplit.symm.trans (hO.append_right _), ?_⟩
  intro x hx hold
  have h1 := hdeg x hold
  rw [← degAt_perm hsplit x, degAt_append, degAt_perm hO x] at h1
  have h2 := degAt_pos hx
  omega

end Sched
