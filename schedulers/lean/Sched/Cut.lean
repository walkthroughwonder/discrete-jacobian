/-
  Sched/Cut.lean -- `a→b ⟹ a→c, d→b` with `c, d` new: cut an edge.
  If some edge ends in a leaf, cut such an edge: the result is the old graph plus one separate edge.
  Otherwise cut any edge: the two new leaves are the only leaves of the result.
-/
import Sched.Growth
namespace Sched

/-! ### small tools for concrete rules -/

/-- the assignment `0 ↦ a, 1 ↦ b, 2 ↦ c, 3 ↦ d` -/
def mk4 (a b c d : Nat) (x : Nat) : Nat := if x = 0 then a else if x = 1 then b else if x = 2 then c else d

theorem step_intro {r : Rule} {G H C : Graph} (m : Nat → Nat) (olds news : List Nat)
    (h1 : (verts r.lhs).all (fun x => olds.contains x) = true)
    (h2 : (verts r.rhs).all (fun x => olds.contains x || news.contains x) = true)
    (h3 : olds.all (fun x => (verts r.lhs).contains x) = true)
    (hinj : ∀ x ∈ olds ++ news, ∀ y ∈ olds ++ news, m x = m y → x = y)
    (hnew : ∀ x ∈ news, ¬ V G (m x))
    (hs : G.Perm (C ++ r.lhs.map (ren m))) (ht : H.Perm (C ++ r.rhs.map (ren m))) : Step r G H := by
  have k1 : ∀ x, V r.lhs x → x ∈ olds := fun x hx => by
    have := List.all_eq_true.1 h1 x (mem_verts.2 hx); exact List.contains_iff_mem.1 this
  have k2 : ∀ x, V r.rhs x → x ∈ olds ∨ x ∈ news := fun x hx => by
    have := List.all_eq_true.1 h2 x (mem_verts.2 hx)
    simp only [Bool.or_eq_true, List.contains_iff_mem] at this; exact this
  refine ⟨C, m, ?_, ?_, hs, ht⟩
  · intro x y hx hy
    refine hinj x ?_ y ?_
    · rcases hx with hx | hx
      · exact List.mem_append.2 (Or.inl (k1 x hx))
      · exact List.mem_append.2 (k2 x hx)
    · rcases hy with hy | hy
      · exact List.mem_append.2 (Or.inl (k1 y hy))
      · exact List.mem_append.2 (k2 y hy)
  · intro x hx
    rcases k2 x hx.1 with h | h
    · exact absurd (contains_verts.1 (List.all_eq_true.1 h3 x h)) hx.2
    · exact hnew x h

/-- Replace a vertex that `C` does not use by another one. -/
def sub (v w : Nat) (x : Nat) : Nat := if x = v then w else x

theorem iso_subst {C K K' : Graph} (v w : Nat) (hv : ¬ V C v) (hw : ¬ V C w) (hK : ¬ V K w)
    (h : K.map (ren (sub v w)) = K') : Iso (C ++ K) (C ++ K') := by
  refine ⟨sub v w, ?_, ?_⟩
  · intro x y hx hy hxy
    have nw : ∀ z, V (C ++ K) z → z ≠ w := by
      intro z hz hzw; subst hzw
      rcases V_append.1 hz with hz | hz
      · exact hw hz
      · exact hK hz
    unfold sub at hxy
    by_cases h1 : x = v <;> by_cases h2 : y = v <;> simp only [h1, h2, ite_true, ite_false] at hxy
    · exact h1.trans h2.symm
    · exact absurd hxy.symm (nw y hy)
    · exact absurd hxy (nw x hx)
    · exact hxy
  · rw [List.map_append, h, map_ren_id (G := C) (f := sub v w) (fun x hx => by
      have : x ≠ v := fun hh => hv (hh ▸ hx)
      simp only [sub, this, ite_false])]

theorem degAt_two (e f : Edge) (y : Nat) : degAt [e, f] y =
    (if e.1 = y then 1 else 0) + (if f.1 = y then 1 else 0) + ((if e.2 = y then 1 else 0) + (if f.2 = y then 1 else 0)) := by
  simp only [degAt, List.countP_cons, List.countP_nil, beq_iff_eq]; omega

/-- A loop contributes two to the degree, so a vertex of degree one is the end of a non-loop edge. -/
theorem deg_one_edge {G : Graph} {y : Nat} (h : degAt G y = 1) : ∃ z, z ≠ y ∧ ((y, z) ∈ G ∨ (z, y) ∈ G) := by
  have hV : V G y := by
    by_cases hv : V G y
    · exact hv
    · rw [degAt_eq_zero hv] at h; omega
  obtain ⟨e, he, hy⟩ := hV
  have hloop : ¬ (e.1 = y ∧ e.2 = y) := by
    rintro ⟨h1, h2⟩
    have a1 : 0 < G.countP (fun e => e.1 == y) := List.countP_pos_iff.2 ⟨e, he, by simpa using h1⟩
    have a2 : 0 < G.countP (fun e => e.2 == y) := List.countP_pos_iff.2 ⟨e, he, by simpa using h2⟩
    simp only [degAt] at h; omega
  rcases hy with hy | hy
  · exact ⟨e.2, fun hh => hloop ⟨hy, hh⟩, Or.inl (by rw [← hy]; exact he)⟩
  · exact ⟨e.1, fun hh => hloop ⟨hh, hy⟩, Or.inr (by rw [← hy]; exact he)⟩

theorem deg_iso {G H : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H) {y : Nat} (hy : V G y) :
    V H (φ y) ∧ degAt H (φ y) = degAt G y :=
  ⟨(V_perm hp).1 (V_map.2 ⟨y, hy, rfl⟩), by rw [← degAt_perm hp, degAt_map hφ hy (fun _ h => h)]⟩

/-! ### the rule -/

def cut : Rule := ⟨[(0,1)], [(0,2),(3,1)]⟩

theorem cut_elim {G H : Graph} (h : Step cut G H) : ∃ C a b c d, a ≠ b ∧ c ≠ d ∧ ¬ V G c ∧ ¬ V G d ∧
    G.Perm (C ++ [(a,b)]) ∧ H.Perm (C ++ [(a,c),(d,b)]) := by
  obtain ⟨C, m, h⟩ := h
  have v0 : cut.var 0 := Or.inl ⟨(0,1), by simp [cut], Or.inl rfl⟩
  have v1 : cut.var 1 := Or.inl ⟨(0,1), by simp [cut], Or.inr rfl⟩
  have w2 : V cut.rhs 2 := ⟨(0,2), by simp [cut], Or.inr rfl⟩
  have w3 : V cut.rhs 3 := ⟨(3,1), by simp [cut], Or.inl rfl⟩
  have n2 : ¬ V cut.lhs 2 := by rintro ⟨e, he, hv⟩; simp [cut] at he; subst he; simp at hv
  have n3 : ¬ V cut.lhs 3 := by rintro ⟨e, he, hv⟩; simp [cut] at he; subst he; simp at hv
  exact ⟨C, m 0, m 1, m 2, m 3, fun hh => absurd (h.inj _ _ v0 v1 hh) (by omega),
    fun hh => absurd (h.inj _ _ (Or.inr w2) (Or.inr w3) hh) (by omega), h.new 2 ⟨w2, n2⟩, h.new 3 ⟨w3, n3⟩, h.src, h.tgt⟩

theorem cut_intro {G H C : Graph} {a b c d : Nat} (hab : a ≠ b) (hcd : c ≠ d) (hc : ¬ V G c) (hd : ¬ V G d)
    (hs : G.Perm (C ++ [(a,b)])) (ht : H.Perm (C ++ [(a,c),(d,b)])) : Step cut G H := by
  have ha : V G a := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inl rfl⟩))
  have hb : V G b := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inr rfl⟩))
  have h1 : a ≠ c := fun h => hc (h ▸ ha)
  have h2 : a ≠ d := fun h => hd (h ▸ ha)
  have h3 : b ≠ c := fun h => hc (h ▸ hb)
  have h4 : b ≠ d := fun h => hd (h ▸ hb)
  refine step_intro (C := C) (mk4 a b c d) [0,1] [2,3] (by decide) (by decide) (by decide) ?_ ?_ hs ht
  · intro x hx y hy hxy
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> simp [mk4] at hxy ⊢ <;> omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hc
    · exact hd

def HasLeaf (G : Graph) : Prop := ∃ y, degAt G y = 1

/-- the result is the source plus a separate edge -/
def PlusEdge (G H : Graph) : Prop := ∃ G1 p q, H.Perm (G1 ++ [(p,q)]) ∧ p ≠ q ∧ ¬ V G1 p ∧ ¬ V G1 q ∧ Iso G1 G

/-- Cutting an edge whose tail is a leaf adds a separate edge. -/
theorem plusEdge_tail {G H C : Graph} {y z c d : Nat} (hyz : y ≠ z) (hc : ¬ V G c) (hd : ¬ V G d)
    (hcd : c ≠ d) (hs : G.Perm (C ++ [(y,z)])) (ht : H.Perm (C ++ [(y,c),(d,z)])) (hy : degAt G y = 1) : PlusEdge G H := by
  have yG : V G y := (V_perm hs).2 (V_append.2 (Or.inr ⟨(y,z), by simp, Or.inl rfl⟩))
  have zG : V G z := (V_perm hs).2 (V_append.2 (Or.inr ⟨(y,z), by simp, Or.inr rfl⟩))
  have nyc : y ≠ c := fun h => hc (h ▸ yG)
  have nyd : y ≠ d := fun h => hd (h ▸ yG)
  have nzc : z ≠ c := fun h => hc (h ▸ zG)
  have nzd : z ≠ d := fun h => hd (h ▸ zG)
  have hyC : ¬ V C y := by
    intro hv
    have h1 := degAt_perm hs y
    rw [degAt_append, degAt_singleton] at h1
    have h2 := degAt_pos hv
    simp at h1; omega
  have hcC : ¬ V C c := fun h => hc ((V_perm hs).2 (V_append.2 (Or.inl h)))
  have hdC : ¬ V C d := fun h => hd ((V_perm hs).2 (V_append.2 (Or.inl h)))
  refine ⟨C ++ [(d, z)], y, c, ?_, nyc, ?_, ?_, ?_⟩
  · refine ht.trans ?_
    rw [List.append_assoc]; exact (List.Perm.swap _ _ _).append_left C
  · intro h; rcases V_append.1 h with h | ⟨e, he, h⟩
    · exact hyC h
    · simp only [List.mem_singleton] at he; subst he
      rcases h with h | h
      · exact nyd h.symm
      · exact hyz h.symm
  · intro h; rcases V_append.1 h with h | ⟨e, he, h⟩
    · exact hcC h
    · simp only [List.mem_singleton] at he; subst he
      rcases h with h | h
      · exact hcd h.symm
      · exact nzc h
  · refine Iso.trans (iso_subst (K' := [(y,z)]) d y hdC hyC ?_ ?_) (Iso.of_perm hs.symm)
    · rintro ⟨e, he, h⟩; simp only [List.mem_singleton] at he; subst he
      rcases h with h | h
      · exact nyd h.symm
      · exact hyz h.symm
    · simp [ren, sub, nzd]

/-- Cutting an edge whose head is a leaf adds a separate edge. -/
theorem plusEdge_head {G H C : Graph} {y z c d : Nat} (hyz : y ≠ z) (hc : ¬ V G c) (hd : ¬ V G d)
    (hcd : c ≠ d) (hs : G.Perm (C ++ [(z,y)])) (ht : H.Perm (C ++ [(z,c),(d,y)])) (hy : degAt G y = 1) : PlusEdge G H := by
  have yG : V G y := (V_perm hs).2 (V_append.2 (Or.inr ⟨(z,y), by simp, Or.inr rfl⟩))
  have zG : V G z := (V_perm hs).2 (V_append.2 (Or.inr ⟨(z,y), by simp, Or.inl rfl⟩))
  have nyc : y ≠ c := fun h => hc (h ▸ yG)
  have nyd : y ≠ d := fun h => hd (h ▸ yG)
  have nzc : z ≠ c := fun h => hc (h ▸ zG)
  have nzd : z ≠ d := fun h => hd (h ▸ zG)
  have hyC : ¬ V C y := by
    intro hv
    have h1 := degAt_perm hs y
    rw [degAt_append, degAt_singleton] at h1
    have h2 := degAt_pos hv
    simp at h1; omega
  have hcC : ¬ V C c := fun h => hc ((V_perm hs).2 (V_append.2 (Or.inl h)))
  have hdC : ¬ V C d := fun h => hd ((V_perm hs).2 (V_append.2 (Or.inl h)))
  refine ⟨C ++ [(z, c)], d, y, ?_, nyd.symm, ?_, ?_, ?_⟩
  · rw [List.append_assoc]; exact ht
  · intro h; rcases V_append.1 h with h | ⟨e, he, h⟩
    · exact hdC h
    · simp only [List.mem_singleton] at he; subst he
      rcases h with h | h
      · exact nzd h
      · exact hcd h
  · intro h; rcases V_append.1 h with h | ⟨e, he, h⟩
    · exact hyC h
    · simp only [List.mem_singleton] at he; subst he
      rcases h with h | h
      · exact hyz h.symm
      · exact nyc h.symm
  · refine Iso.trans (iso_subst (K' := [(z,y)]) c y hcC hyC ?_ ?_) (Iso.of_perm hs.symm)
    · rintro ⟨e, he, h⟩; simp only [List.mem_singleton] at he; subst he
      rcases h with h | h
      · exact hyz h.symm
      · exact nyc h.symm
    · simp [ren, sub, nzc]

/-- **The scheduler for the cut** (Table 1 of the paper): at an edge `ab` that contains a leaf, if there is a leaf;
    otherwise at any edge. -/
def CutMove (G H : Graph) : Prop := ∃ C a b c d, a ≠ b ∧ c ≠ d ∧ ¬ V G c ∧ ¬ V G d ∧
  G.Perm (C ++ [(a,b)]) ∧ H.Perm (C ++ [(a,c),(d,b)]) ∧ (HasLeaf G → degAt G a = 1 ∨ degAt G b = 1)

/-- what the comparison of results uses -/
def CutRel (G H : Graph) : Prop := Step cut G H ∧ (HasLeaf G → PlusEdge G H)

theorem CutMove.rel {G H : Graph} : CutMove G H → CutRel G H := by
  rintro ⟨C, a, b, c, d, hab, hcd, hc, hd, hs, ht, hl⟩
  refine ⟨cut_intro hab hcd hc hd hs ht, fun h => ?_⟩
  rcases hl h with h | h
  · exact plusEdge_tail hab hc hd hcd hs ht h
  · exact plusEdge_head hab.symm hc hd hcd hs ht h

theorem cut_total {G : Graph} (hG : Active cut G) : ∃ H, CutMove G H := by
  have hc : ¬ V G (top G) := fun h => by have := lt_top h; omega
  have hd : ¬ V G (top G + 1) := fun h => by have := lt_top h; omega
  have split : ∀ {x y : Nat}, (x,y) ∈ G → G.Perm (G.erase (x,y) ++ [(x,y)]) := fun h =>
    (List.perm_cons_erase h).trans (List.perm_append_comm (l₁ := [_]))
  by_cases hl : HasLeaf G
  · obtain ⟨y, hy⟩ := hl
    obtain ⟨z, hzy, hz⟩ := deg_one_edge hy
    rcases hz with hz | hz
    · exact ⟨_, _, y, z, _, _, hzy.symm, by omega, hc, hd, split hz, List.Perm.refl _, fun _ => Or.inl hy⟩
    · exact ⟨_, _, z, y, _, _, hzy, by omega, hc, hd, split hz, List.Perm.refl _, fun _ => Or.inr hy⟩
  · obtain ⟨H, h⟩ := hG
    obtain ⟨C, a, b, c, d, hab, hcd, hc, hd, hs, ht⟩ := cut_elim h
    exact ⟨H, C, a, b, c, d, hab, hcd, hc, hd, hs, ht, fun hh => absurd hh hl⟩

/-- Without leaves in the source, the leaves of the result are the two new vertices. -/
theorem cut_leaves {G H C : Graph} {a b c d : Nat} (hl : ¬ HasLeaf G) (hs : G.Perm (C ++ [(a,b)]))
    (ht : H.Perm (C ++ [(a,c),(d,b)])) {y : Nat} (hy : degAt H y = 1) : y = c ∨ y = d := by
  by_cases h1 : y = c
  · exact Or.inl h1
  · by_cases h2 : y = d
    · exact Or.inr h2
    · exfalso
      apply hl
      refine ⟨y, ?_⟩
      rw [degAt_perm hs, degAt_append, degAt_singleton]
      rw [degAt_perm ht, degAt_append, degAt_two] at hy
      have h1' : ¬ c = y := fun h => h1 h.symm
      have h2' : ¬ d = y := fun h => h2 h.symm
      simp only [h1', h2', ite_false] at hy
      omega

theorem cut_inj : ∀ G G' H H', CutRel G H → CutRel G' H' → Iso H H' → Iso G G' := by
  -- a source with a leaf and a source without a leaf never give the same result
  have mixed : ∀ {G G' H H' : Graph}, Step cut G' H' → HasLeaf G → PlusEdge G H → ¬ HasLeaf G' → Iso H H' → False := by
    rintro G G' H H' h' ⟨y, hy⟩ ⟨G1, p, q, hp, hpq, n1, n2, hi1⟩ hl' ⟨φ, hφ, hpφ⟩
    obtain ⟨C', a', b', c', d', _, _, _, _, hs', ht'⟩ := cut_elim h'
    obtain ⟨ψ, hψ, hpψ⟩ := hi1.symm
    have hyV : V G y := by
      by_cases hv : V G y
      · exact hv
      · rw [degAt_eq_zero hv] at hy; omega
    obtain ⟨hz, hzd⟩ := deg_iso hψ hpψ hyV
    have hV : ∀ v, V G1 v → V H v := fun v hv => (V_perm hp).2 (V_append.2 (Or.inl hv))
    have hVp : V H p := (V_perm hp).2 (V_append.2 (Or.inr ⟨(p,q), by simp, Or.inl rfl⟩))
    have hVq : V H q := (V_perm hp).2 (V_append.2 (Or.inr ⟨(p,q), by simp, Or.inr rfl⟩))
    have hzp : ψ y ≠ p := fun h => n1 (h ▸ hz)
    have hzq : ψ y ≠ q := fun h => n2 (h ▸ hz)
    have dp : degAt H p = 1 := by
      rw [degAt_perm hp, degAt_append, degAt_eq_zero n1, degAt_singleton]; simp [hpq.symm]
    have dq : degAt H q = 1 := by
      rw [degAt_perm hp, degAt_append, degAt_eq_zero n2, degAt_singleton]; simp [hpq]
    have dz : degAt H (ψ y) = 1 := by
      rw [degAt_perm hp, degAt_append, hzd, hy, degAt_singleton]; simp [hzp.symm, hzq.symm]
    have k1 := cut_leaves hl' hs' ht' ((deg_iso hφ hpφ hVp).2.trans dp)
    have k2 := cut_leaves hl' hs' ht' ((deg_iso hφ hpφ hVq).2.trans dq)
    have k3 := cut_leaves hl' hs' ht' ((deg_iso hφ hpφ (hV _ hz)).2.trans dz)
    have e1 : φ p ≠ φ q := fun h => hpq (hφ _ _ hVp hVq h)
    have e2 : φ (ψ y) ≠ φ p := fun h => hzp (hφ _ _ (hV _ hz) hVp h)
    have e3 : φ (ψ y) ≠ φ q := fun h => hzq (hφ _ _ (hV _ hz) hVq h)
    omega
  rintro G G' H H' ⟨h, hl⟩ ⟨h', hl'⟩ hi
  by_cases g : HasLeaf G <;> by_cases g' : HasLeaf G'
  · obtain ⟨G1, p, q, hp, hpq, n1, n2, hi1⟩ := hl g
    obtain ⟨G1', p', q', hp', hpq', n1', n2', hi1'⟩ := hl' g'
    have hE : Iso [(p',q')] [(p,q)] := by
      refine ⟨fun x => if x = p' then p else q, ?_, by simp [ren, hpq'.symm]⟩
      rintro x y ⟨e, he, hx⟩ ⟨e', he', hy⟩ hxy
      simp only [List.mem_singleton] at he he'; subst he; subst he'
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hpq'.symm, hpq, hpq.symm] at hxy ⊢
    have := cancel ((Iso.of_perm hp.symm).trans (hi.trans (Iso.of_perm hp'))) hE
      (by
        rintro v ⟨e, he, hv⟩; simp only [List.mem_singleton] at he; subst he
        rcases hv with rfl | rfl
        · exact n1
        · exact n2)
      (by
        rintro v ⟨e, he, hv⟩; simp only [List.mem_singleton] at he; subst he
        rcases hv with rfl | rfl
        · exact n1'
        · exact n2')
    exact hi1.symm.trans (this.trans hi1')
  · exact (mixed h' g (hl g) g' hi).elim
  · exact (mixed h g' (hl' g') g hi.symm).elim
  · obtain ⟨C, a, b, c, d, hab, hcd, hc, hd, hs, ht⟩ := cut_elim h
    obtain ⟨C', a', b', c', d', hab', hcd', hc', hd', hs', ht'⟩ := cut_elim h'
    obtain ⟨φ, hφ, hp⟩ := hi
    have cV : ∀ v, V C v → V G v := fun v hv => (V_perm hs).2 (V_append.2 (Or.inl hv))
    have cV' : ∀ v, V C' v → V G' v := fun v hv => (V_perm hs').2 (V_append.2 (Or.inl hv))
    have aG' : V G' a' := (V_perm hs').2 (V_append.2 (Or.inr ⟨(a',b'), by simp, Or.inl rfl⟩))
    have bG' : V G' b' := (V_perm hs').2 (V_append.2 (Or.inr ⟨(a',b'), by simp, Or.inr rfl⟩))
    have aG : V G a := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inl rfl⟩))
    have bG : V G b := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inr rfl⟩))
    have mac : (a,c) ∈ H := ht.mem_iff.2 (by simp)
    have mdb : (d,b) ∈ H := ht.mem_iff.2 (by simp)
    have nac : a ≠ c := fun h => hc (h ▸ aG)
    have nad : a ≠ d := fun h => hd (h ▸ aG)
    have nbc : b ≠ c := fun h => hc (h ▸ bG)
    have nbd : b ≠ d := fun h => hd (h ▸ bG)
    have dc : degAt H c = 1 := by
      rw [degAt_perm ht, degAt_append, degAt_eq_zero (fun h => hc (cV _ h)), degAt_two]; simp [nac, nbc, hcd.symm]
    have dd : degAt H d = 1 := by
      rw [degAt_perm ht, degAt_append, degAt_eq_zero (fun h => hd (cV _ h)), degAt_two]; simp [nad, nbd, hcd]
    have k1 := cut_leaves g' hs' ht' ((deg_iso hφ hp (V_snd mac)).2.trans dc)
    have k2 := cut_leaves g' hs' ht' ((deg_iso hφ hp (V_fst mdb)).2.trans dd)
    have i1 : (φ a, φ c) ∈ H' := hp.mem_iff.1 (List.mem_map.2 ⟨(a,c), mac, rfl⟩)
    have i2 : (φ d, φ b) ∈ H' := hp.mem_iff.1 (List.mem_map.2 ⟨(d,b), mdb, rfl⟩)
    have hH' : ∀ e, e ∈ H' → e ∈ C' ∨ e = (a',c') ∨ e = (d',b') := by
      intro e he; simpa using ht'.mem_iff.1 he
    have ec : φ c = c' ∧ φ a = a' := by
      rcases k1 with k1 | k1
      · refine ⟨k1, ?_⟩
        rcases hH' _ i1 with h | h | h
        · exact absurd (cV' _ (V_snd h)) (by rw [k1]; exact hc')
        · exact congrArg Prod.fst h
        · have := congrArg Prod.snd h; simp only [k1] at this
          exact absurd (this ▸ bG') hc'
      · rcases hH' _ i1 with h | h | h
        · exact absurd (cV' _ (V_snd h)) (by rw [k1]; exact hd')
        · have := congrArg Prod.snd h; simp only [k1] at this
          exact absurd this.symm hcd'
        · have := congrArg Prod.snd h; simp only [k1] at this
          exact absurd (this ▸ bG') hd'
    have ed : φ d = d' ∧ φ b = b' := by
      rcases k2 with k2 | k2
      · exact absurd (hφ _ _ (V_snd mac) (V_fst mdb) (ec.1.trans k2.symm)) hcd
      · refine ⟨k2, ?_⟩
        rcases hH' _ i2 with h | h | h
        · exact absurd (cV' _ (V_fst h)) (by rw [k2]; exact hd')
        · have := congrArg Prod.fst h; simp only [k2] at this
          exact absurd (this ▸ aG') hd'
        · exact congrArg Prod.snd h
    have hC : (C.map (ren φ)).Perm C' := by
      have h1 := (hp.symm.trans (ht.map (ren φ))).symm.trans ht'
      rw [List.map_append] at h1
      simp only [List.map_cons, List.map_nil, ren, ec.1, ec.2, ed.1, ed.2] at h1
      exact (List.perm_append_right_iff _).1 h1
    have sub : ∀ v, V G v → V H v := by
      intro v hv
      rcases V_append.1 ((V_perm hs).1 hv) with h | ⟨e, he, h⟩
      · exact (V_perm ht).2 (V_append.2 (Or.inl h))
      · simp only [List.mem_singleton] at he; subst he
        rcases h with h | h
        · exact h ▸ (V_fst mac : V H a)
        · exact h ▸ (V_snd mdb : V H b)
    refine ⟨φ, fun x y hx hy => hφ x y (sub x hx) (sub y hy), ?_⟩
    have h2 := hs.map (ren φ)
    rw [List.map_append] at h2
    simp only [List.map_cons, List.map_nil, ren, ec.2, ed.2] at h2
    exact h2.trans ((hC.append_right _).trans hs'.symm)

theorem cut_table : ReversibleUnder cut CutMove :=
  reversibleUnder _ (fun _ _ h => h.rel.1) (fun _ hG => cut_total hG) (fun _ _ _ _ h h' => cut_inj _ _ _ _ h.rel h'.rel)

theorem cut_reversible : ∃ s : Scheduler cut, s.Reversible := cut_table.exists

end Sched
