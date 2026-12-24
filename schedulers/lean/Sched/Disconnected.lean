/-
  Sched/Disconnected.lean -- what can happen if the left-hand side is not connected.

  (a) The rule  `(a→a)^m, b→c ⟹ b→c, b→d, d→x, d→a, d→a`  removes `m` loops from a vertex and attaches the vertex to a chain of
      "links".  All its runs halt, and for `m ≥ 5` it has fewer edges on the right than on the left.  Nevertheless it has a
      reversible scheduler: act at a link of the largest depth.
  (b) The rule  `a→b, c→d ⟹ a→b, c→e, f→d`  cuts an edge if there is another edge disjoint from it.  It has a reversible scheduler,
      but it is not locally invertible.
-/
import Sched.Connected
namespace Sched

/-! ### (a) a rule whose runs all halt -/

/-- a vertex `a` loses `m` loops and is attached to a chain at the edge `bc`:   (aa)^m bc -> bc bd dx da da -/
def fuel (m : Nat) : Rule := ⟨List.replicate m (0,0) ++ [(1,2)], [(1,2),(1,3),(3,4),(3,0),(3,0)]⟩

/-- the data of a step; the edge `bc` belongs to the context `C` -/
structure FData (m : Nat) (G H C : Graph) (a b c d x : Nat) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  dx : d ≠ x
  nd : ¬ V G d
  nx : ¬ V G x
  mem : (b,c) ∈ C
  src : G.Perm (C ++ List.replicate m (a,a))
  tgt : H.Perm (C ++ [(b,d),(d,x),(d,a),(d,a)])

theorem fuel_var {m i : Nat} (h : (fuel m).var i) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  rcases h with ⟨e, he, h⟩ | ⟨e, he, h⟩
  · rcases List.mem_append.1 he with he | he
    · rw [List.eq_of_mem_replicate he] at h; rcases h with h | h <;> exact Or.inl h.symm
    · rw [List.mem_singleton.1 he] at h; rcases h with h | h <;> simp only at h <;> omega
  · simp only [fuel, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> rcases h with h | h <;> simp only at h <;> omega

theorem fuel_lhs {m i : Nat} (h : V (fuel m).lhs i) : i ≤ 2 := by
  obtain ⟨e, he, h⟩ := h
  rcases List.mem_append.1 he with he | he
  · rw [List.eq_of_mem_replicate he] at h; rcases h with h | h <;> simp only at h <;> omega
  · rw [List.mem_singleton.1 he] at h; rcases h with h | h <;> simp only at h <;> omega

theorem fuel_elim {m : Nat} {G H : Graph} (h : Step (fuel m) G H) : ∃ C a b c d x, FData m G H C a b c d x := by
  obtain ⟨C, μ, h⟩ := h
  have v0 : V (fuel m).rhs 0 := ⟨(3,0), by simp [fuel], Or.inr rfl⟩
  have v1 : V (fuel m).rhs 1 := ⟨(1,2), by simp [fuel], Or.inl rfl⟩
  have v2 : V (fuel m).rhs 2 := ⟨(1,2), by simp [fuel], Or.inr rfl⟩
  have v3 : V (fuel m).rhs 3 := ⟨(3,4), by simp [fuel], Or.inl rfl⟩
  have v4 : V (fuel m).rhs 4 := ⟨(3,4), by simp [fuel], Or.inr rfl⟩
  have ne : ∀ i j, V (fuel m).rhs i → V (fuel m).rhs j → i ≠ j → μ i ≠ μ j := fun i j hi hj hij hh => hij (h.inj i j (Or.inr hi) (Or.inr hj) hh)
  have hs := h.src
  have ht := h.tgt
  simp only [fuel, List.map_append, List.map_replicate, List.map_cons, List.map_nil, ren] at hs ht
  refine ⟨(μ 1, μ 2) :: C, μ 0, μ 1, μ 2, μ 3, μ 4, ne _ _ v0 v1 (by omega), ne _ _ v0 v2 (by omega), ne _ _ v1 v2 (by omega), ne _ _ v3 v4 (by omega),
    h.new 3 ⟨v3, fun hh => by have := fuel_lhs hh; omega⟩, h.new 4 ⟨v4, fun hh => by have := fuel_lhs hh; omega⟩, List.mem_cons_self, hs.trans ?_, ht.trans ?_⟩
  · apply List.perm_iff_count.2; intro e
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  · apply List.perm_iff_count.2; intro e
    simp only [List.count_append, List.count_cons, List.count_nil]; omega

theorem FData.Va {m : Nat} (hm : 1 ≤ m) {G H C : Graph} {a b c d x : Nat} (h : FData m G H C a b c d x) : (a,a) ∈ G :=
  h.src.mem_iff.2 (List.mem_append.2 (Or.inr (List.mem_replicate.2 ⟨by omega, rfl⟩)))
theorem FData.CG {m : Nat} {G H C : Graph} {a b c d x : Nat} (h : FData m G H C a b c d x) {e : Edge} (he : e ∈ C) : e ∈ G :=
  h.src.mem_iff.2 (List.mem_append.2 (Or.inl he))
theorem FData.CH {m : Nat} {G H C : Graph} {a b c d x : Nat} (h : FData m G H C a b c d x) {e : Edge} (he : e ∈ C) : e ∈ H :=
  h.tgt.mem_iff.2 (List.mem_append.2 (Or.inl he))
theorem FData.memG {m : Nat} {G H C : Graph} {a b c d x : Nat} (h : FData m G H C a b c d x) {e : Edge} (he : e ∈ G) : e ∈ C ∨ e = (a,a) := by
  rcases List.mem_append.1 (h.src.mem_iff.1 he) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (List.eq_of_mem_replicate h1)
theorem FData.memH {m : Nat} {G H C : Graph} {a b c d x : Nat} (h : FData m G H C a b c d x) {e : Edge} (he : e ∈ H) :
    e ∈ C ∨ e = (b,d) ∨ e = (d,x) ∨ e = (d,a) := by
  rcases List.mem_append.1 (h.tgt.mem_iff.1 he) with h1 | h1
  · exact Or.inl h1
  · right; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inr h1)
theorem FData.VC {m : Nat} {G H C : Graph} {a b c d x : Nat} (h : FData m G H C a b c d x) {v : Nat} (hv : V C v) : V G v := by
  obtain ⟨e, he, hv⟩ := hv; exact ⟨e, h.CG he, hv⟩

theorem fuel_intro {m : Nat} (hm : 1 ≤ m) {G H C : Graph} {a b c d x : Nat} (h : FData m G H C a b c d x) : Step (fuel m) G H := by
  have Va : V G a := V_fst (h.Va hm)
  have Vb : V G b := V_fst (h.CG h.mem)
  have Vc : V G c := V_snd (h.CG h.mem)
  have e1 : a ≠ d := fun hh => h.nd (hh ▸ Va)
  have e2 : a ≠ x := fun hh => h.nx (hh ▸ Va)
  have e3 : b ≠ d := fun hh => h.nd (hh ▸ Vb)
  have e4 : b ≠ x := fun hh => h.nx (hh ▸ Vb)
  have e5 : c ≠ d := fun hh => h.nd (hh ▸ Vc)
  have e6 : c ≠ x := fun hh => h.nx (hh ▸ Vc)
  have f1 := h.ab; have f2 := h.ac; have f3 := h.bc; have f4 := h.dx
  let μ : Nat → Nat := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else x
  have hC : C.Perm ((b,c) :: C.erase (b,c)) := List.perm_cons_erase h.mem
  refine ⟨C.erase (b,c), μ, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    rcases fuel_var hi with rfl | rfl | rfl | rfl | rfl <;> rcases fuel_var hj with rfl | rfl | rfl | rfl | rfl <;>
      simp only [μ] at hij <;> simp at hij ⊢ <;> omega
  · intro i hi
    have h1 : ¬ i ≤ 2 := by
      intro h2
      apply hi.2
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨(0,0), List.mem_append.2 (Or.inl (List.mem_replicate.2 ⟨by omega, rfl⟩)), Or.inl rfl⟩
      · exact ⟨(1,2), List.mem_append.2 (Or.inr (by simp)), Or.inl rfl⟩
      · exact ⟨(1,2), List.mem_append.2 (Or.inr (by simp)), Or.inr rfl⟩
    rcases fuel_var (Or.inr hi.1) with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · exact h.nd
    · exact h.nx
  · refine h.src.trans ?_
    simp only [fuel, List.map_append, List.map_replicate, List.map_cons, List.map_nil, ren]
    apply List.perm_iff_count.2; intro e
    rw [List.count_append, hC.count_eq]
    simp only [μ, List.count_append, List.count_cons, List.count_nil, ite_true]
    simp; omega
  · refine h.tgt.trans ?_
    simp only [fuel, List.map_cons, List.map_nil, ren]
    apply List.perm_iff_count.2; intro e
    rw [List.count_append, hC.count_eq]
    simp only [μ, List.count_append, List.count_cons, List.count_nil, ite_true]
    simp; omega

/-! ### links and their depth -/

/-- no loop, exactly one edge in, and an edge to a leaf -/
def Lk (G : Graph) (v : Nat) : Prop := (v,v) ∉ G ∧ ind G v = 1 ∧ ∃ w, (v,w) ∈ G ∧ degAt G w = 1

/-- there are `k` different links, one before the other, that end in `v` -/
def Back (G : Graph) (k v : Nat) : Prop := ∃ p : Nat → Nat, p 0 = v ∧ (∀ i, i < k → Lk G (p i)) ∧
  (∀ i, i + 1 < k → (p (i+1), p i) ∈ G) ∧ ∀ i j, i < j → j < k → p i ≠ p j

theorem Lk.V {G : Graph} {v : Nat} (h : Lk G v) : V G v := by obtain ⟨_, _, w, hw, _⟩ := h; exact V_fst hw

theorem back_bounded {G : Graph} {k v : Nat} (h : Back G k v) : k ≤ (verts G).length := by
  obtain ⟨p, _, h1, _, h3⟩ := h
  have hlen := pigeonhole (fun a b : Nat => a = b) (fun a b : Nat => a = b) (verts G) ((List.range k).map p)
    (by
      rw [List.pairwise_map]
      exact (List.pairwise_lt_range).imp_of_mem (fun {a b} _ hb hab => h3 a b hab (List.mem_range.1 hb)))
    (by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact ⟨_, mem_verts.2 (h1 j (List.mem_range.1 hj)).V, rfl⟩)
    (fun a _ b _ n h1 h2 => h1.trans h2.symm)
  rwa [List.length_map, List.length_range] at hlen

theorem lk_map {G H : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H) {v : Nat} (h : Lk G v) : Lk H (φ v) := by
  have hv := h.V
  obtain ⟨h1, h2, w, h3, h4⟩ := h
  refine ⟨fun hh => h1 ?_, (ind_map hφ hp hv).trans h2, φ w, hp.mem_iff.1 (List.mem_map.2 ⟨_, h3, rfl⟩), (deg_iso hφ hp (V_snd h3)).2.trans h4⟩
  obtain ⟨e, he, hee⟩ := List.mem_map.1 (hp.mem_iff.2 hh)
  have a1 : e.1 = v := hφ _ _ (V_fst he) hv (congrArg Prod.fst hee)
  have a2 : e.2 = v := hφ _ _ (V_snd he) hv (congrArg Prod.snd hee)
  have : e = (v,v) := Prod.ext a1 a2
  exact this ▸ he

theorem back_map {G H : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H) {k v : Nat} (h : Back G k v) : Back H k (φ v) := by
  obtain ⟨p, h0, h1, h2, h3⟩ := h
  refine ⟨fun i => φ (p i), by simp only [h0], fun i hi => lk_map hφ hp (h1 i hi), fun i hi => hp.mem_iff.1 (List.mem_map.2 ⟨_, h2 i hi, rfl⟩), ?_⟩
  intro i j hij hj hh
  exact h3 i j hij hj (hφ _ _ (h1 i (by omega)).V (h1 j hj).V hh)

/-- `s` is the only link of the largest depth -/
def Champ (H : Graph) (s : Nat) : Prop := ∃ k, Lk H s ∧ Back H k s ∧ ∀ v j, Lk H v → v ≠ s → Back H j v → j < k

theorem champ_iso {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') {s s' : Nat}
    (h : Champ H s) (h' : Champ H' s') : φ s = s' := by
  obtain ⟨k, h1, h2, h3⟩ := h
  obtain ⟨k', h1', h2', h3'⟩ := h'
  obtain ⟨ψ, hψ, hpψ, i1, i2⟩ := iso_inverse hφ hp
  apply Classical.byContradiction
  intro hne
  have a1 := h3' _ _ (lk_map hφ hp h1) hne (back_map hφ hp h2)
  have a2 := h3 _ _ (lk_map hψ hpψ h1') (fun hh => hne (by rw [← hh]; exact (i2 _ h1'.V).1)) (back_map hψ hpψ h2')
  omega

/-! ### what a step does to the links -/

section
variable {m : Nat} {G H C : Graph} {a b c d x : Nat}

theorem ind_append (G H : Graph) (v : Nat) : ind (G ++ H) v = ind G v + ind H v := List.countP_append
theorem ind_perm {G H : Graph} (h : G.Perm H) (v : Nat) : ind G v = ind H v := h.countP_eq _

theorem two_ends {C : Graph} {b c v : Nat} (h1 : (b,c) ∈ C) (h2 : (v,b) ∈ C) : 2 ≤ degAt C b := by
  have a1 : 0 < C.countP (fun e => e.1 == b) := List.countP_pos_iff.2 ⟨_, h1, by simp⟩
  have a2 : 0 < C.countP (fun e => e.2 == b) := List.countP_pos_iff.2 ⟨_, h2, by simp⟩
  simp only [degAt]; omega

theorem FData.indG (h : FData m G H C a b c d x) {v : Nat} (hv : v ≠ a) : ind G v = ind C v := by
  rw [ind_perm h.src, ind_append]
  have : ind (List.replicate m (a,a)) v = 0 := by
    apply List.countP_eq_zero.2; intro e he hh
    rw [List.eq_of_mem_replicate he] at hh; exact hv (by simpa using hh : a = v).symm
  omega

theorem FData.indH (h : FData m G H C a b c d x) {v : Nat} (hv : v ≠ a) (hd : v ≠ d) (hx : v ≠ x) : ind H v = ind C v := by
  rw [ind_perm h.tgt, ind_append]
  have : ind [(b,d),(d,x),(d,a),(d,a)] v = 0 := by
    simp only [ind, List.countP_cons, List.countP_nil, beq_iff_eq, hv.symm, hd.symm, hx.symm, ite_false]
  omega

theorem FData.degG (h : FData m G H C a b c d x) {w : Nat} (hw : w ≠ a) : degAt G w = degAt C w := by
  rw [degAt_perm h.src, degAt_append]
  have : degAt (List.replicate m (a,a)) w = 0 := degAt_eq_zero (by
    rintro ⟨e, he, hh⟩; rw [List.eq_of_mem_replicate he] at hh; rcases hh with hh | hh <;> exact hw hh.symm)
  omega

theorem FData.degH (h : FData m G H C a b c d x) {w : Nat} (h1 : w ≠ a) (h2 : w ≠ b) (h3 : w ≠ d) (h4 : w ≠ x) : degAt H w = degAt C w := by
  rw [degAt_perm h.tgt, degAt_append]
  have : degAt [(b,d),(d,x),(d,a),(d,a)] w = 0 := degAt_eq_zero (by
    rintro ⟨e, he, hh⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rcases hh with hh | hh <;> simp only at hh <;> omega)
  omega

theorem FData.ne (hm : 1 ≤ m) (h : FData m G H C a b c d x) : a ≠ d ∧ a ≠ x ∧ b ≠ d ∧ b ≠ x := by
  have Va : V G a := V_fst (h.Va hm)
  have Vb : V G b := V_fst (h.CG h.mem)
  exact ⟨fun hh => h.nd (hh ▸ Va), fun hh => h.nx (hh ▸ Va), fun hh => h.nd (hh ▸ Vb), fun hh => h.nx (hh ▸ Vb)⟩

/-- links that are not the new vertex were links before -/
theorem lk_old (hm : 1 ≤ m) (h : FData m G H C a b c d x) {v : Nat} (hl : Lk H v) (hvd : v ≠ d) : Lk G v ∧ v ≠ a ∧ v ≠ x := by
  obtain ⟨n1, n2, n3, n4⟩ := h.ne hm
  obtain ⟨l1, l2, w, l3, l4⟩ := hl
  have va : v ≠ a := by
    rintro rfl
    rw [ind_perm h.tgt, ind_append] at l2
    have : ind [(b,d),(d,x),(d,v),(d,v)] v = 2 := by
      simp [ind, n1.symm, n2.symm]
    omega
  have vx : v ≠ x := by
    rintro rfl
    rcases h.memH l3 with h1 | h1 | h1 | h1
    · exact h.nx (h.VC (V_fst h1))
    · exact n4 (congrArg Prod.fst h1).symm
    · exact h.dx (congrArg Prod.fst h1).symm
    · exact h.dx (congrArg Prod.fst h1).symm
  have hw : (v,w) ∈ C := by
    rcases h.memH l3 with h1 | h1 | h1 | h1
    · exact h1
    · exfalso
      have e : w = d := congrArg Prod.snd h1
      subst e
      have a1 : 0 < H.countP (fun e => e.1 == w) := List.countP_pos_iff.2 ⟨(w,x), h.tgt.mem_iff.2 (by simp), by simp⟩
      have a2 : 0 < H.countP (fun e => e.2 == w) := List.countP_pos_iff.2 ⟨(b,w), h.tgt.mem_iff.2 (by simp), by simp⟩
      simp only [degAt] at l4; omega
    · exact absurd (congrArg Prod.fst h1) hvd
    · exact absurd (congrArg Prod.fst h1) hvd
  have Vw : V G w := h.VC (V_snd hw)
  have wd : w ≠ d := fun hh => h.nd (hh ▸ Vw)
  have wx : w ≠ x := fun hh => h.nx (hh ▸ Vw)
  have wa : w ≠ a := by
    rintro rfl
    rw [degAt_perm h.tgt, degAt_append] at l4
    have a3 : 0 < degAt C w := degAt_pos (V_snd hw)
    have a4 : 0 < degAt [(b,d),(d,x),(d,w),(d,w)] w := degAt_pos ⟨(d,w), by simp, Or.inr rfl⟩
    omega
  have wb : w ≠ b := by
    rintro rfl
    have := two_ends h.mem hw
    rw [degAt_perm h.tgt, degAt_append] at l4; omega
  refine ⟨⟨fun hh => ?_, ?_, w, h.CG hw, ?_⟩, va, vx⟩
  · rcases h.memG hh with h1 | h1
    · exact l1 (h.CH h1)
    · exact va (congrArg Prod.fst h1)
  · rw [h.indG va, ← h.indH va hvd vx]; exact l2
  · rw [h.degG wa, ← h.degH wa wb wd wx]; exact l4

/-- links remain links -/
theorem lk_new (hm : 1 ≤ m) (h : FData m G H C a b c d x) {v : Nat} (hl : Lk G v) : Lk H v ∧ v ≠ a ∧ v ≠ d ∧ v ≠ x := by
  obtain ⟨n1, n2, n3, n4⟩ := h.ne hm
  have hV := hl.V
  obtain ⟨l1, l2, w, l3, l4⟩ := hl
  have va : v ≠ a := by rintro rfl; exact l1 (h.Va hm)
  have vd : v ≠ d := fun hh => h.nd (hh ▸ hV)
  have vx : v ≠ x := fun hh => h.nx (hh ▸ hV)
  have hw : (v,w) ∈ C := by
    rcases h.memG l3 with h1 | h1
    · exact h1
    · exact absurd (congrArg Prod.fst h1) va
  have Vw : V G w := h.VC (V_snd hw)
  have wd : w ≠ d := fun hh => h.nd (hh ▸ Vw)
  have wx : w ≠ x := fun hh => h.nx (hh ▸ Vw)
  have wa : w ≠ a := by
    rintro rfl
    have := two_ends (h.Va hm) (h.Va hm); omega
  have wb : w ≠ b := by
    rintro rfl
    have := two_ends (h.CG h.mem) l3; omega
  refine ⟨⟨fun hh => ?_, ?_, w, h.CH hw, ?_⟩, va, vd, vx⟩
  · rcases h.memH hh with h1 | h1 | h1 | h1
    · exact l1 (h.CG h1)
    · exact vd (congrArg Prod.snd h1)
    · exact vd (congrArg Prod.fst h1)
    · exact vd (congrArg Prod.fst h1)
  · rw [h.indH va vd vx, ← h.indG va]; exact l2
  · rw [h.degH wa wb wd wx, ← h.degG wa]; exact l4

theorem lk_d (hm : 1 ≤ m) (h : FData m G H C a b c d x) : Lk H d := by
  obtain ⟨n1, n2, n3, n4⟩ := h.ne hm
  have nCd : ¬ V C d := fun hh => h.nd (h.VC hh)
  have nCx : ¬ V C x := fun hh => h.nx (h.VC hh)
  refine ⟨fun hh => ?_, ?_, x, h.tgt.mem_iff.2 (by simp), ?_⟩
  · rcases h.memH hh with h1 | h1 | h1 | h1
    · exact nCd (V_fst h1)
    · exact n3 (congrArg Prod.fst h1).symm
    · exact h.dx (congrArg Prod.snd h1)
    · exact n1 (congrArg Prod.snd h1).symm
  · rw [ind_perm h.tgt, ind_append]
    have h1 : ind C d = 0 := by
      apply List.countP_eq_zero.2; intro e he hh; exact nCd ⟨e, he, Or.inr (by simpa using hh)⟩
    have h2 : ind [(b,d),(d,x),(d,a),(d,a)] d = 1 := by simp [ind, h.dx.symm, n1]
    omega
  · rw [degAt_perm h.tgt, degAt_append, degAt_eq_zero nCx]
    simp [degAt, h.dx, n2, n4]

theorem back_d (hm : 1 ≤ m) (h : FData m G H C a b c d x) {k : Nat} (hb : Back G k b) : Back H (k+1) d := by
  obtain ⟨p, h0, h1, h2, h3⟩ := hb
  refine ⟨fun i => match i with | 0 => d | i+1 => p i, rfl, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact lk_d hm h
    | succ i => exact (lk_new hm h (h1 i (by omega))).1
  · intro i hi
    cases i with
    | zero => simp only [h0]; exact h.tgt.mem_iff.2 (by simp)
    | succ i =>
      rcases h.memG (h2 i (by omega)) with h4 | h4
      · exact h.CH h4
      · exact absurd (congrArg Prod.snd h4) (lk_new hm h (h1 i (by omega))).2.1
  · intro i j hij hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact fun hh => (lk_new hm h (h1 j (by omega))).2.2.1 hh.symm
      | succ i => exact h3 i j (by omega) (by omega)

theorem back_old (hm : 1 ≤ m) (h : FData m G H C a b c d x) {j v : Nat} (hvd : v ≠ d) (hb : Back H j v) : Back G j v := by
  obtain ⟨n1, n2, n3, n4⟩ := h.ne hm
  obtain ⟨p, h0, h1, h2, h3⟩ := hb
  have nCd : ¬ V C d := fun hh => h.nd (h.VC hh)
  have nd : ∀ i, i < j → p i ≠ d := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact hvd
    | succ i ih =>
      intro hi hh
      have h4 := ih (by omega)
      obtain ⟨_, h5, h6⟩ := lk_old hm h (h1 i (by omega)) h4
      have h7 := h2 i hi
      rw [hh] at h7
      rcases h.memH h7 with h8 | h8 | h8 | h8
      · exact nCd (V_fst h8)
      · exact n3 (congrArg Prod.fst h8).symm
      · exact h6 (congrArg Prod.snd h8)
      · exact h5 (congrArg Prod.snd h8)
  refine ⟨p, h0, fun i hi => (lk_old hm h (h1 i hi) (nd i hi)).1, ?_, h3⟩
  intro i hi
  rcases h.memH (h2 i hi) with h8 | h8 | h8 | h8
  · exact h.CG h8
  · exact absurd (congrArg Prod.snd h8) (nd i (by omega))
  · exact absurd (congrArg Prod.fst h8) (nd (i+1) hi)
  · exact absurd (congrArg Prod.fst h8) (nd (i+1) hi)
end

/-- **The scheduler.**  If there is a link, `b` is a link of the largest depth; otherwise act anywhere. -/
def FuelMove (m : Nat) (G H : Graph) : Prop := ∃ C a b c d x, FData m G H C a b c d x ∧
  ((∃ v, Lk G v) → Lk G b ∧ ∃ k, Back G k b ∧ ∀ v j, Lk G v → Back G j v → j ≤ k)

theorem fuel_total {m : Nat} (hm : 1 ≤ m) {G : Graph} (hG : Active (fuel m) G) : ∃ H, FuelMove m G H := by
  obtain ⟨H, h⟩ := hG
  obtain ⟨C, a, b, c, d, x, h⟩ := fuel_elim h
  by_cases hl : ∃ v, Lk G v
  · obtain ⟨v, hv⟩ := hl
    obtain ⟨k, ⟨b', hb', hk⟩, hmax⟩ := exists_max (P := fun k => ∃ v, Lk G v ∧ Back G k v)
      ⟨0, v, hv, fun _ => v, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _), fun i j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (verts G).length (fun n ⟨_, _, h⟩ => back_bounded h)
    have hb'' := hb'
    obtain ⟨l1, _, c', l3, l4⟩ := hb''
    have ab : a ≠ b' := by rintro rfl; exact l1 (h.Va hm)
    have ac : a ≠ c' := by rintro rfl; have := two_ends (h.Va hm) (h.Va hm); omega
    have bc : b' ≠ c' := by rintro rfl; exact l1 l3
    have hC : (b',c') ∈ C := by
      rcases h.memG l3 with h1 | h1
      · exact h1
      · exact absurd (congrArg Prod.fst h1).symm ab
    exact ⟨_, C, a, b', c', d, x, ⟨ab, ac, bc, h.dx, h.nd, h.nx, hC, h.src, List.Perm.refl _⟩, fun _ => ⟨hb', k, hk, fun v j h1 h2 => hmax j ⟨v, h1, h2⟩⟩⟩
  · exact ⟨H, C, a, b, c, d, x, h, fun hh => absurd hh hl⟩

theorem fuel_champ {m : Nat} (hm : 1 ≤ m) {G H C : Graph} {a b c d x : Nat} (h : FData m G H C a b c d x)
    (hb : (∃ v, Lk G v) → Lk G b ∧ ∃ k, Back G k b ∧ ∀ v j, Lk G v → Back G j v → j ≤ k) : Champ H d := by
  by_cases hl : ∃ v, Lk G v
  · obtain ⟨_, k, h1, h2⟩ := hb hl
    refine ⟨k+1, lk_d hm h, back_d hm h h1, fun v j h3 h4 h5 => ?_⟩
    have := h2 v j (lk_old hm h h3 h4).1 (back_old hm h h4 h5); omega
  · refine ⟨1, lk_d hm h, back_d hm h (k := 0) ⟨fun _ => b, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _), fun i j _ hj => absurd hj (Nat.not_lt_zero _)⟩, fun v j h3 h4 _ => ?_⟩
    exact absurd ⟨v, (lk_old hm h h3 h4).1⟩ hl

theorem fuel_inj {m : Nat} (hm : 1 ≤ m) : ∀ G G' H H', FuelMove m G H → FuelMove m G' H' → Iso H H' → Iso G G' := by
  rintro G G' H H' ⟨C, a, b, c, d, x, h, hb⟩ ⟨C', a', b', c', d', x', h', hb'⟩ ⟨φ, hφ, hp⟩
  have hd : φ d = d' := champ_iso hφ hp (fuel_champ hm h hb) (fuel_champ hm h' hb')
  obtain ⟨n1, n2, n3, n4⟩ := h.ne hm
  obtain ⟨n1', n2', n3', n4'⟩ := h'.ne hm
  have nCd' : ¬ V C' d' := fun hh => h'.nd (h'.VC hh)
  have mbd : (b,d) ∈ H := h.tgt.mem_iff.2 (by simp)
  have mdx : (d,x) ∈ H := h.tgt.mem_iff.2 (by simp)
  have mda : (d,a) ∈ H := h.tgt.mem_iff.2 (by simp)
  have im : ∀ {e : Edge}, e ∈ H → ren φ e ∈ H' := fun he => hp.mem_iff.1 (List.mem_map.2 ⟨_, he, rfl⟩)
  have eb : φ b = b' := by
    have h1 := im mbd
    simp only [ren, hd] at h1
    rcases h'.memH h1 with h2 | h2 | h2 | h2
    · exact absurd (V_snd h2) nCd'
    · exact congrArg Prod.fst h2
    · exact absurd (congrArg Prod.snd h2) h'.dx
    · exact absurd (congrArg Prod.snd h2).symm n1'
  have out : ∀ y, (d,y) ∈ H → φ y = x' ∨ φ y = a' := by
    intro y hy
    have h1 := im hy
    simp only [ren, hd] at h1
    rcases h'.memH h1 with h2 | h2 | h2 | h2
    · exact absurd (V_fst h2) nCd'
    · exact absurd (congrArg Prod.fst h2).symm n3'
    · exact Or.inl (congrArg Prod.snd h2)
    · exact Or.inr (congrArg Prod.snd h2)
  have ea : φ a = a' := by
    rcases out a mda with h1 | h1
    · exfalso
      have h2 : H'.count (ren φ (d,a)) = H.count (d,a) := by
        rw [← hp.count_eq]; exact count_map_ren hφ (d,a) ⟨V_fst mda, V_snd mda⟩ _ (fun _ h => h)
      have h3 : H.count (d,a) = C.count (d,a) + 2 := by
        rw [h.tgt.count_eq, List.count_append]
        simp [n3, n2.symm]
      have h4 : H'.count (d',x') = 1 := by
        rw [h'.tgt.count_eq, List.count_append, List.count_eq_zero_of_not_mem (fun hh => nCd' (V_fst hh))]
        simp [n3', n2']
      simp only [ren, hd, h1] at h2
      omega
    · exact h1
  have ex : φ x = x' := by
    rcases out x mdx with h1 | h1
    · exact h1
    · exact absurd (hφ _ _ (V_snd mda) (V_snd mdx) (ea.trans h1.symm)) n2
  have hC : (C.map (ren φ)).Perm C' := by
    have h1 := ((h.tgt.map (ren φ)).symm.trans hp).trans h'.tgt
    rw [List.map_append] at h1
    simp only [List.map_cons, List.map_nil, ren, hd, eb, ea, ex] at h1
    exact (List.perm_append_right_iff _).1 h1
  refine ⟨φ, fun u v hu hv => hφ u v ?_ ?_, ?_⟩
  · rcases V_append.1 ((V_perm h.src).1 hu) with h1 | ⟨e, he, h1⟩
    · exact (V_perm h.tgt).2 (V_append.2 (Or.inl h1))
    · rw [List.eq_of_mem_replicate he] at h1
      rcases h1 with rfl | rfl <;> exact (V_snd mda : V H a)
  · rcases V_append.1 ((V_perm h.src).1 hv) with h1 | ⟨e, he, h1⟩
    · exact (V_perm h.tgt).2 (V_append.2 (Or.inl h1))
    · rw [List.eq_of_mem_replicate he] at h1
      rcases h1 with rfl | rfl <;> exact (V_snd mda : V H a)
  · have h2 := h.src.map (ren φ)
    rw [List.map_append, List.map_replicate] at h2
    simp only [ren, ea] at h2
    exact h2.trans ((hC.append_right _).trans h'.src.symm)

/-- **The rule  (aa)^m bc -> bc bd dx da da  has a reversible scheduler.** -/
theorem fuel_reversible {m : Nat} (hm : 1 ≤ m) : ReversibleUnder (fuel m) (FuelMove m) :=
  reversibleUnder _ (fun _ _ ⟨_, _, _, _, _, _, h, _⟩ => fuel_intro hm h) (fun _ hG => fuel_total hm hG) (fuel_inj hm)

/-- **All its runs halt.** -/
theorem fuel_halts {m : Nat} (hm : 1 ≤ m) (G : Graph) : Halts (fuel m) G := by
  refine halts_of_measure (cnt true) (fun G H hs => ?_) G
  obtain ⟨C, a, b, c, d, x, h⟩ := fuel_elim hs
  obtain ⟨n1, n2, n3, n4⟩ := h.ne hm
  rw [cnt_perm h.src, cnt_perm h.tgt, cnt_append, cnt_append]
  have h1 : cnt true (List.replicate m (a,a)) = m := by
    simp [cnt, List.countP_replicate]
  have h2 : cnt true [(b,d),(d,x),(d,a),(d,a)] = 0 := by
    simp [cnt, n3, h.dx, n1.symm]
  omega

/-- Theorem 3(a) and Corollary 1 fail for disconnected left-hand sides: -/
theorem halting_and_reversible : (∀ G, Halts (fuel 1) G) ∧ ∃ s : Scheduler (fuel 1), s.Reversible :=
  ⟨fuel_halts (by omega), (fuel_reversible (by omega)).exists⟩
theorem losing_edges_and_reversible : (fuel 5).rhs.length < (fuel 5).lhs.length ∧ ∃ s : Scheduler (fuel 5), s.Reversible :=
  ⟨by decide, (fuel_reversible (by omega)).exists⟩

/-! ### (b) a rule without a local inverse -/

/-- cut the edge `cd`, provided that there is an edge `ab` disjoint from it:  ab cd -> ab ce fd -/
def catCut : Rule := ⟨[(0,1),(2,3)], [(0,1),(2,4),(5,3)]⟩

def CatMove (G H : Graph) : Prop := Step catCut G H ∧ CutMove G H

def mk6 (p q a b c d : Nat) (x : Nat) : Nat :=
  if x = 0 then p else if x = 1 then q else if x = 2 then a else if x = 3 then b else if x = 4 then c else d

theorem catCut_elim {G H : Graph} (h : Step catCut G H) : ∃ C p q a b c d, p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧ a ≠ b ∧ c ≠ d ∧
    ¬ V G c ∧ ¬ V G d ∧ G.Perm (C ++ [(p,q),(a,b)]) ∧ H.Perm (C ++ [(p,q),(a,c),(d,b)]) := by
  obtain ⟨C, m, h⟩ := h
  have v0 : catCut.var 0 := Or.inl ⟨(0,1), by simp [catCut], Or.inl rfl⟩
  have v1 : catCut.var 1 := Or.inl ⟨(0,1), by simp [catCut], Or.inr rfl⟩
  have v2 : catCut.var 2 := Or.inl ⟨(2,3), by simp [catCut], Or.inl rfl⟩
  have v3 : catCut.var 3 := Or.inl ⟨(2,3), by simp [catCut], Or.inr rfl⟩
  have w4 : V catCut.rhs 4 := ⟨(2,4), by simp [catCut], Or.inr rfl⟩
  have w5 : V catCut.rhs 5 := ⟨(5,3), by simp [catCut], Or.inl rfl⟩
  have n4 : ¬ V catCut.lhs 4 := by rintro ⟨e, he, hv⟩; simp [catCut] at he; rcases he with rfl | rfl <;> simp at hv
  have n5 : ¬ V catCut.lhs 5 := by rintro ⟨e, he, hv⟩; simp [catCut] at he; rcases he with rfl | rfl <;> simp at hv
  have ne : ∀ x y, catCut.var x → catCut.var y → x ≠ y → m x ≠ m y := fun x y hx hy hxy hh => hxy (h.inj x y hx hy hh)
  exact ⟨C, m 0, m 1, m 2, m 3, m 4, m 5, ne _ _ v0 v1 (by omega), ne _ _ v0 v2 (by omega), ne _ _ v0 v3 (by omega),
    ne _ _ v1 v2 (by omega), ne _ _ v1 v3 (by omega), ne _ _ v2 v3 (by omega), ne _ _ (Or.inr w4) (Or.inr w5) (by omega),
    h.new 4 ⟨w4, n4⟩, h.new 5 ⟨w5, n5⟩, h.src, h.tgt⟩

theorem catCut_intro {G H C : Graph} {p q a b c d : Nat} (h1 : p ≠ q) (h2 : p ≠ a) (h3 : p ≠ b) (h4 : q ≠ a) (h5 : q ≠ b) (h6 : a ≠ b)
    (hcd : c ≠ d) (hc : ¬ V G c) (hd : ¬ V G d) (hs : G.Perm (C ++ [(p,q),(a,b)])) (ht : H.Perm (C ++ [(p,q),(a,c),(d,b)])) : Step catCut G H := by
  have mem : ∀ x, x = p ∨ x = q ∨ x = a ∨ x = b → V G x := by
    intro x hx
    refine (V_perm hs).2 (V_append.2 (Or.inr ?_))
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨(x,q), by simp, Or.inl rfl⟩
    · exact ⟨(p,x), by simp, Or.inr rfl⟩
    · exact ⟨(x,b), by simp, Or.inl rfl⟩
    · exact ⟨(a,x), by simp, Or.inr rfl⟩
  have c1 : p ≠ c := fun h => hc (h ▸ mem p (by simp))
  have c2 : q ≠ c := fun h => hc (h ▸ mem q (by simp))
  have c3 : a ≠ c := fun h => hc (h ▸ mem a (by simp))
  have c4 : b ≠ c := fun h => hc (h ▸ mem b (by simp))
  have d1 : p ≠ d := fun h => hd (h ▸ mem p (by simp))
  have d2 : q ≠ d := fun h => hd (h ▸ mem q (by simp))
  have d3 : a ≠ d := fun h => hd (h ▸ mem a (by simp))
  have d4 : b ≠ d := fun h => hd (h ▸ mem b (by simp))
  refine step_intro (C := C) (mk6 p q a b c d) [0,1,2,3] [4,5] (by decide) (by decide) (by decide) ?_ ?_ hs ht
  · intro x hx y hy hxy
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mk6] at hxy ⊢ <;> omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hc
    · exact hd

theorem split_two {G : Graph} {e f : Edge} (he : e ∈ G) (hf : f ∈ G) (hne : f ≠ e) : ∃ C, G.Perm (C ++ [e, f]) := by
  refine ⟨(G.erase e).erase f, ?_⟩
  have h1 := List.perm_cons_erase he
  have h2 := List.perm_cons_erase ((List.mem_erase_of_ne hne).2 hf)
  exact h1.trans ((h2.cons e).trans (List.perm_append_comm (l₁ := [e, f])))

/-- a vertex of degree one lies on one edge only -/
theorem leaf_edge {G : Graph} {y : Nat} (hy : degAt G y = 1) {e f : Edge} (he : e ∈ G) (hf : f ∈ G)
    (h1 : e.1 = y ∨ e.2 = y) (h2 : f.1 = y ∨ f.2 = y) : e = f := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨C, hC⟩ := split_two he hf (fun h => hne h.symm)
  have hp : ∀ d : Edge, (d.1 = y ∨ d.2 = y) → 0 < degAt [d] y := by
    intro d hd; exact degAt_pos ⟨d, by simp, hd⟩
  have h3 : degAt G y = degAt C y + (degAt [e] y + degAt [f] y) := by
    rw [degAt_perm hC, degAt_append]
    have : [e, f] = [e] ++ [f] := rfl
    rw [this, degAt_append]
  have := hp e h1; have := hp f h2; omega

theorem cat_total {G : Graph} (hG : Active catCut G) : ∃ H, CatMove G H := by
  obtain ⟨H, h⟩ := hG
  obtain ⟨C, p, q, a, b, c, d, h1, h2, h3, h4, h5, h6, hcd, hc, hd, hs, ht⟩ := catCut_elim h
  have e1 : (p,q) ∈ G := hs.mem_iff.2 (by simp)
  have e2 : (a,b) ∈ G := hs.mem_iff.2 (by simp)
  by_cases hl : HasLeaf G
  · obtain ⟨y, hy⟩ := hl
    obtain ⟨z, hzy, hz⟩ := deg_one_edge hy
    -- one of the two disjoint edges avoids `z`, and then it avoids the leaf `y` as well
    have key : ∃ u v, u ≠ v ∧ (u,v) ∈ G ∧ u ≠ y ∧ u ≠ z ∧ v ≠ y ∧ v ≠ z := by
      have go : ∀ u v, u ≠ v → (u,v) ∈ G → u ≠ z → v ≠ z → ∃ u v, u ≠ v ∧ (u,v) ∈ G ∧ u ≠ y ∧ u ≠ z ∧ v ≠ y ∧ v ≠ z := by
        intro u v huv hm hu hv
        have nl : ¬ (u = y ∨ v = y) := by
          intro hh
          rcases hz with hz | hz
          · have := leaf_edge hy hm hz hh (Or.inl rfl)
            exact hv (congrArg Prod.snd this)
          · have := leaf_edge hy hm hz hh (Or.inr rfl)
            exact hu (congrArg Prod.fst this)
        exact ⟨u, v, huv, hm, fun h => nl (Or.inl h), hu, fun h => nl (Or.inr h), hv⟩
      by_cases k : p = z ∨ q = z
      · refine go a b h6 e2 ?_ ?_
        · rintro rfl; rcases k with k | k; exact h2 k; exact h4 k
        · rintro rfl; rcases k with k | k; exact h3 k; exact h5 k
      · exact go p q h1 e1 (fun h => k (Or.inl h)) (fun h => k (Or.inr h))
    obtain ⟨u, v, huv, hm, uy, uz, vy, vz⟩ := key
    rcases hz with hz | hz
    · obtain ⟨D, hD⟩ := split_two hm hz (fun h => uy (congrArg Prod.fst h).symm)
      refine ⟨D ++ [(u,v),(y,c),(d,z)], catCut_intro huv uy uz vy vz hzy.symm hcd hc hd hD (List.Perm.refl _), D ++ [(u,v)], y, z, c, d, hzy.symm, hcd, hc, hd, ?_, ?_, fun _ => Or.inl hy⟩
      · simpa using hD
      · simp
    · obtain ⟨D, hD⟩ := split_two hm hz (fun h => uz (congrArg Prod.fst h).symm)
      refine ⟨D ++ [(u,v),(z,c),(d,y)], catCut_intro huv uz uy vz vy hzy hcd hc hd hD (List.Perm.refl _), D ++ [(u,v)], z, y, c, d, hzy, hcd, hc, hd, ?_, ?_, fun _ => Or.inr hy⟩
      · simpa using hD
      · simp
  · refine ⟨H, h, C ++ [(p,q)], a, b, c, d, h6, hcd, hc, hd, ?_, ?_, fun hh => absurd hh hl⟩
    · simpa using hs
    · simpa using ht

/-- The rule  ab cd -> ab ce fd  has a reversible scheduler. -/
theorem catCut_reversible : ReversibleUnder catCut CatMove :=
  reversibleUnder _ (fun _ _ h => h.1) (fun _ hG => cat_total hG) (fun _ _ _ _ h h' => cut_inj _ _ _ _ h.2.rel h'.2.rel)

/-- the definition of Sect. 2: the result of a step and its place determine the graph before the step -/
def LocallyInvertible (r : Rule) : Prop := ∀ G G' H C C' m m', StepAt r G H C m → StepAt r G' H C' m' →
  (r.rhs.map (ren m)).Perm (r.rhs.map (ren m')) → Iso G G'

theorem catCut_not_locallyInvertible : ¬ LocallyInvertible catCut := by
  intro hall
  let K : Graph := [(1,1),(3,3),(3,3),(6,6),(6,6),(6,6)]
  have inj : ∀ m : Nat → Nat, (∀ x ∈ [0,1,2,3,4,5], ∀ y ∈ [0,1,2,3,4,5], m x = m y → x = y) → InjOn m catCut.var := by
    intro m hm x y hx hy hxy
    have hv : ∀ z, catCut.var z → z ∈ [0,1,2,3,4,5] := by
      rintro z (⟨e, he, hz⟩ | ⟨e, he, hz⟩) <;> simp only [catCut, List.mem_cons, List.not_mem_nil, or_false] at he
      · rcases he with rfl | rfl <;> rcases hz with rfl | rfl <;> simp
      · rcases he with rfl | rfl | rfl <;> rcases hz with rfl | rfl <;> simp
    exact hm x (hv x hx) y (hv y hy) hxy
  have fr : ∀ x, catCut.fresh x → x = 4 ∨ x = 5 := by
    rintro x ⟨⟨e, he, hz⟩, hn⟩
    simp only [catCut, List.mem_cons, List.not_mem_nil, or_false] at he
    have old : ∀ y ∈ [0,1,2,3], V catCut.lhs y := by
      intro y hy
      have : y ∈ verts catCut.lhs := by
        have h : (verts catCut.lhs) = [0,1,2,3] := by decide
        rw [h]; exact hy
      exact mem_verts.1 this
    rcases he with rfl | rfl | rfl <;> rcases hz with rfl | rfl
    · exact absurd (old 0 (by simp)) hn
    · exact absurd (old 1 (by simp)) hn
    · exact absurd (old 2 (by simp)) hn
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (old 3 (by simp)) hn
  have nV : ∀ (G : Graph) (v : Nat), (verts G).contains v = false → ¬ V G v := by
    intro G v h hv
    have := contains_verts.2 hv; rw [h] at this; cases this
  have s1 : StepAt catCut (K ++ [(1,2),(3,6)]) (K ++ [(1,2),(3,4),(5,6)]) K (mk6 1 2 3 6 4 5) := by
    refine ⟨inj _ (by decide), ?_, by decide, by decide⟩
    intro x hx; rcases fr x hx with rfl | rfl <;> exact nV _ _ (by decide)
  have s2 : StepAt catCut (K ++ [(3,4),(1,6)]) (K ++ [(1,2),(3,4),(5,6)]) K (mk6 3 4 1 6 2 5) := by
    refine ⟨inj _ (by decide), ?_, by decide, by decide⟩
    intro x hx; rcases fr x hx with rfl | rfl <;> exact nV _ _ (by decide)
  have h := hall _ _ _ _ _ _ _ s1 s2 (by decide)
  have : ¬ Iso (K ++ [(1,2),(3,6)]) (K ++ [(3,4),(1,6)]) := by rw [← isoB_iff]; decide
  exact this h

end Sched
