/-
  Sched/Splice.lean -- the splice rule  `a→a, b→c ⟹ a→b, c→a`  merges unboundedly many graphs, whatever the scheduler.

  `T n k j` is a graph with `k^2 (k + 2n - 1) + j` edges: a centre, `k^2` outer vertices of pairwise different types, and one more outer
  vertex that takes the remaining `j` edges.  Undoing `n` steps at different places gives as many graphs as there are multisets of `n`
  ordered pairs of different outer vertices.  They are pairwise non-isomorphic, and all runs from them reach `T n k j` after `n` steps.
-/
import Sched.Graded
namespace Sched

/-! ### runs -/

/-- `n` steps lead from `G` to `H` -/
def Steps (r : Rule) : Nat → Graph → Graph → Prop
  | 0, G, H => H = G
  | n + 1, G, H => ∃ K, Step r G K ∧ Steps r n K H

theorem steps_succ {r : Rule} : ∀ {n : Nat} {G K H : Graph}, Steps r n G K → Step r K H → Steps r (n + 1) G H
  | 0, _, _, _, h, hs => by subst h; exact ⟨_, hs, rfl⟩
  | _ + 1, _, _, _, ⟨M, h1, h2⟩, hs => ⟨M, h1, steps_succ h2 hs⟩

/-! ### undoing several steps -/

/-- All edges of `T` have exactly one end at the centre `0`. -/
def StarLike (T : Graph) : Prop := ∀ e ∈ T, (e.1 = 0 ∧ e.2 ≠ 0) ∨ (e.1 ≠ 0 ∧ e.2 = 0)

/-- ordered pairs `(c, b)` of different outer vertices -/
def Outer (P : Graph) : Prop := ∀ p ∈ P, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2

/-- the paths `c → 0 → b` for all `(c, b)` in `P`, and further edges `D` -/
def spliced (D P : Graph) : Graph := D ++ P.flatMap (fun p => [(p.1, 0), (0, p.2)])

/-- Undo the splice at all these paths: a loop at the centre and an edge `b → c` for each of them. -/
def unspliced (D P : Graph) : Graph := List.replicate P.length (0,0) ++ (P.map swap ++ D)

theorem swap_swap (e : Edge) : swap (swap e) = e := rfl

/-- take the pair `p` out of `P` -/
theorem unspliced_split {D P : Graph} {p : Edge} (hp : p ∈ P) :
    (unspliced D P).Perm (unspliced D (P.erase p) ++ [(0,0), (p.2, p.1)]) := by
  have h1 := List.perm_cons_erase hp
  have h2 : P.length = (P.erase p).length + 1 := h1.length_eq
  unfold unspliced
  rw [h2, List.replicate_succ]
  apply List.perm_iff_count.2; intro e
  have h3 := (h1.map swap).count_eq e
  rw [List.map_cons, List.count_cons, show swap p = (p.2, p.1) from rfl] at h3
  simp only [List.count_append, List.count_cons, List.count_nil, h3]; omega

theorem unspliced_move {D P : Graph} (d : Graph) : (unspliced D P ++ d).Perm (unspliced (D ++ d) P) := by
  unfold unspliced
  rw [List.append_assoc, List.append_assoc]

theorem starLike_append {D : Graph} (hD : StarLike D) {p : Edge} (h : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2) :
    StarLike (D ++ [(0, p.2), (p.1, 0)]) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact hD e he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨rfl, h.2.1⟩
    · exact Or.inr ⟨h.1, rfl⟩

/-- Every step splices at one of the pairs. -/
theorem unspliced_step {D P G H : Graph} (hD : StarLike D) (hP : Outer P) (hG : G.Perm (unspliced D P)) (hs : Step splice G H) :
    ∃ p ∈ P, H.Perm (unspliced (D ++ [(0, p.2), (p.1, 0)]) (P.erase p)) := by
  obtain ⟨C, m, h⟩ := hs
  have v0 : splice.var 0 := Or.inl ⟨(0,0), by simp [splice], Or.inl rfl⟩
  have v1 : splice.var 1 := Or.inl ⟨(1,2), by simp [splice], Or.inl rfl⟩
  have v2 : splice.var 2 := Or.inl ⟨(1,2), by simp [splice], Or.inr rfl⟩
  have n01 : m 0 ≠ m 1 := fun hh => absurd (h.inj _ _ v0 v1 hh) (by omega)
  have n02 : m 0 ≠ m 2 := fun hh => absurd (h.inj _ _ v0 v2 hh) (by omega)
  have hsrc : (unspliced D P).Perm (C ++ [(m 0, m 0), (m 1, m 2)]) := hG.symm.trans h.src
  have hmem : ∀ e, e ∈ unspliced D P → e = (0,0) ∨ (∃ p ∈ P, swap p = e) ∨ (e.1 = 0 ∧ e.2 ≠ 0) ∨ (e.1 ≠ 0 ∧ e.2 = 0) := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact Or.inl (List.eq_of_mem_replicate he)
    · rcases List.mem_append.1 he with he | he
      · exact Or.inr (Or.inl (by obtain ⟨p, hp, h⟩ := List.mem_map.1 he; exact ⟨p, hp, h⟩))
      · exact Or.inr (Or.inr (hD e he))
  -- the only loops are at the centre
  have m0 : m 0 = 0 := by
    rcases hmem (m 0, m 0) (hsrc.mem_iff.2 (by simp)) with h1 | ⟨p, hp, h1⟩ | h1 | h1
    · exact congrArg Prod.fst h1
    · exact absurd ((congrArg Prod.snd h1).trans (congrArg Prod.fst h1).symm) (hP p hp).2.2
    · exact absurd h1.1 h1.2
    · exact absurd h1.2 h1.1
  -- the only edges that avoid the centre are the edges `b → c`
  obtain ⟨p, hp, m1, m2⟩ : ∃ p ∈ P, m 1 = p.2 ∧ m 2 = p.1 := by
    rcases hmem (m 1, m 2) (hsrc.mem_iff.2 (by simp)) with h2 | ⟨p, hp, h2⟩ | h2 | h2
    · exact absurd (m0.trans (congrArg Prod.fst h2).symm) n01
    · exact ⟨p, hp, (congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
    · exact absurd (m0.trans h2.1.symm) n01
    · exact absurd (m0.trans h2.2.symm) n02
  rw [m0, m1, m2] at hsrc
  have hC : C.Perm (unspliced D (P.erase p)) := (List.perm_append_right_iff _).1 (hsrc.symm.trans (unspliced_split hp))
  have ht : H.Perm (C ++ [(m 0, m 1), (m 2, m 0)]) := h.tgt
  rw [m0, m1, m2] at ht
  exact ⟨p, hp, ht.trans ((hC.append_right _).trans (unspliced_move _))⟩

theorem unspliced_active {D P G : Graph} (hP : Outer P) (hne : P ≠ []) (hG : G.Perm (unspliced D P)) : Active splice G := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil P hne
  obtain ⟨h1, h2, h3⟩ := hP p hp
  refine ⟨unspliced D (P.erase p) ++ [(0, p.2), (p.1, 0)], unspliced D (P.erase p),
    fun x => if x = 0 then 0 else if x = 1 then p.2 else p.1, ?_, ?_, hG.trans (unspliced_split hp), List.Perm.refl _⟩
  · intro x y hx hy hxy
    have hv : ∀ z, splice.var z → z = 0 ∨ z = 1 ∨ z = 2 := by
      rintro z (⟨e, he, hz⟩ | ⟨e, he, hz⟩) <;>
        simp only [splice, List.mem_cons, List.not_mem_nil, or_false] at he <;>
        rcases he with rfl | rfl <;> rcases hz with rfl | rfl <;> simp
    rcases hv x hx with rfl | rfl | rfl <;> rcases hv y hy with rfl | rfl | rfl <;> simp at hxy ⊢ <;> omega
  · rintro x ⟨hx, hn⟩
    exfalso; apply hn
    obtain ⟨e, he, hz⟩ := hx
    simp only [splice, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases hz with rfl | rfl
    · exact ⟨(0,0), by simp [splice], Or.inl rfl⟩
    · exact ⟨(1,2), by simp [splice], Or.inl rfl⟩
    · exact ⟨(1,2), by simp [splice], Or.inr rfl⟩
    · exact ⟨(0,0), by simp [splice], Or.inl rfl⟩

theorem spliced_erase {D P : Graph} {p : Edge} (hp : p ∈ P) :
    (spliced (D ++ [(0, p.2), (p.1, 0)]) (P.erase p)).Perm (spliced D P) := by
  have h1 := (List.perm_cons_erase hp).flatMap_right (fun p : Edge => [(p.1, 0), (0, p.2)])
  unfold spliced
  refine List.Perm.trans ?_ (h1.symm.append_left D)
  rw [List.flatMap_cons]
  apply List.perm_iff_count.2; intro e
  simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- After `i` steps `i` of the pairs have been spliced. -/
theorem unspliced_steps : ∀ {i : Nat} {D P G H : Graph}, i ≤ P.length → StarLike D → Outer P → G.Perm (unspliced D P) →
    Steps splice i G H → ∃ D' P', P'.length + i = P.length ∧ H.Perm (unspliced D' P') ∧ Outer P' ∧ (spliced D' P').Perm (spliced D P)
  | 0, D, P, G, H, _, _, hP, hG, h => ⟨D, P, rfl, by rw [show H = G from h]; exact hG, hP, List.Perm.refl _⟩
  | i + 1, D, P, G, H, hi, hD, hP, hG, ⟨K, h1, h2⟩ => by
    obtain ⟨p, hp, hK⟩ := unspliced_step hD hP hG h1
    have hl : P.length = (P.erase p).length + 1 := (List.perm_cons_erase hp).length_eq
    obtain ⟨D', P', a1, a2, a3, a4⟩ := unspliced_steps (i := i) (by omega) (starLike_append hD (hP p hp))
      (fun q hq => hP q (List.mem_of_mem_erase hq)) hK h2
    exact ⟨D', P', by omega, a2, a3, a4.trans (spliced_erase hp)⟩

/-! ### isomorphic predecessors come from the same pairs -/

/-- the number of edges from outer vertices into `v` -/
def inOuter (G : Graph) (v : Nat) : Nat := G.countP (fun e => e.1 != 0 && e.2 == v)
/-- the number of edges from `v` to outer vertices -/
def outOuter (G : Graph) (v : Nat) : Nat := G.countP (fun e => e.1 == v && e.2 != 0)

theorem count_spliced {D P : Graph} (hP : Outer P) {v : Nat} (hv : v ≠ 0) :
    (spliced D P).count (v, 0) = D.count (v, 0) + P.countP (fun p => p.1 == v) ∧
    (spliced D P).count (0, v) = D.count (0, v) + P.countP (fun p => p.2 == v) := by
  unfold spliced
  have key : ∀ Q : Graph, Outer Q → (Q.flatMap (fun p => [(p.1, 0), (0, p.2)])).count (v, 0) = Q.countP (fun p => p.1 == v) ∧
      (Q.flatMap (fun p => [(p.1, 0), (0, p.2)])).count (0, v) = Q.countP (fun p => p.2 == v) := by
    intro Q hQ
    induction Q with
    | nil => simp
    | cons p Q ih =>
      obtain ⟨h1, h2⟩ := ih (fun q hq => hQ q (List.mem_cons_of_mem _ hq))
      obtain ⟨a1, a2, _⟩ := hQ p List.mem_cons_self
      have hv' : ¬ 0 = v := fun h => hv h.symm
      rw [List.flatMap_cons, List.count_append, List.count_append, h1, h2, List.countP_cons, List.countP_cons]
      simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, a1, a2, hv', and_true, and_false, true_and,
        ite_false, Nat.zero_add, Nat.add_zero]
      exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩
  rw [List.count_append, List.count_append, (key P hP).1, (key P hP).2]
  exact ⟨rfl, rfl⟩

theorem count_unspliced {D P : Graph} (hD : StarLike D) (hP : Outer P) {v : Nat} (hv : v ≠ 0) :
    (unspliced D P).count (v, 0) = D.count (v, 0) ∧ (unspliced D P).count (0, v) = D.count (0, v) ∧
    inOuter (unspliced D P) v = P.countP (fun p => p.1 == v) ∧ outOuter (unspliced D P) v = P.countP (fun p => p.2 == v) := by
  have hv' : ¬ 0 = v := fun h => hv h.symm
  have r1 : ∀ e : Edge, e ≠ (0,0) → (List.replicate P.length ((0:Nat),(0:Nat))).count e = 0 := fun e he => by
    rw [List.count_eq_zero]; intro h; exact he (List.eq_of_mem_replicate h)
  have r2 : ∀ e : Edge, e.1 = 0 ∨ e.2 = 0 → (P.map swap).count e = 0 := fun e he => by
    rw [List.count_eq_zero]; intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨a1, a2, _⟩ := hP p hp
    rcases he with he | he
    · exact a2 he
    · exact a1 he
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold unspliced
    rw [List.count_append, List.count_append, r1 _ (fun h => hv (congrArg Prod.fst h)), r2 _ (Or.inr rfl)]; omega
  · unfold unspliced
    rw [List.count_append, List.count_append, r1 _ (fun h => hv (congrArg Prod.snd h)), r2 _ (Or.inl rfl)]; omega
  · unfold unspliced inOuter
    rw [List.countP_append, List.countP_append, List.countP_map]
    have z1 : (List.replicate P.length ((0:Nat),(0:Nat))).countP (fun e => e.1 != 0 && e.2 == v) = 0 := by
      rw [List.countP_eq_zero]; intro e he; rw [List.eq_of_mem_replicate he]; simp
    have z2 : D.countP (fun e => e.1 != 0 && e.2 == v) = 0 := by
      rw [List.countP_eq_zero]; intro e he
      rcases hD e he with h | h
      · simp [h.1]
      · simp [h.2, hv']
    rw [z1, z2, Nat.zero_add, Nat.add_zero]
    apply List.countP_congr; intro p hp
    simp [swap, (hP p hp).2.1]
  · unfold unspliced outOuter
    rw [List.countP_append, List.countP_append, List.countP_map]
    have z1 : (List.replicate P.length ((0:Nat),(0:Nat))).countP (fun e => e.1 == v && e.2 != 0) = 0 := by
      rw [List.countP_eq_zero]; intro e he; rw [List.eq_of_mem_replicate he]; simp
    have z2 : D.countP (fun e => e.1 == v && e.2 != 0) = 0 := by
      rw [List.countP_eq_zero]; intro e he
      rcases hD e he with h | h
      · simp [h.1, hv']
      · simp [h.2]
    rw [z1, z2, Nat.zero_add, Nat.add_zero]
    apply List.countP_congr; intro p hp
    simp [swap, (hP p hp).1]

/-- The outer vertices of `T` have different types: they differ in the number of edges to or from the centre. -/
def Typed (T : Graph) : Prop := ∀ v w, v ≠ 0 → w ≠ 0 → V T v → V T w → T.count (v, 0) = T.count (w, 0) →
  T.count (0, v) = T.count (0, w) → v = w

/-- If two of the graphs that result from `T` by undoing steps are isomorphic, the steps have been undone at the same pairs. -/
theorem unspliced_inj {T D P D' P' : Graph} (hT : Typed T) (hD : StarLike D) (hP : Outer P) (hD' : StarLike D') (hP' : Outer P')
    (hne : P ≠ []) (h : (spliced D P).Perm T) (h' : (spliced D' P').Perm T) (hi : Iso (unspliced D P) (unspliced D' P')) : P.Perm P' := by
  obtain ⟨f, hf, hp⟩ := hi
  have L0 : (0,0) ∈ unspliced D P := by
    refine List.mem_append.2 (Or.inl (List.mem_replicate.2 ⟨fun h => hne (List.eq_nil_of_length_eq_zero h), rfl⟩))
  have V0 : V (unspliced D P) 0 := ⟨_, L0, Or.inl rfl⟩
  -- the centre is the only vertex with a loop
  have f0 : f 0 = 0 := by
    have : (f 0, f 0) ∈ unspliced D' P' := hp.mem_iff.1 (List.mem_map.2 ⟨_, L0, rfl⟩)
    rcases List.mem_append.1 this with h1 | h1
    · exact congrArg Prod.fst (List.eq_of_mem_replicate h1)
    · rcases List.mem_append.1 h1 with h1 | h1
      · obtain ⟨p, hp, h2⟩ := List.mem_map.1 h1
        exact absurd ((congrArg Prod.snd h2).trans (congrArg Prod.fst h2).symm) (hP' p hp).2.2
      · rcases hD' _ h1 with h2 | h2
        · exact absurd h2.1 h2.2
        · exact absurd h2.2 h2.1
  have VT : ∀ {D P : Graph}, (spliced D P).Perm T → ∀ v, v ≠ 0 → V (unspliced D P) v → V T v := by
    rintro D P h v hv ⟨e, he, hev⟩
    apply (V_perm h).1
    rcases List.mem_append.1 he with h1 | h1
    · rw [List.eq_of_mem_replicate h1] at hev; simp only [or_self] at hev; exact absurd hev.symm hv
    · rcases List.mem_append.1 h1 with h1 | h1
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
        have m1 : (p.1, 0) ∈ spliced D P := List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨p, hp, by simp⟩))
        have m2 : (0, p.2) ∈ spliced D P := List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨p, hp, by simp⟩))
        rcases hev with rfl | rfl
        · exact ⟨_, m2, Or.inr rfl⟩
        · exact ⟨_, m1, Or.inl rfl⟩
      · exact ⟨e, List.mem_append.2 (Or.inl h1), hev⟩
  -- the isomorphism fixes all vertices
  have fix : ∀ v, V (unspliced D P) v → f v = v := by
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0, f0]
    · have hfv : f v ≠ 0 := fun h => hv0 (hf _ _ hv V0 (h.trans f0.symm))
      have hVf : V (unspliced D' P') (f v) := (V_perm hp).1 (V_map.2 ⟨v, hv, rfl⟩)
      have c1 : (unspliced D' P').count (f v, 0) = (unspliced D P).count (v, 0) := by
        have := count_map_ren hf (v, 0) ⟨hv, V0⟩ _ (fun _ h => h)
        rw [hp.count_eq] at this; simpa only [ren, f0] using this
      have c2 : (unspliced D' P').count (0, f v) = (unspliced D P).count (0, v) := by
        have := count_map_ren hf (0, v) ⟨V0, hv⟩ _ (fun _ h => h)
        rw [hp.count_eq] at this; simpa only [ren, f0] using this
      have c3 : inOuter (unspliced D' P') (f v) = inOuter (unspliced D P) v := by
        unfold inOuter
        rw [← hp.countP_eq, List.countP_map]
        apply List.countP_congr; intro d hd
        have e1 : f d.1 = 0 ↔ d.1 = 0 := ⟨fun h => hf _ _ (V_fst hd) V0 (h.trans f0.symm), fun h => by rw [h, f0]⟩
        have e2 : f d.2 = f v ↔ d.2 = v := ⟨fun h => hf _ _ (V_snd hd) hv h, fun h => by rw [h]⟩
        simp only [Function.comp, ren, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, e1, e2]
      have c4 : outOuter (unspliced D' P') (f v) = outOuter (unspliced D P) v := by
        unfold outOuter
        rw [← hp.countP_eq, List.countP_map]
        apply List.countP_congr; intro d hd
        have e1 : f d.2 = 0 ↔ d.2 = 0 := ⟨fun h => hf _ _ (V_snd hd) V0 (h.trans f0.symm), fun h => by rw [h, f0]⟩
        have e2 : f d.1 = f v ↔ d.1 = v := ⟨fun h => hf _ _ (V_fst hd) hv h, fun h => by rw [h]⟩
        simp only [Function.comp, ren, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, e1, e2]
      obtain ⟨a1, a2, a3, a4⟩ := count_unspliced hD hP hv0
      obtain ⟨b1, b2, b3, b4⟩ := count_unspliced hD' hP' hfv
      obtain ⟨d1, d2⟩ := count_spliced (D := D) hP hv0
      obtain ⟨d1', d2'⟩ := count_spliced (D := D') hP' hfv
      rw [h.count_eq] at d1 d2
      rw [h'.count_eq] at d1' d2'
      exact hT _ _ hfv hv0 (VT h' _ hfv hVf) (VT h _ hv0 hv) (by omega) (by omega)
  rw [map_ren_id fix] at hp
  -- so the edges between outer vertices are the same
  have key : ∀ {D P : Graph}, StarLike D → Outer P → ∀ e : Edge,
      (P.map swap).count e = if e.1 = 0 ∨ e.2 = 0 then 0 else (unspliced D P).count e := by
    intro D P hD hP e
    split
    · rename_i he
      rw [List.count_eq_zero]; intro h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      obtain ⟨a1, a2, _⟩ := hP p hp
      rcases he with he | he
      · exact a2 he
      · exact a1 he
    · rename_i he
      have z1 : (List.replicate P.length ((0:Nat),(0:Nat))).count e = 0 := by
        rw [List.count_eq_zero]; intro h; exact he (Or.inl (by rw [List.eq_of_mem_replicate h]))
      have z2 : D.count e = 0 := by
        rw [List.count_eq_zero]; intro h
        rcases hD e h with h | h
        · exact he (Or.inl h.1)
        · exact he (Or.inr h.2)
      unfold unspliced
      rw [List.count_append, List.count_append, z1, z2]; omega
  have hsw : (P.map swap).Perm (P'.map swap) := List.perm_iff_count.2 (fun e => by rw [key hD hP, key hD' hP', hp.count_eq])
  have := hsw.map swap
  simpa only [List.map_map, show swap ∘ swap = id from rfl, List.map_id] using this

/-! ### the graph `T n k j` -/

/-- the edges at the outer vertex number `i`: `i / k + n` edges to the centre and `i % k + n` edges from the centre -/
def spokes (n k i : Nat) : Graph := List.replicate (i / k + n) (i + 1, 0) ++ List.replicate (i % k + n) (0, i + 1)

/-- the centre `0`, `k * k` outer vertices of different types, and an outer vertex with `j` edges to the centre -/
def T (n k j : Nat) : Graph := (List.range (k * k)).flatMap (spokes n k) ++ List.replicate j (k * k + 1, 0)

theorem T_star (n k j : Nat) : StarLike (T n k j) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 he
    rcases List.mem_append.1 hi with h | h
    · rw [(List.mem_replicate.1 h).2]; exact Or.inr ⟨by simp, rfl⟩
    · rw [(List.mem_replicate.1 h).2]; exact Or.inl ⟨rfl, by simp⟩
  · rw [List.eq_of_mem_replicate he]; exact Or.inr ⟨by simp, rfl⟩

theorem count_flatMap_range {f : Nat → Graph} {e : Edge} {i : Nat} (hf : ∀ j, j ≠ i → (f j).count e = 0) :
    ∀ n, i < n → ((List.range n).flatMap f).count e = (f i).count e
  | 0, h => by omega
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.count_append, List.flatMap_singleton]
    by_cases hin : i = n
    · subst hin
      have : ((List.range i).flatMap f).count e = 0 := by
        rw [List.count_eq_zero]; intro hm
        obtain ⟨j, hj, hjm⟩ := List.mem_flatMap.1 hm
        have h1 := hf j (by have := List.mem_range.1 hj; omega)
        rw [List.count_eq_zero] at h1; exact h1 hjm
      omega
    · rw [count_flatMap_range hf n (by omega), hf n (fun h => hin h.symm)]; omega

theorem T_count_in {n k j i : Nat} (hi : i < k * k) : (T n k j).count (i + 1, 0) = i / k + n := by
  have h : ¬ k * k = i := by omega
  rw [T, List.count_append, count_flatMap_range (i := i) _ _ hi]
  · simp [spokes, List.count_append, List.count_replicate, h]
  · intro j hj
    simp [spokes, List.count_append, List.count_replicate, hj]

theorem T_count_out {n k j i : Nat} (hi : i < k * k) : (T n k j).count (0, i + 1) = i % k + n := by
  rw [T, List.count_append, count_flatMap_range (i := i) _ _ hi]
  · simp [spokes, List.count_append, List.count_replicate]
  · intro j hj
    simp [spokes, List.count_append, List.count_replicate, hj]

theorem T_vertex {n k j v : Nat} (hv : V (T n k j) v) : v = 0 ∨ (∃ i, i < k * k ∧ v = i + 1) ∨ v = k * k + 1 := by
  obtain ⟨e, he, hev⟩ := hv
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    have hi := List.mem_range.1 hi
    rcases List.mem_append.1 he with h | h
    · rw [(List.mem_replicate.1 h).2] at hev
      rcases hev with rfl | rfl
      · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
      · exact Or.inl rfl
    · rw [(List.mem_replicate.1 h).2] at hev
      rcases hev with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · rw [List.eq_of_mem_replicate he] at hev
    rcases hev with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

theorem T_typed {n k j : Nat} (hn : 1 ≤ n) : Typed (T n k j) := by
  have hx : (T n k j).count (0, k * k + 1) = 0 := by
    rw [List.count_eq_zero]; intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
      have := List.mem_range.1 hi
      rcases List.mem_append.1 h with h | h
      · have := congrArg Prod.fst (List.mem_replicate.1 h).2; simp at this
      · have := congrArg Prod.snd (List.mem_replicate.1 h).2; simp at this; omega
    · have := congrArg Prod.fst (List.eq_of_mem_replicate h); simp at this
  intro v w hv0 hw0 hv hw h1 h2
  rcases T_vertex hv with h | ⟨i, hi, rfl⟩ | rfl
  · exact absurd h hv0
  · rcases T_vertex hw with h | ⟨i', hi', rfl⟩ | rfl
    · exact absurd h hw0
    · rw [T_count_in hi, T_count_in hi'] at h1
      rw [T_count_out hi, T_count_out hi'] at h2
      rw [← Nat.div_add_mod i k, ← Nat.div_add_mod i' k, show i / k = i' / k by omega, show i % k = i' % k by omega]
    · rw [T_count_out hi, hx] at h2; omega
  · rcases T_vertex hw with h | ⟨i', hi', rfl⟩ | rfl
    · exact absurd h hw0
    · rw [T_count_out hi', hx] at h2; omega
    · rfl

theorem length_blocks {k : Nat} (hk : 0 < k) : ∀ q r, r ≤ k →
    2 * ((List.range (k * q + r)).flatMap (spokes 1 k)).length
      = q * (q + 1) * k + q * (k * (k + 1)) + 2 * (r * (q + 1)) + r * (r + 1) := by
  intro q
  induction q with
  | zero =>
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h := ih (by omega)
      have e1 : (k * 0 + r) / k = 0 := by rw [Nat.mul_zero, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
      have e2 : (k * 0 + r) % k = r := by rw [Nat.mul_zero, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [← Nat.add_assoc, List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
      simp only [spokes, List.length_append, List.length_replicate, e1, e2]
      grind
  | succ q ihq =>
    intro r
    induction r with
    | zero =>
      intro _
      have h := ihq k (Nat.le_refl k)
      have : k * (q + 1) + 0 = k * q + k := by rw [Nat.mul_succ]; omega
      rw [this]
      grind
    | succ r ih =>
      intro hr
      have h := ih (by omega)
      have e1 : (k * (q + 1) + r) / k = q + 1 := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega)]
      have e2 : (k * (q + 1) + r) % k = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [← Nat.add_assoc, List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
      simp only [spokes, List.length_append, List.length_replicate, e1, e2]
      grind

theorem length_spokes (n k : Nat) : ∀ N, ((List.range N).flatMap (spokes (n + 1) k)).length = ((List.range N).flatMap (spokes 1 k)).length + 2 * n * N
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.length_append, List.length_append, length_spokes n k N,
      List.flatMap_singleton, List.flatMap_singleton]
    simp only [spokes, List.length_append, List.length_replicate]
    grind

/-- `T n k j` has `k^2 (k + 2n - 1) + j` edges. -/
theorem length_T {n k j : Nat} (hn : 1 ≤ n) : (T n k j).length = k ^ 2 * (k + 2 * n - 1) + j := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : k + 2 * (n + 1) - 1 = k + 2 * n + 1 := by omega
  rw [T, List.length_append, List.length_replicate, length_spokes, e]
  cases Nat.eq_zero_or_pos k with
  | inl h => subst h; simp
  | inr hk =>
    have h := length_blocks hk k 0 (Nat.zero_le _)
    rw [Nat.add_zero] at h
    grind

/-! ### counting the predecessors -/

/-- ordered pairs of different numbers below `n` -/
def offDiag (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => ((List.range n).filter (fun j => j != i)).map fun j => (i, j)

theorem mem_offDiag {n : Nat} {p : Nat × Nat} (h : p ∈ offDiag n) : p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := by
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  have h2 := List.mem_filter.1 hj
  exact ⟨List.mem_range.1 hi, List.mem_range.1 h2.1, by have := h2.2; simp at this; exact fun hh => this hh.symm⟩

theorem length_filter_ne {n i : Nat} (hi : i < n) : ((List.range n).filter (fun j => j != i)).length = n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : i = n
    · subst h
      have h1 : (List.range i).filter (fun j => j != i) = List.range i := by
        rw [List.filter_eq_self]; intro a ha
        have := List.mem_range.1 ha
        simp; omega
      rw [h1]; simp
    · have := ih (by omega)
      have h2 : [n].filter (fun j => j != i) = [n] := by simp; omega
      rw [this, h2]; simp; omega

theorem length_offDiag (n : Nat) : (offDiag n).length = n * (n - 1) := by
  have : ∀ l : List Nat, (∀ i ∈ l, i < n) →
      (l.flatMap fun i => ((List.range n).filter (fun j => j != i)).map fun j => (i, j)).length = l.length * (n - 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      rw [List.flatMap_cons, List.length_append, List.length_map, length_filter_ne (h a List.mem_cons_self),
        ih (fun i hi => h i (List.mem_cons_of_mem _ hi)), List.length_cons, Nat.add_mul]
      omega
  have h := this (List.range n) (fun i hi => List.mem_range.1 hi)
  rw [List.length_range] at h
  exact h

theorem nodup_offDiag (n : Nat) : (offDiag n).Nodup := by
  have : ∀ l : List Nat, l.Nodup →
      (l.flatMap fun i => ((List.range n).filter (fun j => j != i)).map fun j => (i, j)).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      rw [List.nodup_cons] at h
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih h.2, ?_⟩
      · rw [List.Nodup, List.pairwise_map]
        exact (List.nodup_range.filter _).imp (fun hxy hh => hxy (congrArg Prod.snd hh))
      · intro p hp q hq hpq
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
        obtain ⟨i, hi, hq⟩ := List.mem_flatMap.1 hq
        obtain ⟨j', _, rfl⟩ := List.mem_map.1 hq
        have hai : a = i := congrArg Prod.fst hpq
        exact h.1 (hai ▸ hi)
  exact this _ List.nodup_range

/-- `n!` -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- `N (N+1) ... (N+n-1)`, that is, `n!` times the binomial coefficient `N+n-1` over `n` -/
def rise (N : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => rise N n * (N + n)

theorem rise_shift (N : Nat) : ∀ n, rise N (n + 1) = N * rise (N + 1) n
  | 0 => by simp [rise]
  | n + 1 => by
    show rise N (n + 1) * (N + (n + 1)) = N * (rise (N + 1) n * (N + 1 + n))
    rw [rise_shift N n, Nat.mul_assoc, show N + (n + 1) = N + 1 + n by omega]

/-- the number of multisets of size `n` -/
theorem multi_count {α : Type} : ∀ (l : List α) (n : Nat), fact n * (multi l n).length = rise l.length n
  | [], 0 => rfl
  | [], n + 1 => by simp [multi, rise_shift]
  | H :: Hs, 0 => by rw [multi_zero]; rfl
  | H :: Hs, n + 1 => by
    have h1 := multi_count Hs (n + 1)
    have h2 := multi_count (H :: Hs) n
    rw [multi_succ, Nat.mul_add, h1]
    have h3 : fact (n + 1) * (multi (H :: Hs) n).length = (n + 1) * rise (Hs.length + 1) n := by
      show (n + 1) * fact n * _ = _
      rw [Nat.mul_assoc, h2]; rfl
    rw [h3, rise_shift]
    show _ = rise (Hs.length + 1) n * (Hs.length + 1 + n)
    grind

/-- the pairs of outer vertices, numbered from 1 -/
def outerPairs (k : Nat) : Graph := (offDiag (k * k)).map (fun p => (p.1 + 1, p.2 + 1))

/-- **The splice rule under any scheduler.**  For all `k`, `j` and `n ≥ 1` there are `N (N+1) ... (N+n-1) / n!` pairwise non-isomorphic
    graphs, where `N = k^2 (k^2 - 1)`, such that every run from one of them has at least `n` steps and is at `T n k j` after `n` steps. -/
theorem splice_merges (n k j : Nat) (hn : 1 ≤ n) : (T n k j).length = k ^ 2 * (k + 2 * n - 1) + j ∧
    ∃ A : List Graph, fact n * A.length = rise (k * k * (k * k - 1)) n ∧ A.Pairwise (fun G H => ¬ Iso G H) ∧
      ∀ G ∈ A, (∀ i, i < n → ∀ K, Steps splice i G K → Active splice K) ∧ (∀ H, Steps splice n G H → Iso H (T n k j)) ∧
        ∀ s : Scheduler splice, Iso (s.run n G) (T n k j) := by
  refine ⟨length_T hn, ?_⟩
  have nd : (outerPairs k).Nodup := by
    rw [outerPairs, List.Nodup, List.pairwise_map]
    exact (nodup_offDiag _).imp (fun hxy hh => hxy (Prod.ext (by have := congrArg Prod.fst hh; simpa using this)
      (by have := congrArg Prod.snd hh; simpa using this)))
  have hO : ∀ p ∈ outerPairs k, ∃ i i', i < k * k ∧ i' < k * k ∧ i ≠ i' ∧ p = (i + 1, i' + 1) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, h3⟩ := mem_offDiag hq
    exact ⟨_, _, h1, h2, h3, rfl⟩
  -- the edges that remain when the paths of `P` are taken out of `T`
  have compl : ∀ P ∈ multi (outerPairs k) n, ∃ D, (spliced D P).Perm (T n k j) := by
    intro P hP
    obtain ⟨hl, hm⟩ := multi_mem hP
    have out : Outer P := fun p hp => by
      obtain ⟨i, i', _, _, h3, rfl⟩ := hO p (hm p hp)
      exact ⟨by simp, by simp, by simpa using h3⟩
    obtain ⟨D, hD⟩ := exists_compl (P.flatMap (fun p => [(p.1, 0), (0, p.2)])) (T n k j) (by
      intro e
      by_cases he : e ∈ P.flatMap (fun p => [(p.1, 0), (0, p.2)])
      · obtain ⟨p, hp, hep⟩ := List.mem_flatMap.1 he
        obtain ⟨i, i', h1, h2, h3, rfl⟩ := hO p (hm p hp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hep
        rcases hep with rfl | rfl
        · have c := (count_spliced (D := []) out (v := i + 1) (by omega)).1
          have b : P.countP (fun p => p.1 == i + 1) ≤ P.length := List.countP_le_length
          simp only [spliced, List.nil_append, List.count_nil, Nat.zero_add] at c
          rw [c, T_count_in h1]; exact Nat.le_trans b (by rw [hl]; exact Nat.le_add_left _ _)
        · have c := (count_spliced (D := []) out (v := i' + 1) (by omega)).2
          have b : P.countP (fun p => p.2 == i' + 1) ≤ P.length := List.countP_le_length
          simp only [spliced, List.nil_append, List.count_nil, Nat.zero_add] at c
          rw [c, T_count_out h2]; exact Nat.le_trans b (by rw [hl]; exact Nat.le_add_left _ _)
      · rw [List.count_eq_zero_of_not_mem he]; exact Nat.zero_le _)
    exact ⟨D, hD.symm⟩
  have outP : ∀ P ∈ multi (outerPairs k) n, Outer P := fun P hP p hp => by
    obtain ⟨i, i', _, _, h3, rfl⟩ := hO p ((multi_mem hP).2 p hp)
    exact ⟨by simp, by simp, by simpa using h3⟩
  classical
  let rest : Graph → Graph := fun P => if h : ∃ D, (spliced D P).Perm (T n k j) then Classical.choose h else []
  have hrest : ∀ P ∈ multi (outerPairs k) n, (spliced (rest P) P).Perm (T n k j) := fun P hP => by
    have h := compl P hP
    simp only [rest, h, dite_eq_left]; exact Classical.choose_spec h
  have hstar : ∀ P ∈ multi (outerPairs k) n, StarLike (rest P) := fun P hP e he =>
    T_star n k j e ((hrest P hP).mem_iff.1 (List.mem_append.2 (Or.inl he)))
  refine ⟨(multi (outerPairs k) n).map (fun P => unspliced (rest P) P), ?_, ?_, ?_⟩
  · rw [List.length_map, multi_count, outerPairs, List.length_map, length_offDiag]
  · rw [List.pairwise_map]
    refine (multi_pairwise nd n).imp_of_mem ?_
    intro P P' hP hP' hne hi
    have : P ≠ [] := fun h => by have := (multi_mem hP).1; rw [h] at this; simp at this; omega
    exact hne (unspliced_inj (T_typed hn) (hstar P hP) (outP P hP) (hstar P' hP') (outP P' hP') this (hrest P hP) (hrest P' hP') hi)
  · intro G hG
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hG
    have hl := (multi_mem hP).1
    have a1 : ∀ i, i < n → ∀ K, Steps splice i (unspliced (rest P) P) K → Active splice K := by
      intro i hi K hK
      obtain ⟨D', P', h1, h2, h3, _⟩ := unspliced_steps (by omega) (hstar P hP) (outP P hP) (List.Perm.refl _) hK
      exact unspliced_active h3 (fun h => by rw [h] at h1; simp at h1; omega) h2
    have a2 : ∀ H, Steps splice n (unspliced (rest P) P) H → Iso H (T n k j) := by
      intro H hH
      obtain ⟨D', P', h1, h2, _, h4⟩ := unspliced_steps (by omega) (hstar P hP) (outP P hP) (List.Perm.refl _) hH
      have : P' = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      have e1 : unspliced D' [] = spliced D' [] := by simp [unspliced, spliced]
      rw [e1] at h2
      exact Iso.of_perm (h2.trans (h4.trans (hrest P hP)))
    refine ⟨a1, a2, fun s => a2 _ ?_⟩
    have : ∀ i, i ≤ n → Steps splice i (unspliced (rest P) P) (s.run i (unspliced (rest P) P)) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih => intro hi; exact steps_succ (ih (by omega)) (s.step _ (a1 i (by omega) _ (ih (by omega))))
    exact this n (Nat.le_refl _)

/-- One step: `T 1 k j` is the only successor of `k^2 (k^2 - 1)` pairwise non-isomorphic graphs. -/
theorem splice_merges_one (k j : Nat) : (T 1 k j).length = k ^ 3 + k ^ 2 + j ∧
    ∃ A : List Graph, A.length = k * k * (k * k - 1) ∧ A.Pairwise (fun G H => ¬ Iso G H) ∧
      ∀ G ∈ A, Active splice G ∧ ∀ H, Step splice G H → Iso H (T 1 k j) := by
  obtain ⟨h1, A, h2, h3, h4⟩ := splice_merges 1 k j (Nat.le_refl _)
  refine ⟨by rw [h1]; grind, A, by simpa [fact, rise] using h2, h3, fun G hG => ⟨(h4 G hG).1 0 (by omega) G rfl, fun H hH => ?_⟩⟩
  exact (h4 G hG).2.1 H ⟨H, hH, rfl⟩

end Sched
