/-
  TwoVertices.lean -- not part of the paper.  When does a rule on two vertices have a scheduler that never merges?

  `August.lean` says for which rules every scheduler is good on graphs with at most two vertices.  This file says for
  which rules some scheduler is good.  The rule has the same two variables on both sides.  "Good" means as in the paper:
  two different graphs that can move never get the same successor.  A graph that cannot move is not looked at.

  1. `some_iff`     Some scheduler is good on two vertices if and only if the rule is balanced: where the left side has
                    fewer edges of one kind than of the mirrored kind, the rule does not add more to the smaller number.
                    `balanced_iff` is the same condition with two products.
  2. `heavier_good` A good scheduler, explicitly: if both moves are possible, take the one with the larger weight.
  3. `every_iff`    Every scheduler is good on two vertices if and only if the change is symmetric.
  4. `july_iff`     On two vertices the hypotheses of the July theorem hold for all steps if and only if the change is
                    symmetric.  So there the theorem has examples that change something, and they are those of August.
  5. `numbers`      Of the 136 rules of August, 3 are good under every scheduler, 14 more under some, 119 under none.
                    `the_17` lists the 17 rules.  They have only three left sides, those of the three rules of August.
-/
import Sched.August
import Sched.July
namespace Sched
namespace TwoVertices
open August

/-- `s` never merges two different graphs with at most two vertices that can move. -/
def Good {r : Rule} (s : Scheduler r) : Prop := ∀ G G', AtMostTwo G → AtMostTwo G' → Active r G → Active r G' →
  Iso (s.next G) (s.next G') → Iso G G'

/-- Where the left side has fewer edges `(a, b)` than mirrored edges `(1 - a, 1 - b)`, the change `R - L` is not larger
    at `(a, b)` than at `(1 - a, 1 - b)` (written without subtraction). -/
def Balanced (r : Rule) : Prop := ∀ a b, a < 2 → b < 2 → r.lhs.count (a, b) < r.lhs.count (1 - a, 1 - b) →
  r.rhs.count (a, b) + r.lhs.count (1 - a, 1 - b) ≤ r.rhs.count (1 - a, 1 - b) + r.lhs.count (a, b)

theorem two_cases {i : Nat} (h : i < 2) : i = 0 ∨ i = 1 := by omega

/-- What is left of `B` when `A` is taken out. -/
theorem exists_rest {α : Type} [BEq α] [LawfulBEq α] : ∀ (A B : List α), (∀ e, A.count e ≤ B.count e) →
    ∃ C, B.Perm (C ++ A)
  | [], B, _ => ⟨B, by rw [List.append_nil]⟩
  | a :: A, B, h => by
    have ha : a ∈ B := by
      have := h a
      rw [List.count_cons_self] at this
      exact List.count_pos_iff.1 (by omega)
    have hB := List.perm_cons_erase ha
    obtain ⟨C, hC⟩ := exists_rest A (B.erase a) (by
      intro e
      have h1 := h e
      rw [hB.count_eq, List.count_cons, List.count_cons] at h1
      omega)
    exact ⟨C, hB.trans ((hC.cons a).trans List.perm_middle.symm)⟩

/-! ### graphs on two named vertices -/

/-- All vertices of `G` are `p 0` and `p 1`. -/
def On (G : Graph) (p : Nat → Nat) : Prop := ∀ x, V G x → x = p 0 ∨ x = p 1

theorem On.index {G : Graph} {p : Nat → Nat} (h : On G p) {x : Nat} (hx : V G x) : ∃ i, i < 2 ∧ x = p i := by
  rcases h x hx with h | h
  · exact ⟨0, by omega, h⟩
  · exact ⟨1, by omega, h⟩

/-- Equal edge numbers give isomorphic graphs. -/
theorem iso_of_counts {G G' : Graph} {p q : Nat → Nat} (hp : p 0 ≠ p 1) (hq : q 0 ≠ q 1) (hG : On G p) (hG' : On G' q)
    (h : ∀ i j, i < 2 → j < 2 → G.count (p i, p j) = G'.count (q i, q j)) : Iso G G' := by
  let P : Nat → Prop := fun x => x = p 0 ∨ x = p 1
  let f : Nat → Nat := fun x => if x = p 0 then q 0 else q 1
  have f0 : f (p 0) = q 0 := by simp [f]
  have f1 : f (p 1) = q 1 := by simp [f, hp.symm]
  have fi : ∀ i, i < 2 → f (p i) = q i := by
    intro i hi; rcases two_cases hi with rfl | rfl
    · exact f0
    · exact f1
  have hf : InjOn f P := by
    rintro x y (rfl | rfl) (rfl | rfl) hxy
    · rfl
    · rw [f0, f1] at hxy; exact absurd hxy hq
    · rw [f0, f1] at hxy; exact absurd hxy.symm hq
    · rfl
  have hP : ∀ i, i < 2 → P (p i) := by
    intro i hi; rcases two_cases hi with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨f, fun x y hx hy => hf x y (hG x hx) (hG y hy), ?_⟩
  rw [List.perm_iff_count]
  intro e
  by_cases he : (∃ i, i < 2 ∧ e.1 = q i) ∧ (∃ j, j < 2 ∧ e.2 = q j)
  · obtain ⟨⟨i, hi, e1⟩, j, hj, e2⟩ := he
    have c := count_map_ren hf (p i, p j) ⟨hP i hi, hP j hj⟩ G hG
    have ee : ren f (p i, p j) = e := by
      show (f (p i), f (p j)) = e; rw [fi i hi, fi j hj, ← e1, ← e2]
    rw [ee] at c
    rw [c, h i j hi hj, ← e1, ← e2]
  · rw [count_zero (fun hv => he ?_), count_zero (fun hv => he ⟨hG'.index hv.1, hG'.index hv.2⟩)]
    have : ∀ x, V (G.map (ren f)) x → ∃ i, i < 2 ∧ x = q i := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := V_map.1 hx
      obtain ⟨i, hi, rfl⟩ := hG.index hy
      exact ⟨i, hi, fi i hi⟩
    exact ⟨this _ hv.1, this _ hv.2⟩

/-- Isomorphic graphs have equal edge numbers, straight or crossed. -/
theorem counts_of_iso {G G' : Graph} {p q : Nat → Nat} (hp : p 0 ≠ p 1) (v0 : V G (p 0)) (v1 : V G (p 1))
    (hG' : On G' q) (h : Iso G G') :
    (∀ i j, i < 2 → j < 2 → G.count (p i, p j) = G'.count (q i, q j)) ∨
    (∀ i j, i < 2 → j < 2 → G.count (p i, p j) = G'.count (q (1 - i), q (1 - j))) := by
  obtain ⟨f, hf, hpm⟩ := h
  have hv : ∀ i, i < 2 → V G (p i) := by
    intro i hi; rcases two_cases hi with rfl | rfl <;> assumption
  have im : ∀ i, i < 2 → f (p i) = q 0 ∨ f (p i) = q 1 := fun i hi =>
    hG' _ ((V_perm hpm).1 (V_map.2 ⟨p i, hv i hi, rfl⟩))
  have ne : f (p 0) ≠ f (p 1) := fun h => hp (hf _ _ v0 v1 h)
  have c : ∀ i j, i < 2 → j < 2 → G.count (p i, p j) = G'.count (f (p i), f (p j)) := by
    intro i j hi hj
    rw [← hpm.count_eq]
    exact (count_map_ren hf (p i, p j) ⟨hv i hi, hv j hj⟩ G (fun _ h => h)).symm
  have i0 := im 0 (by omega)
  have i1 := im 1 (by omega)
  by_cases h0 : f (p 0) = q 0
  · left
    have h1 : f (p 1) = q 1 := by omega
    have : ∀ i, i < 2 → f (p i) = q i := by
      intro i hi; rcases two_cases hi with rfl | rfl <;> assumption
    intro i j hi hj; rw [c i j hi hj, this i hi, this j hj]
  · right
    have h1 : f (p 1) = q 0 := by omega
    have h0' : f (p 0) = q 1 := by omega
    have : ∀ i, i < 2 → f (p i) = q (1 - i) := by
      intro i hi; rcases two_cases hi with rfl | rfl <;> assumption
    intro i j hi hj; rw [c i j hi hj, this i hi, this j hj]

theorem atMostTwo_iso {G G' : Graph} (h : AtMostTwo G) (hi : Iso G G') : AtMostTwo G' := by
  obtain ⟨p, q, hpq⟩ := h
  obtain ⟨f, _, hp⟩ := hi
  refine ⟨f p, f q, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := V_map.1 ((V_perm hp).2 hx)
  rcases hpq y hy with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### steps on two vertices -/

/-- The left side fits into `G` at `m`. -/
def Fits (r : Rule) (G : Graph) (m : Nat → Nat) : Prop :=
  ∀ i j, i < 2 → j < 2 → r.lhs.count (i, j) ≤ G.count (m i, m j)

/-- The graph on the vertices 0 and 1 with given edge numbers. -/
def graphOf (v : Nat → Nat → Nat) : Graph :=
  List.replicate (v 0 0) (0, 0) ++ List.replicate (v 0 1) (0, 1) ++ List.replicate (v 1 0) (1, 0) ++ List.replicate (v 1 1) (1, 1)

theorem count_graphOf (v : Nat → Nat → Nat) {i j : Nat} (hi : i < 2) (hj : j < 2) : (graphOf v).count (i, j) = v i j := by
  rcases two_cases hi with rfl | rfl <;> rcases two_cases hj with rfl | rfl <;>
    simp [graphOf, List.count_append, List.count_replicate]

theorem on_graphOf (v : Nat → Nat → Nat) : On (graphOf v) id := by
  rintro x ⟨e, he, hx⟩
  simp only [graphOf, List.mem_append, List.mem_replicate] at he
  rcases he with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> rcases hx with rfl | rfl <;> simp

/-! ### the scheduler -/

/-- The change `R - L` at `(0, 0)` minus the change at `(1, 1)`. -/
def alpha (r : Rule) : Int :=
  ((r.rhs.count (0, 0) : Int) + r.lhs.count (1, 1)) - (r.rhs.count (1, 1) + r.lhs.count (0, 0))

/-- The change `R - L` at `(0, 1)` minus the change at `(1, 0)`. -/
def beta (r : Rule) : Int :=
  ((r.rhs.count (0, 1) : Int) + r.lhs.count (1, 0)) - (r.rhs.count (1, 0) + r.lhs.count (0, 1))

/-- The weight of the move of `G` at `m`.  The other move, at `m ∘ sw`, has the opposite weight. -/
def weight (r : Rule) (G : Graph) (m : Nat → Nat) : Int :=
  alpha r * ((G.count (m 0, m 0) : Int) - G.count (m 1, m 1)) + beta r * ((G.count (m 0, m 1) : Int) - G.count (m 1, m 0))

/-- The permitted moves: on two vertices, if both moves are possible, one with weight at least zero. -/
def Heavier (r : Rule) (G H : Graph) : Prop := ∃ C m, StepAt r G H C m ∧
  (AtMostTwo G → Fits r G (fun x => m (sw x)) → 0 ≤ weight r G m)

theorem weight_sw (r : Rule) (G : Graph) (m : Nat → Nat) : weight r G (fun x => m (sw x)) = - weight r G m := by
  have e0 : sw 0 = 1 := rfl
  have e1 : sw 1 = 0 := rfl
  simp only [weight, e0, e1]
  rw [Int.neg_add, ← Int.mul_neg, ← Int.mul_neg, Int.neg_sub, Int.neg_sub]

/-- The arithmetic behind the scheduler: two moves with the same result that are both permitted. -/
theorem same_change {l00 l01 l10 l11 r00 r01 r10 r11 u00 u01 u10 u11 v00 v01 v10 v11 : Nat}
    (b0 : l00 < l11 → r00 + l11 ≤ r11 + l00) (b1 : l11 < l00 → r11 + l00 ≤ r00 + l11)
    (b2 : l01 < l10 → r01 + l10 ≤ r10 + l01) (b3 : l10 < l01 → r10 + l01 ≤ r01 + l10)
    (hu : l00 ≤ u00 ∧ l01 ≤ u01 ∧ l10 ≤ u10 ∧ l11 ≤ u11) (hv : l00 ≤ v00 ∧ l01 ≤ v01 ∧ l10 ≤ v10 ∧ l11 ≤ v11)
    (c00 : v00 + r00 + l11 = u11 + r11 + l00) (c01 : v01 + r01 + l10 = u10 + r10 + l01)
    (c10 : v10 + r10 + l01 = u01 + r01 + l10) (c11 : v11 + r11 + l00 = u00 + r00 + l11)
    (wu : l00 ≤ u11 ∧ l01 ≤ u10 ∧ l10 ≤ u01 ∧ l11 ≤ u00 →
      0 ≤ (((r00 : Int) + l11) - (r11 + l00)) * ((u00 : Int) - u11) + (((r01 : Int) + l10) - (r10 + l01)) * ((u01 : Int) - u10))
    (wv : l00 ≤ v11 ∧ l01 ≤ v10 ∧ l10 ≤ v01 ∧ l11 ≤ v00 →
      0 ≤ (((r00 : Int) + l11) - (r11 + l00)) * ((v00 : Int) - v11) + (((r01 : Int) + l10) - (r10 + l01)) * ((v01 : Int) - v10)) :
    r00 + l11 = r11 + l00 ∧ r01 + l10 = r10 + l01 := by
  have wu := wu (by omega)
  have wv := wv (by omega)
  generalize ha : ((r00 : Int) + l11) - (r11 + l00) = a at wu wv
  generalize hb : ((r01 : Int) + l10) - (r10 + l01) = b at wu wv
  generalize hx : (u00 : Int) - u11 = x at wu
  generalize hy : (u01 : Int) - u10 = y at wu
  have e1 : (v00 : Int) - v11 = - x - 2 * a := by omega
  have e2 : (v01 : Int) - v10 = - y - 2 * b := by omega
  rw [e1, e2] at wv
  have sq : ∀ z : Int, 0 ≤ z * z := by
    intro z; rcases Int.le_total 0 z with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have s1 := sq a
  have s2 := sq b
  have k : a * (-x - 2 * a) + b * (-y - 2 * b) = -(a * x + b * y) - 2 * (a * a + b * b) := by grind
  rw [k] at wv
  have za : a * a = 0 := by omega
  have zb : b * b = 0 := by omega
  have a0 : a = 0 := by rcases Int.mul_eq_zero.1 za with h | h <;> exact h
  have b0 : b = 0 := by rcases Int.mul_eq_zero.1 zb with h | h <;> exact h
  omega

/-- If two steps have the same result, some scheduler takes both. -/
theorem exists_meeting {r : Rule} {G G' H H' : Graph} (h : Step r G H) (h' : Step r G' H') (hi : Iso H H') :
    ∃ s : Scheduler r, Iso (s.next G) (s.next G') := by
  let σ : Graph → Graph → Prop := fun A B => Step r A B ∧ (Iso A G ∨ Iso A G' → Iso B H)
  have tot : ∀ A, Active r A → ∃ B, σ A B := by
    intro A hA
    by_cases h1 : Iso A G
    · obtain ⟨B, hB, hi'⟩ := h.transport h1.symm
      exact ⟨B, hB, fun _ => hi'.symm⟩
    · by_cases h2 : Iso A G'
      · obtain ⟨B, hB, hi'⟩ := h'.transport h2.symm
        exact ⟨B, hB, fun _ => hi'.symm.trans hi.symm⟩
      · obtain ⟨B, hB⟩ := hA
        exact ⟨B, hB, fun hh => absurd hh (by rintro (h | h) <;> contradiction)⟩
  obtain ⟨s, hs⟩ := exists_scheduler σ (fun _ _ h => h.1) tot
  obtain ⟨A, B, h1, h2, h3⟩ := hs G ⟨H, h⟩
  obtain ⟨A', B', h1', h2', h3'⟩ := hs G' ⟨H', h'⟩
  exact ⟨s, (h3.trans (h2.2 (Or.inl h1.symm))).trans (h3'.trans (h2'.2 (Or.inr h1'.symm))).symm⟩

/-! ### steps, and why the scheduler is good -/

section
variable {r : Rule} (h2 : TwoVar r)
include h2

theorem no_fresh (x : Nat) : ¬ r.fresh x := fun hx => hx.2 ((h2.1 x).2 ((h2.2 x).1 hx.1))

theorem inj_of_ne {m : Nat → Nat} (hm : m 0 ≠ m 1) : InjOn m r.var := by
  intro x y hx hy h
  rcases two_cases ((var_iff h2 x).1 hx) with rfl | rfl <;> rcases two_cases ((var_iff h2 y).1 hy) with rfl | rfl
  · rfl
  · exact absurd h hm
  · exact absurd h.symm hm
  · rfl

theorem fits_of_step {S T C : Graph} {m : Nat → Nat} (h : StepAt r S T C m) : Fits r S m := by
  intro i j hi hj
  have e1 := h.src.count_eq (m i, m j)
  have c1 := count_map_ren h.inj (i, j) ⟨(var_iff h2 i).2 hi, (var_iff h2 j).2 hj⟩ r.lhs (fun v hv => Or.inl hv)
  simp only [ren] at c1
  rw [List.count_append, c1] at e1
  omega

theorem step_of_fits {S : Graph} {m : Nat → Nat} (hm : m 0 ≠ m 1) (hf : Fits r S m) : ∃ T C, StepAt r S T C m := by
  have inj := inj_of_ne h2 hm
  have le : ∀ e, (r.lhs.map (ren m)).count e ≤ S.count e := by
    intro e
    by_cases he : e ∈ r.lhs.map (ren m)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      rw [count_map_ren inj d ⟨Or.inl (V_fst hd), Or.inl (V_snd hd)⟩ r.lhs (fun v hv => Or.inl hv)]
      exact hf d.1 d.2 ((h2.1 _).1 (V_fst hd)) ((h2.1 _).1 (V_snd hd))
    · rw [List.count_eq_zero.2 he]; omega
  obtain ⟨C, hC⟩ := exists_rest _ _ le
  exact ⟨C ++ r.rhs.map (ren m), C, inj, fun x hx => absurd hx (no_fresh h2 x), hC, List.Perm.refl _⟩

theorem source_hits {S T C : Graph} {m : Nat → Nat} (h : StepAt r S T C m) {i : Nat} (hi : i < 2) : V S (m i) :=
  (V_perm h.src).2 (V_append.2 (Or.inr (V_map.2 ⟨i, (h2.1 i).2 hi, rfl⟩)))

theorem source_on {S T C : Graph} {m : Nat → Nat} (h : StepAt r S T C m) (hS : AtMostTwo S) : On S m := by
  obtain ⟨p, q, hpq⟩ := hS
  intro x hx
  have := hpq x hx
  have a0 := hpq _ (source_hits h2 h (i := 0) (by omega))
  have a1 := hpq _ (source_hits h2 h (i := 1) (by omega))
  have d := differ h2 h
  omega

theorem target_on {S T C : Graph} {m : Nat → Nat} (h : StepAt r S T C m) (hS : AtMostTwo S) : On T m := by
  intro x hx
  rcases V_append.1 ((V_perm h.tgt).1 hx) with h1 | h1
  · exact source_on h2 h hS x ((V_perm h.src).2 (V_append.2 (Or.inl h1)))
  · obtain ⟨u, hu, rfl⟩ := V_map.1 h1
    rcases two_cases ((h2.2 u).1 hu) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl


/-- Two permitted moves with isomorphic results have isomorphic sources. -/
theorem same_source (hb : Balanced r) {S₁ S₂ T₁ T₂ C₁ C₂ : Graph} {m₁ m₂ : Nat → Nat} (h₁ : StepAt r S₁ T₁ C₁ m₁)
    (h₂ : StepAt r S₂ T₂ C₂ m₂) (a₁ : AtMostTwo S₁) (a₂ : AtMostTwo S₂) (hi : Iso T₁ T₂)
    (w₁ : Fits r S₁ (fun x => m₁ (sw x)) → 0 ≤ weight r S₁ m₁) (w₂ : Fits r S₂ (fun x => m₂ (sw x)) → 0 ≤ weight r S₂ m₂) :
    Iso S₁ S₂ := by
  have d₁ := differ h2 h₁
  have d₂ := differ h2 h₂
  have o₁ := source_on h2 h₁ a₁
  have o₂ := source_on h2 h₂ a₂
  rcases counts_of_iso d₁ (hits h2 h₁ (i := 0) (by omega)) (hits h2 h₁ (i := 1) (by omega)) (target_on h2 h₂ a₂) hi with c | c
  · refine iso_of_counts d₁ d₂ o₁ o₂ fun i j hi hj => ?_
    have q1 := step_count h2 h₁ hi hj
    have q2 := step_count h2 h₂ hi hj
    have q3 := c i j hi hj
    omega
  · have lt0 : (0 : Nat) < 2 := by omega
    have lt1 : (1 : Nat) < 2 := by omega
    have p00 := step_count h2 h₁ lt0 lt0
    have p01 := step_count h2 h₁ lt0 lt1
    have p10 := step_count h2 h₁ lt1 lt0
    have p11 := step_count h2 h₁ lt1 lt1
    have q00 := step_count h2 h₂ lt0 lt0
    have q01 := step_count h2 h₂ lt0 lt1
    have q10 := step_count h2 h₂ lt1 lt0
    have q11 := step_count h2 h₂ lt1 lt1
    have c00 := c 0 0 lt0 lt0
    have c01 := c 0 1 lt0 lt1
    have c10 := c 1 0 lt1 lt0
    have c11 := c 1 1 lt1 lt1
    have f₁ := fits_of_step h2 h₁
    have f₂ := fits_of_step h2 h₂
    simp only [Nat.sub_zero, Nat.sub_self] at c00 c01 c10 c11
    have fits' : ∀ {S : Graph} {m : Nat → Nat}, r.lhs.count (0, 0) ≤ S.count (m 1, m 1) ∧ r.lhs.count (0, 1) ≤ S.count (m 1, m 0) ∧
        r.lhs.count (1, 0) ≤ S.count (m 0, m 1) ∧ r.lhs.count (1, 1) ≤ S.count (m 0, m 0) → Fits r S (fun x => m (sw x)) := by
      rintro S m ⟨h1, h2, h3, h4⟩ i j hi hj
      rcases two_cases hi with rfl | rfl <;> rcases two_cases hj with rfl | rfl <;> assumption
    have b00 : r.lhs.count (0, 0) < r.lhs.count (1, 1) →
        r.rhs.count (0, 0) + r.lhs.count (1, 1) ≤ r.rhs.count (1, 1) + r.lhs.count (0, 0) := hb 0 0 lt0 lt0
    have b11 : r.lhs.count (1, 1) < r.lhs.count (0, 0) →
        r.rhs.count (1, 1) + r.lhs.count (0, 0) ≤ r.rhs.count (0, 0) + r.lhs.count (1, 1) := hb 1 1 lt1 lt1
    have b01 : r.lhs.count (0, 1) < r.lhs.count (1, 0) →
        r.rhs.count (0, 1) + r.lhs.count (1, 0) ≤ r.rhs.count (1, 0) + r.lhs.count (0, 1) := hb 0 1 lt0 lt1
    have b10 : r.lhs.count (1, 0) < r.lhs.count (0, 1) →
        r.rhs.count (1, 0) + r.lhs.count (0, 1) ≤ r.rhs.count (0, 1) + r.lhs.count (1, 0) := hb 1 0 lt1 lt0
    have key := same_change b00 b11 b01 b10
      ⟨f₁ 0 0 lt0 lt0, f₁ 0 1 lt0 lt1, f₁ 1 0 lt1 lt0, f₁ 1 1 lt1 lt1⟩ ⟨f₂ 0 0 lt0 lt0, f₂ 0 1 lt0 lt1, f₂ 1 0 lt1 lt0, f₂ 1 1 lt1 lt1⟩
      (by omega) (by omega) (by omega) (by omega) (fun h => w₁ (fits' h)) (fun h => w₂ (fits' h))
    -- the source of the second move is the source of the first with the two vertices exchanged
    have d₂' : m₂ (sw 0) ≠ m₂ (sw 1) := fun h => d₂ h.symm
    have o₂' : On S₂ (fun x => m₂ (sw x)) := fun x hx => (o₂ x hx).symm
    refine iso_of_counts (q := fun x => m₂ (sw x)) d₁ d₂' o₁ o₂' fun i j hi hj => ?_
    rcases two_cases hi with rfl | rfl <;> rcases two_cases hj with rfl | rfl
    · show S₁.count (m₁ 0, m₁ 0) = S₂.count (m₂ 1, m₂ 1); omega
    · show S₁.count (m₁ 0, m₁ 1) = S₂.count (m₂ 1, m₂ 0); omega
    · show S₁.count (m₁ 1, m₁ 0) = S₂.count (m₂ 0, m₂ 1); omega
    · show S₁.count (m₁ 1, m₁ 1) = S₂.count (m₂ 0, m₂ 0); omega

/-- There is a scheduler with permitted moves only. -/
theorem heavier_exists : ∃ s : Scheduler r, s.Follows (Heavier r) := by
  refine exists_scheduler (Heavier r) (fun G H ⟨C, m, h, _⟩ => ⟨C, m, h⟩) ?_
  rintro G ⟨H, C, m, h⟩
  by_cases hw : AtMostTwo G → Fits r G (fun x => m (sw x)) → 0 ≤ weight r G m
  · exact ⟨H, C, m, h, hw⟩
  · have : Fits r G (fun x => m (sw x)) ∧ weight r G m < 0 := by
      constructor
      · exact Classical.byContradiction fun hn => hw fun _ hf => absurd hf hn
      · exact Classical.byContradiction fun hn => hw fun _ _ => by omega
    obtain ⟨hf, hneg⟩ := this
    obtain ⟨T, D, hT⟩ := step_of_fits h2 (m := fun x => m (sw x)) (fun h' => differ h2 h h'.symm) hf
    refine ⟨T, D, fun x => m (sw x), hT, fun _ _ => ?_⟩
    rw [weight_sw]; omega

/-- **If the rule is balanced, taking the heavier move never merges two graphs on two vertices.** -/
theorem heavier_good (hb : Balanced r) {s : Scheduler r} (hs : s.Follows (Heavier r)) : Good s := by
  intro G G' a a' hG hG' hi
  obtain ⟨A, B, i1, ⟨C, m, h, w⟩, i2⟩ := hs G hG
  obtain ⟨A', B', i1', ⟨C', m', h', w'⟩, i2'⟩ := hs G' hG'
  have b := atMostTwo_iso a i1
  have b' := atMostTwo_iso a' i1'
  exact i1.trans ((same_source h2 hb h h' b b' (i2.symm.trans (hi.trans i2')) (w b) (w' b')).trans i1'.symm)

/-! ### without the condition every scheduler merges two graphs -/

/-- The two moves of a graph on the vertices 0 and 1, straight and crossed. -/
theorem move_cases {G H : Graph} (hG : On G id) (h : Step r G H) : V G 0 ∧ V G 1 ∧ On H id ∧
    ((∀ i j, i < 2 → j < 2 → r.lhs.count (i, j) ≤ G.count (i, j) ∧
        H.count (i, j) + r.lhs.count (i, j) = G.count (i, j) + r.rhs.count (i, j)) ∨
     (∀ i j, i < 2 → j < 2 → r.lhs.count (1 - i, 1 - j) ≤ G.count (i, j) ∧
        H.count (i, j) + r.lhs.count (1 - i, 1 - j) = G.count (i, j) + r.rhs.count (1 - i, 1 - j))) := by
  obtain ⟨C, m, h⟩ := h
  have d := differ h2 h
  have v0 := source_hits h2 h (i := 0) (by omega)
  have v1 := source_hits h2 h (i := 1) (by omega)
  have a0 : m 0 = 0 ∨ m 0 = 1 := hG _ v0
  have a1 : m 1 = 0 ∨ m 1 = 1 := hG _ v1
  have two : AtMostTwo G := ⟨0, 1, hG⟩
  have oH := target_on h2 h two
  have f := fits_of_step h2 h
  have c : ∀ i j, i < 2 → j < 2 → G.count (m i, m j) + r.rhs.count (i, j) = H.count (m i, m j) + r.lhs.count (i, j) :=
    fun i j hi hj => step_count h2 h hi hj
  by_cases h0 : m 0 = 0
  · have h1 : m 1 = 1 := by omega
    rw [h0] at v0; rw [h1] at v1
    refine ⟨v0, v1, fun x hx => by have := oH x hx; rwa [h0, h1] at this, Or.inl ?_⟩
    have mi : ∀ i, i < 2 → m i = i := by
      intro i hi; rcases two_cases hi with rfl | rfl <;> assumption
    intro i j hi hj
    have f' := f i j hi hj
    have c' := c i j hi hj
    rw [mi i hi, mi j hj] at f' c'
    omega
  · have h0' : m 0 = 1 := by omega
    have h1 : m 1 = 0 := by omega
    rw [h0'] at v0; rw [h1] at v1
    refine ⟨v1, v0, fun x hx => by have := oH x hx; rw [h0', h1] at this; exact this.symm, Or.inr ?_⟩
    have mi : ∀ i, i < 2 → m (1 - i) = i := by
      intro i hi; rcases two_cases hi with rfl | rfl <;> assumption
    intro i j hi hj
    have f' := f (1 - i) (1 - j) (by omega) (by omega)
    have c' := c (1 - i) (1 - j) (by omega) (by omega)
    rw [mi i hi, mi j hj] at f' c'
    omega

/-- A graph on the vertices 0 and 1 can move if the left side fits straight or crossed. -/
theorem active_of {G : Graph} (h : (∀ i j, i < 2 → j < 2 → r.lhs.count (i, j) ≤ G.count (i, j)) ∨
    (∀ i j, i < 2 → j < 2 → r.lhs.count (i, j) ≤ G.count (1 - i, 1 - j))) : Active r G := by
  rcases h with h | h
  · obtain ⟨T, C, hT⟩ := step_of_fits h2 (m := id) (S := G) (by decide) h
    exact ⟨T, C, _, hT⟩
  · obtain ⟨T, C, hT⟩ := step_of_fits h2 (m := sw) (S := G) (by decide) h
    exact ⟨T, C, _, hT⟩

/-- **If some scheduler is good, the rule is balanced.**  Otherwise there is a chain `G 0, ..., G (2 n)` in which the
    straight move of each graph and the crossed move of the graph before it have the same result.  The first graph has
    only the crossed move and the last one only the straight move.  A scheduler that merges no neighbours has to take
    the crossed move everywhere, and at the end there is none. -/
theorem balanced_of_good {s : Scheduler r} (hs : Good s) : Balanced r := by
  intro a b ha hb hl
  refine Classical.byContradiction fun hn => ?_
  have aa : 1 - (1 - a) = a := by omega
  have bb : 1 - (1 - b) = b := by omega
  let l : Nat → Nat → Nat := fun i j => r.lhs.count (i, j)
  let d : Nat → Nat → Nat := fun i j => r.rhs.count (i, j) + r.lhs.count (1 - i, 1 - j)
  have hd : d (1 - a) (1 - b) < d a b := by
    show r.rhs.count (1 - a, 1 - b) + r.lhs.count (1 - (1 - a), 1 - (1 - b)) < r.rhs.count (a, b) + r.lhs.count (1 - a, 1 - b)
    rw [aa, bb]; omega
  obtain ⟨A, hA⟩ : ∃ A, d a b = d (1 - a) (1 - b) + A := ⟨d a b - d (1 - a) (1 - b), by omega⟩
  have hA0 : 0 < A := by omega
  obtain ⟨n, hn'⟩ : ∃ n, l (1 - a) (1 - b) = l a b + n :=
    ⟨l (1 - a) (1 - b) - l a b, by have : l a b < l (1 - a) (1 - b) := hl; omega⟩
  have hn0 : 0 < n := by have : l a b < l (1 - a) (1 - b) := hl; omega
  let v : Nat → Nat → Nat → Nat := fun k i j =>
    if i = a ∧ j = b then l a b + (2 * n - k) * A
    else if i = 1 - a ∧ j = 1 - b then l a b + k * A
    else r.lhs.length + (2 * n - k) * d i j + k * d (1 - i) (1 - j)
  have v1 : ∀ k, v k a b = l a b + (2 * n - k) * A := fun k => by simp [v]
  have v2 : ∀ k, v k (1 - a) (1 - b) = l a b + k * A := by
    intro k
    have : ¬ (1 - a = a ∧ 1 - b = b) := by omega
    simp [v, this]
  have v3 : ∀ k i j, ¬ (i = a ∧ j = b) → ¬ (i = 1 - a ∧ j = 1 - b) →
      v k i j = r.lhs.length + (2 * n - k) * d i j + k * d (1 - i) (1 - j) := by
    intro k i j c1 c2; simp only [v, c1, c2, ite_false]
  -- the crossed move of `G k` and the straight move of `G (k + 1)` have the same result
  have same : ∀ k, k < 2 * n → ∀ i j, i < 2 → j < 2 → v (k + 1) i j + d i j = v k i j + d (1 - i) (1 - j) := by
    intro k hk i j hi hj
    obtain ⟨q, hq⟩ : ∃ q, 2 * n - k = q + 1 := ⟨2 * n - k - 1, by omega⟩
    have hq' : 2 * n - (k + 1) = q := by omega
    by_cases c1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := c1
      rw [v1, v1, hq, hq', hA, Nat.succ_mul]; omega
    · by_cases c2 : i = 1 - a ∧ j = 1 - b
      · obtain ⟨rfl, rfl⟩ := c2
        rw [v2, v2, aa, bb, hA, Nat.succ_mul]; omega
      · rw [v3 _ _ _ c1 c2, v3 _ _ _ c1 c2, hq, hq', Nat.succ_mul, Nat.succ_mul]; omega
  have big : ∀ k i j, ¬ (i = a ∧ j = b) → ¬ (i = 1 - a ∧ j = 1 - b) → r.lhs.length ≤ v k i j := by
    intro k i j c1 c2; rw [v3 _ _ _ c1 c2]; omega
  have le : ∀ i j, l i j ≤ r.lhs.length := fun i j => List.count_le_length
  let G : Nat → Graph := fun k => graphOf (v k)
  have cG : ∀ k i j, i < 2 → j < 2 → (G k).count (i, j) = v k i j := fun k i j hi hj => count_graphOf (v k) hi hj
  have oG : ∀ k, On (G k) id := fun k => on_graphOf (v k)
  have tG : ∀ k, AtMostTwo (G k) := fun k => ⟨0, 1, oG k⟩
  have act : ∀ k, k ≤ 2 * n → Active r (G k) := by
    intro k hk
    apply active_of h2
    by_cases hkn : n ≤ k
    · left
      intro i j hi hj
      rw [cG k i j hi hj]
      show l i j ≤ v k i j
      by_cases c1 : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := c1; rw [v1]; omega
      · by_cases c2 : i = 1 - a ∧ j = 1 - b
        · obtain ⟨rfl, rfl⟩ := c2
          have := Nat.mul_le_mul hkn hA0
          rw [v2]; omega
        · exact Nat.le_trans (le i j) (big k i j c1 c2)
    · right
      intro i j hi hj
      rw [cG k _ _ (by omega) (by omega)]
      show l i j ≤ v k (1 - i) (1 - j)
      by_cases c1 : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := c1; rw [v2]; omega
      · by_cases c2 : i = 1 - a ∧ j = 1 - b
        · obtain ⟨rfl, rfl⟩ := c2
          have hk' : n ≤ 2 * n - k := by omega
          have := Nat.mul_le_mul hk' hA0
          rw [aa, bb, v1]; omega
        · exact Nat.le_trans (le i j) (big k _ _ (by omega) (by omega))
  -- neighbours in the chain are different
  have diff : ∀ k, k < 2 * n → ¬ Iso (G k) (G (k + 1)) := by
    intro k hk hi
    obtain ⟨H, hH⟩ := act k (by omega)
    obtain ⟨w0, w1, _⟩ := move_cases h2 (oG k) hH
    obtain ⟨q, hq⟩ : ∃ q, 2 * n - k = q + 1 := ⟨2 * n - k - 1, by omega⟩
    have hq' : 2 * n - (k + 1) = q := by omega
    rcases counts_of_iso (p := id) (q := id) (by decide) w0 w1 (oG (k + 1)) hi with c | c
    · have := c a b ha hb
      simp only [id] at this
      rw [cG k a b ha hb, cG (k + 1) a b ha hb, v1, v1, hq, hq', Nat.succ_mul] at this
      omega
    · have := c (1 - a) (1 - b) (by omega) (by omega)
      simp only [id, aa, bb] at this
      rw [cG k _ _ (by omega) (by omega), cG (k + 1) a b ha hb, v2, v1, hq'] at this
      have := Nat.eq_of_mul_eq_mul_right hA0 (Nat.add_left_cancel this)
      omega
  -- the scheduler has to take the crossed move everywhere
  have crossed : ∀ k, k ≤ 2 * n → ∀ i j, i < 2 → j < 2 → l (1 - i) (1 - j) ≤ v k i j ∧
      (s.next (G k)).count (i, j) + l (1 - i) (1 - j) = v k i j + r.rhs.count (1 - i, 1 - j) := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨_, _, _, c | c⟩ := move_cases h2 (oG 0) (s.step _ (act 0 hk))
      · exfalso
        have := (c (1 - a) (1 - b) (by omega) (by omega)).1
        rw [cG 0 _ _ (by omega) (by omega), v2] at this
        have : l (1 - a) (1 - b) ≤ l a b + 0 * A := this
        omega
      · intro i j hi hj
        have := c i j hi hj
        rw [cG 0 i j hi hj] at this
        exact this
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      obtain ⟨_, _, o1, _⟩ := move_cases h2 (oG k) (s.step _ (act k (by omega)))
      obtain ⟨_, _, o2, c | c⟩ := move_cases h2 (oG (k + 1)) (s.step _ (act (k + 1) hk))
      · exfalso
        refine diff k (by omega) (hs _ _ (tG k) (tG (k + 1)) (act k (by omega)) (act (k + 1) hk) ?_)
        refine iso_of_counts (p := id) (q := id) (by decide) (by decide) o1 o2 fun i j hi hj => ?_
        have e1 := (ih i j hi hj).2
        have e2 := (c i j hi hj).2
        rw [cG (k + 1) i j hi hj] at e2
        have e3 := same k (by omega) i j hi hj
        have ii : 1 - (1 - i) = i := by omega
        have jj : 1 - (1 - j) = j := by omega
        simp only [d, l, ii, jj] at e1 e2 e3
        simp only [id]
        omega
      · intro i j hi hj
        have := c i j hi hj
        rw [cG (k + 1) i j hi hj] at this
        exact this
  -- but the last graph has no crossed move
  have last := (crossed (2 * n) (Nat.le_refl _) a b ha hb).1
  rw [v1] at last
  have : l (1 - a) (1 - b) ≤ l a b + (2 * n - 2 * n) * A := last
  rw [Nat.sub_self, Nat.zero_mul] at this
  omega

/-- **The criterion.**  On graphs with at most two vertices the rule has a scheduler that never merges two graphs that
    can move, if and only if it is balanced. -/
theorem some_iff : (∃ s : Scheduler r, Good s) ↔ Balanced r := by
  constructor
  · rintro ⟨s, hs⟩; exact balanced_of_good h2 hs
  · intro hb
    obtain ⟨s, hs⟩ := heavier_exists h2
    exact ⟨s, heavier_good h2 hb hs⟩

/-- A step makes no third vertex. -/
theorem target_two {S T : Graph} (h : Step r S T) (hS : AtMostTwo S) : AtMostTwo T := by
  obtain ⟨C, m, h⟩ := h; exact ⟨m 0, m 1, target_on h2 h hS⟩

/-- A step loses no vertex. -/
theorem source_two {S T : Graph} (h : Step r S T) (hT : AtMostTwo T) : AtMostTwo S := by
  obtain ⟨C, m, h⟩ := h; obtain ⟨p, q, hpq⟩ := hT; exact ⟨p, q, fun x hx => hpq x (keeps h2 h hx)⟩

/-- **Every scheduler is good on two vertices if and only if the change is symmetric.** -/
theorem every_iff : (∀ s : Scheduler r, Good s) ↔ Symmetric r := by
  constructor
  · intro h
    apply symmetric_of_unique h2
    intro S₁ S₂ T₁ T₂ hT h₁ h₂ hi
    have a₁ := source_two h2 h₁ hT
    have a₂ := source_two h2 h₂ (atMostTwo_iso hT hi)
    obtain ⟨s, hs⟩ := exists_meeting h₁ h₂ hi
    exact h s S₁ S₂ a₁ a₂ ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ hs
  · intro h s G G' a _ hG hG' hi
    exact unique_of_symmetric h2 h G G' _ _ (target_two h2 (s.step G hG) a) (s.step G hG) (s.step G' hG') hi

/-- **The July theorem on two vertices.**  Its hypotheses hold for every step to a graph with at most two vertices if and
    only if the change is symmetric.  On all graphs they hold only for rules that change nothing (`rigidity_rules`). -/
theorem july_iff : (∀ S T, AtMostTwo T → Step r S T → Unambiguous r S T) ↔ Symmetric r := by
  constructor
  · intro h
    apply symmetric_of_unique h2
    intro S₁ S₂ T₁ T₂ hT h₁ h₂ hi
    exact rigidity_step (fun x hx => (h2.2 x).2 ((h2.1 x).1 hx)) (h S₁ T₁ hT h₁) h₂ hi.symm
  · intro h S T hT hs C n hn hp
    have inj : InjOn n r.var := fun x y hx hy hxy =>
      hn x y ((h2.2 x).2 ((var_iff h2 x).1 hx)) ((h2.2 y).2 ((var_iff h2 y).1 hy)) hxy
    exact unique_of_symmetric h2 h S _ T T hT hs
      ⟨C, n, inj, fun x hx => absurd hx (no_fresh h2 x), List.Perm.refl _, hp⟩ (Iso.refl T)

end

/-! ### the condition in numbers -/

/-- `x ≤ y` whenever `p < q`, and the other way round, is one product. -/
theorem product_iff (p q x y : Int) : ((p < q → x ≤ y) ∧ (q < p → y ≤ x)) ↔ 0 ≤ (x - y) * (p - q) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases Int.lt_trichotomy p q with h | h | h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by have := h1 h; omega) (by omega)
    · subst h; rw [Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
    · exact Int.mul_nonneg (by have := h2 h; omega) (by omega)
  · intro h
    constructor
    · intro hpq
      refine Classical.byContradiction fun hn => ?_
      have := Int.mul_neg_of_pos_of_neg (a := x - y) (b := p - q) (by omega) (by omega)
      omega
    · intro hpq
      refine Classical.byContradiction fun hn => ?_
      have := Int.mul_neg_of_neg_of_pos (a := x - y) (b := p - q) (by omega) (by omega)
      omega

/-- The condition as in the text: with `L` and `R` for the edge numbers of the two sides and `D = R - L`,
    `(D xx - D yy) (L xx - L yy) >= 0` and `(D xy - D yx) (L xy - L yx) >= 0`. -/
theorem balanced_iff (r : Rule) : Balanced r ↔
    0 ≤ alpha r * ((r.lhs.count (0, 0) : Int) - r.lhs.count (1, 1)) ∧
    0 ≤ beta r * ((r.lhs.count (0, 1) : Int) - r.lhs.count (1, 0)) := by
  rw [alpha, beta, ← product_iff, ← product_iff]
  constructor
  · intro h
    have h00 := h 0 0 (by omega) (by omega)
    have h11 := h 1 1 (by omega) (by omega)
    have h01 := h 0 1 (by omega) (by omega)
    have h10 := h 1 0 (by omega) (by omega)
    simp only [Nat.sub_zero, Nat.sub_self] at h00 h11 h01 h10
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ a b ha hb
    rcases two_cases ha with rfl | rfl <;> rcases two_cases hb with rfl | rfl <;>
      simp only [Nat.sub_zero, Nat.sub_self] <;> omega

/-- The edge numbers of the two sides in the order `(00, 01, 10, 11)`. -/
def numbersOf (r : Rule) : (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) :=
  ((r.lhs.count (0, 0), r.lhs.count (0, 1), r.lhs.count (1, 0), r.lhs.count (1, 1)),
   (r.rhs.count (0, 0), r.rhs.count (0, 1), r.rhs.count (1, 0), r.rhs.count (1, 1)))

def balancedNumbers (p : (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) : Bool :=
  decide (0 ≤ (((p.2.1 : Int) + p.1.2.2.2) - (p.2.2.2.2 + p.1.1)) * ((p.1.1 : Int) - p.1.2.2.2)) &&
  decide (0 ≤ (((p.2.2.1 : Int) + p.1.2.2.1) - (p.2.2.2.1 + p.1.2.1)) * ((p.1.2.1 : Int) - p.1.2.2.1))

def symmetricNumbers (p : (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) : Bool :=
  decide (p.2.1 + p.1.2.2.2 = p.2.2.2.2 + p.1.1) && decide (p.2.2.1 + p.1.2.2.1 = p.2.2.2.1 + p.1.2.1)

theorem balanced_iff_numbers (r : Rule) : Balanced r ↔ balancedNumbers (numbersOf r) = true := by
  rw [balanced_iff, balancedNumbers, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact Iff.rfl

theorem symmetric_iff_numbers (r : Rule) : Symmetric r ↔ symmetricNumbers (numbersOf r) = true := by
  rw [symmetricNumbers, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro h; exact ⟨h 0 0 (by omega) (by omega), h 0 1 (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩ a b ha hb
    simp only [numbersOf] at h1 h2
    rcases two_cases ha with rfl | rfl <;> rcases two_cases hb with rfl | rfl <;>
      simp only [Nat.sub_zero, Nat.sub_self] <;> omega

/-- The 136 rules of August, each once.  Of the two forms of a rule the one of `August.lean` is taken. -/
def rules136 : List ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) :=
  (ruleNumbers.filter fun p => decide (code p < code (August.flip p.1, August.flip p.2))).map
    fun p => (August.flip p.1, August.flip p.2)

/-- **The 136 rules of August**: 17 are balanced, and 3 of these are symmetric.  So 3 rules are good under every
    scheduler, 14 more under some scheduler, and 119 under none. -/
theorem numbers : rules136.length = 136 ∧ (rules136.filter balancedNumbers).length = 17 ∧
    (rules136.filter symmetricNumbers).length = 3 ∧
    (rules136.filter fun p => symmetricNumbers p && !balancedNumbers p).length = 0 ∧
    (rules136.filter fun p => !balancedNumbers p).length = 119 := by decide +kernel

/-- The 17 rules.  The first one with each left side is one of the three rules of August. -/
theorem the_17 : ∀ p, p ∈ rules136.filter balancedNumbers ↔ p ∈
    [((1,1,1,0), (2,0,0,1)), ((1,1,1,0), (2,1,0,0)), ((1,1,1,0), (2,0,1,0)), ((1,1,1,0), (1,2,0,0)), ((1,1,1,0), (1,0,2,0)),
     ((1,1,0,1), (0,2,1,0)), ((1,1,0,1), (2,1,0,0)), ((1,1,0,1), (1,2,0,0)), ((1,1,0,1), (0,3,0,0)), ((1,1,0,1), (0,2,0,1)),
     ((1,1,0,1), (0,1,0,2)),
     ((0,2,1,0), (1,1,0,1)), ((0,2,1,0), (2,1,0,0)), ((0,2,1,0), (1,2,0,0)), ((0,2,1,0), (0,3,0,0)), ((0,2,1,0), (0,2,0,1)),
     ((0,2,1,0), (0,1,0,2))] := by
  have h : ∀ A B : List ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)), (A.all fun p => B.contains p) = true →
      (B.all fun p => A.contains p) = true → ∀ p, p ∈ A ↔ p ∈ B := by
    intro A B h1 h2 p
    exact ⟨fun hp => List.contains_iff_mem.1 (List.all_eq_true.1 h1 p hp), fun hp => List.contains_iff_mem.1 (List.all_eq_true.1 h2 p hp)⟩
  exact h _ _ (by decide +kernel) (by decide +kernel)

end TwoVertices
end Sched
