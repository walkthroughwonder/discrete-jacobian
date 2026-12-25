/-
  Sched/August.lean -- the result of August 2026 on two vertices ("AI+ / CI-"), on graphs and on exact occurrences.

  1. `criterion`      a rule with two variables on both sides has at most one predecessor class for every target with at
                      most two vertices if and only if its change is symmetric under the exchange of the variables.
                      All predecessors are allowed, on any number of vertices, and there is no bound on the edges.
  2. `three_rules`    among the changing 3 -> 3 rules with connected left side these are exactly three rules;
                      `grammar_136` counts the rules of this grammar.
  3. `two_orders`     each of the three rules has two complete histories with the same start and the same end, one with
                      two independent events, the other with one event after the other.
  4. `chain_below_six` with at most five edges every event uses an edge that the event just before it has made, so the
                      events form a chain; `same_number` fixes the number of events by start and end.  So histories
                      with the same start and the same end differ in the order of events only from six edges on.
  5. `three_vertices` with three vertices each of the three rules has a target with two different predecessors.
  6. `global_failure` without the bound on the vertices no rule that keeps its vertices and changes something has at most
                      one predecessor class for every target.
-/
import Sched.Cancel
import Sched.Search
namespace Sched
namespace August

/-- Both sides of the rule use exactly the variables 0 and 1. -/
def TwoVar (r : Rule) : Prop := (∀ x, V r.lhs x ↔ x < 2) ∧ (∀ x, V r.rhs x ↔ x < 2)

/-- The exchange of the two variables. -/
def sw (x : Nat) : Nat := 1 - x

/-- The change `R - L` of the edge numbers is the same after the exchange (written without subtraction). -/
def Symmetric (r : Rule) : Prop := ∀ a b, a < 2 → b < 2 →
  r.rhs.count (a, b) + r.lhs.count (1 - a, 1 - b) = r.rhs.count (1 - a, 1 - b) + r.lhs.count (a, b)

def AtMostTwo (G : Graph) : Prop := ∃ p q, ∀ x, V G x → x = p ∨ x = q

/-- At most one predecessor class for every target with at most two vertices. -/
def UniquePast (r : Rule) : Prop := ∀ S₁ S₂ T₁ T₂, AtMostTwo T₁ → Step r S₁ T₁ → Step r S₂ T₂ → Iso T₁ T₂ → Iso S₁ S₂

theorem count_zero {G : Graph} {e : Edge} (h : ¬ (V G e.1 ∧ V G e.2)) : G.count e = 0 := by
  rw [List.count_eq_zero]; intro he; exact h ⟨V_fst he, V_snd he⟩

section
variable {r : Rule} (h2 : TwoVar r)
include h2

theorem var_iff (x : Nat) : r.var x ↔ x < 2 := by
  unfold Rule.var; rw [h2.1 x, h2.2 x]; exact or_self_iff

/-- Edge numbers of source and target of a step on the two matched vertices. -/
theorem step_count {S T C : Graph} {m : Nat → Nat} (h : StepAt r S T C m) {i j : Nat} (hi : i < 2) (hj : j < 2) :
    S.count (m i, m j) + r.rhs.count (i, j) = T.count (m i, m j) + r.lhs.count (i, j) := by
  have e1 := h.src.count_eq (m i, m j)
  have e2 := h.tgt.count_eq (m i, m j)
  have hv : r.var i ∧ r.var j := ⟨(var_iff h2 i).2 hi, (var_iff h2 j).2 hj⟩
  have c1 := count_map_ren h.inj (i, j) hv r.lhs (fun v hv => Or.inl hv)
  have c2 := count_map_ren h.inj (i, j) hv r.rhs (fun v hv => Or.inr hv)
  simp only [ren] at c1 c2
  rw [List.count_append, c1] at e1
  rw [List.count_append, c2] at e2
  omega

/-- The rule keeps its vertices: a source has no vertex that its target does not have. -/
theorem keeps {S T C : Graph} {m : Nat → Nat} (h : StepAt r S T C m) {x : Nat} (hx : V S x) : V T x := by
  rcases V_append.1 ((V_perm h.src).1 hx) with h1 | h1
  · exact (V_perm h.tgt).2 (V_append.2 (Or.inl h1))
  · obtain ⟨u, hu, rfl⟩ := V_map.1 h1
    exact (V_perm h.tgt).2 (V_append.2 (Or.inr (V_map.2 ⟨u, (h2.2 u).2 ((h2.1 u).1 hu), rfl⟩)))

theorem hits {S T C : Graph} {m : Nat → Nat} (h : StepAt r S T C m) {i : Nat} (hi : i < 2) : V T (m i) :=
  (V_perm h.tgt).2 (V_append.2 (Or.inr (V_map.2 ⟨i, (h2.2 i).2 hi, rfl⟩)))

theorem differ {S T C : Graph} {m : Nat → Nat} (h : StepAt r S T C m) : m 0 ≠ m 1 := by
  intro e; have := h.inj 0 1 ((var_iff h2 0).2 (by omega)) ((var_iff h2 1).2 (by omega)) e; omega

/-- **Sufficiency.** -/
theorem unique_of_symmetric (hs : Symmetric r) : UniquePast r := by
  intro S₁ S₂ T₁ T₂ ⟨p, q, hpq⟩ ⟨C₁, m₁, h₁⟩ ⟨C₂, m₂, h₂⟩ ⟨φ, hφ, hp⟩
  -- the matched vertices are all vertices of the targets
  have a0 := hpq _ (hits h2 h₁ (i := 0) (by omega))
  have a1 := hpq _ (hits h2 h₁ (i := 1) (by omega))
  have d1 := differ h2 h₁
  have d2 := differ h2 h₂
  have T1 : ∀ x, V T₁ x → x = m₁ 0 ∨ x = m₁ 1 := by
    intro x hx; have := hpq x hx; omega
  have T2 : ∀ x, V T₂ x → x = φ (m₁ 0) ∨ x = φ (m₁ 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := V_map.1 ((V_perm hp).2 hx)
    rcases T1 y hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have b0 := T2 _ (hits h2 h₂ (i := 0) (by omega))
  have b1 := T2 _ (hits h2 h₂ (i := 1) (by omega))
  -- so the isomorphism of the targets matches the two places, straight or crossed
  have key : ∀ i, i < 2 → ∃ i', i' < 2 ∧ φ (m₁ i') = m₂ i ∧
      ((φ (m₁ 0) = m₂ 0 → i' = i) ∧ (φ (m₁ 0) ≠ m₂ 0 → i' = 1 - i)) := by
    intro i hi
    by_cases h0 : φ (m₁ 0) = m₂ 0
    · refine ⟨i, hi, ?_, fun _ => rfl, fun h => absurd h0 h⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact h0
      · omega
    · refine ⟨1 - i, by omega, ?_, fun h => absurd h h0, fun _ => rfl⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · show φ (m₁ 1) = m₂ 0; omega
      · show φ (m₁ 0) = m₂ 1; omega
  have T2' : ∀ x, V T₂ x → ∃ i, i < 2 ∧ x = m₂ i := by
    intro x hx
    have := T2 x hx
    by_cases h0 : x = m₂ 0
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, by omega⟩
  refine ⟨φ, fun x y hx hy => hφ x y (keeps h2 h₁ hx) (keeps h2 h₁ hy), ?_⟩
  rw [List.perm_iff_count]
  intro e
  by_cases he : V T₂ e.1 ∧ V T₂ e.2
  · obtain ⟨i, hi, e1⟩ := T2' _ he.1
    obtain ⟨j, hj, e2⟩ := T2' _ he.2
    obtain ⟨i', hi', p1, c1, c1'⟩ := key i hi
    obtain ⟨j', hj', p2, c2, c2'⟩ := key j hj
    have hee : e = ren φ (m₁ i', m₁ j') := by
      show e = (φ (m₁ i'), φ (m₁ j')); rw [p1, p2, ← e1, ← e2]
    have hv : V T₁ (m₁ i') ∧ V T₁ (m₁ j') := ⟨hits h2 h₁ hi', hits h2 h₁ hj'⟩
    have q1 := count_map_ren hφ (m₁ i', m₁ j') hv S₁ (fun v hv => keeps h2 h₁ hv)
    have q2 := count_map_ren hφ (m₁ i', m₁ j') hv T₁ (fun v hv => hv)
    have q3 := hp.count_eq e
    have q4 := step_count h2 h₁ hi' hj'
    have q5 := step_count h2 h₂ hi hj
    rw [← hee] at q1 q2
    have hee2 : e = (m₂ i, m₂ j) := by rw [← e1, ← e2]
    rw [← hee2] at q5
    have q6 : r.rhs.count (i, j) + r.lhs.count (i', j') = r.rhs.count (i', j') + r.lhs.count (i, j) := by
      by_cases h0 : φ (m₁ 0) = m₂ 0
      · rw [c1 h0, c2 h0]
      · rw [c1' h0, c2' h0]; exact hs i j hi hj
    omega
  · rw [count_zero (fun h => he ⟨(V_perm hp).1 ?_, (V_perm hp).1 ?_⟩), count_zero (fun h => he ⟨keeps h2 h₂ h.1, keeps h2 h₂ h.2⟩)]
    · obtain ⟨x, hx, h'⟩ := V_map.1 h.1; exact V_map.2 ⟨x, keeps h2 h₁ hx, h'⟩
    · obtain ⟨x, hx, h'⟩ := V_map.1 h.2; exact V_map.2 ⟨x, keeps h2 h₁ hx, h'⟩


/-- **Necessity.**  The target `R + σR + (0,0)` can be read in two ways. -/
theorem symmetric_of_unique (hu : UniquePast r) : Symmetric r := by
  have sws : ∀ a, a < 2 → sw (sw a) = a := by intro a ha; simp only [sw]; omega
  have swinj : InjOn sw (fun x => x < 2) := by intro x y hx hy h; simp only [sw] at h; omega
  have VL : ∀ x, V (r.lhs.map (ren sw)) x → x < 2 := by
    intro x hx; obtain ⟨u, _, rfl⟩ := V_map.1 hx; simp only [sw]; omega
  have VR : ∀ x, V (r.rhs.map (ren sw)) x → x < 2 := by
    intro x hx; obtain ⟨u, _, rfl⟩ := V_map.1 hx; simp only [sw]; omega
  have V0 : ∀ x, V [((0 : Nat), (0 : Nat))] x → x < 2 := by
    rintro x ⟨e, he, hx⟩; rw [List.mem_singleton] at he; subst he; rcases hx with rfl | rfl <;> omega
  let S₁ : Graph := (r.rhs.map (ren sw) ++ [(0, 0)]) ++ r.lhs
  let T₁ : Graph := (r.rhs.map (ren sw) ++ [(0, 0)]) ++ r.rhs
  let S₂ : Graph := (r.rhs ++ [(0, 0)]) ++ r.lhs.map (ren sw)
  let T₂ : Graph := (r.rhs ++ [(0, 0)]) ++ r.rhs.map (ren sw)
  have nofresh : ∀ x, ¬ r.fresh x := fun x hx => hx.2 ((h2.1 x).2 ((h2.2 x).1 hx.1))
  have s₁ : Step r S₁ T₁ := ⟨_, id, fun _ _ _ _ h => h, fun x hx => absurd hx (nofresh x),
    by rw [map_ren_id (f := id) (fun _ _ => rfl)], by rw [map_ren_id (f := id) (fun _ _ => rfl)]⟩
  have s₂ : Step r S₂ T₂ := ⟨_, sw, fun x y hx hy h => swinj x y ((var_iff h2 x).1 hx) ((var_iff h2 y).1 hy) h,
    fun x hx => absurd hx (nofresh x), List.Perm.refl _, List.Perm.refl _⟩
  have hT : T₁.Perm T₂ := by
    rw [List.perm_iff_count]; intro e; simp only [T₁, T₂, List.count_append]; omega
  have two : AtMostTwo T₁ := by
    refine ⟨0, 1, fun x hx => ?_⟩
    have : x < 2 := by
      rcases V_append.1 hx with h | h
      · rcases V_append.1 h with h | h
        · exact VR x h
        · exact V0 x h
      · exact (h2.2 x).1 h
    omega
  have VS₂ : ∀ x, V S₂ x → x < 2 := by
    intro x hx
    rcases V_append.1 hx with h | h
    · rcases V_append.1 h with h | h
      · exact (h2.2 x).1 h
      · exact V0 x h
    · exact VL x h
  have VS₁ : ∀ x, x < 2 → V S₁ x := fun x hx => V_append.2 (Or.inr ((h2.1 x).2 hx))
  obtain ⟨f, hf, hp⟩ := hu S₁ S₂ T₁ T₂ two s₁ s₂ (Iso.of_perm hT)
  have f0 : f 0 < 2 := VS₂ _ ((V_perm hp).1 (V_map.2 ⟨0, VS₁ 0 (by omega), rfl⟩))
  have f1 : f 1 < 2 := VS₂ _ ((V_perm hp).1 (V_map.2 ⟨1, VS₁ 1 (by omega), rfl⟩))
  have f01 : f 0 ≠ f 1 := fun h => by have := hf 0 1 (VS₁ 0 (by omega)) (VS₁ 1 (by omega)) h; omega
  have cS : ∀ a b, a < 2 → b < 2 → S₁.count (a, b) = S₂.count (f a, f b) := by
    intro a b ha hb
    rw [← hp.count_eq]
    exact (count_map_ren hf (a, b) ⟨VS₁ a ha, VS₁ b hb⟩ S₁ (fun _ h => h)).symm
  -- edge numbers of the exchanged sides
  have cR : ∀ a b, a < 2 → b < 2 → (r.rhs.map (ren sw)).count (a, b) = r.rhs.count (1 - a, 1 - b) := by
    intro a b ha hb
    have := count_map_ren swinj (1 - a, 1 - b) ⟨by show 1 - a < 2; omega, by show 1 - b < 2; omega⟩ r.rhs (fun v hv => (h2.2 v).1 hv)
    have e : ren sw (1 - a, 1 - b) = (a, b) := by
      show (sw (sw a), sw (sw b)) = (a, b); rw [sws a ha, sws b hb]
    rwa [e] at this
  have cL : ∀ a b, a < 2 → b < 2 → (r.lhs.map (ren sw)).count (a, b) = r.lhs.count (1 - a, 1 - b) := by
    intro a b ha hb
    have := count_map_ren swinj (1 - a, 1 - b) ⟨by show 1 - a < 2; omega, by show 1 - b < 2; omega⟩ r.lhs (fun v hv => (h2.1 v).1 hv)
    have e : ren sw (1 - a, 1 - b) = (a, b) := by
      show (sw (sw a), sw (sw b)) = (a, b); rw [sws a ha, sws b hb]
    rwa [e] at this
  by_cases h0 : f 0 = 0
  · have h1 : f 1 = 1 := by omega
    have hid : ∀ a, a < 2 → f a = a := by
      intro a ha; have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · exact h0
      · exact h1
    intro a b ha hb
    have h := cS a b ha hb
    rw [hid a ha, hid b hb] at h
    simp only [S₁, S₂, List.count_append, cR a b ha hb, cL a b ha hb] at h
    omega
  · exfalso
    have h0' : f 0 = 1 := by omega
    have h := cS 0 0 (by omega) (by omega)
    rw [h0'] at h
    have g : ([((0 : Nat), (0 : Nat))] : Graph).count (1, 1) = 0 := by decide
    have g' : ([((0 : Nat), (0 : Nat))] : Graph).count (0, 0) = 1 := by decide
    have k1 : (r.rhs.map (ren sw)).count (0, 0) = r.rhs.count (1, 1) := cR 0 0 (by omega) (by omega)
    have k2 : (r.lhs.map (ren sw)).count (1, 1) = r.lhs.count (0, 0) := cL 1 1 (by omega) (by omega)
    simp only [S₁, S₂, List.count_append, k1, k2, g, g'] at h
    omega

/-- **The criterion**, on graphs and without a bound on the edges. -/
theorem criterion : UniquePast r ↔ Symmetric r :=
  ⟨symmetric_of_unique h2, unique_of_symmetric h2⟩

end

/-! ### the grammar and the three rules -/

/-- Changing `3 -> 3` rules on two variables with connected left side. -/
def Grammar (r : Rule) : Prop :=
  TwoVar r ∧ r.lhs.length = 3 ∧ r.rhs.length = 3 ∧ (∃ e ∈ r.lhs, e.1 ≠ e.2) ∧ ¬ r.rhs.Perm r.lhs

/-- The same rule, up to the order of the edges and the exchange of the variables. -/
def Same (r q : Rule) : Prop :=
  (r.lhs.Perm q.lhs ∧ r.rhs.Perm q.rhs) ∨ (r.lhs.Perm (q.lhs.map (ren sw)) ∧ r.rhs.Perm (q.rhs.map (ren sw)))

def R53 : Rule := ⟨[(0,0),(0,1),(1,0)], [(0,0),(0,0),(1,1)]⟩
def R77 : Rule := ⟨[(0,0),(0,1),(1,1)], [(0,1),(0,1),(1,0)]⟩
def R124 : Rule := ⟨[(0,1),(0,1),(1,0)], [(0,0),(0,1),(1,1)]⟩

theorem length_eq_counts : ∀ {G : Graph}, (∀ x, V G x → x < 2) →
    G.length = G.count (0, 0) + G.count (0, 1) + G.count (1, 0) + G.count (1, 1)
  | [], _ => rfl
  | e :: G, h => by
    have ih := length_eq_counts (G := G) (fun x hx => h x (V_cons.2 (Or.inr hx)))
    have h1 := h e.1 (V_cons.2 (Or.inl (Or.inl rfl)))
    have h2 := h e.2 (V_cons.2 (Or.inl (Or.inr rfl)))
    obtain ⟨a, b⟩ := e
    simp only at h1 h2
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [ih] <;> omega

theorem perm_of_four {G H : Graph} (hG : ∀ x, V G x → x < 2) (hH : ∀ x, V H x → x < 2)
    (h00 : G.count (0, 0) = H.count (0, 0)) (h01 : G.count (0, 1) = H.count (0, 1))
    (h10 : G.count (1, 0) = H.count (1, 0)) (h11 : G.count (1, 1) = H.count (1, 1)) : G.Perm H := by
  rw [List.perm_iff_count]
  rintro ⟨a, b⟩
  by_cases h : a < 2 ∧ b < 2
  · have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
  · rw [count_zero (fun hv => h ⟨hG _ hv.1, hG _ hv.2⟩), count_zero (fun hv => h ⟨hH _ hv.1, hH _ hv.2⟩)]

theorem lt_of_all {G : Graph} (h : G.all (fun e => decide (e.1 < 2) && decide (e.2 < 2)) = true) : ∀ x, V G x → x < 2 := by
  rintro x ⟨e, he, hx⟩
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rcases hx with rfl | rfl
  · exact this.1
  · exact this.2

/-- The edge numbers `(00, 01, 10, 11)` of the two sides of a symmetric rule. -/
theorem numbers {a b c d a' b' c' d' : Nat} (eL : 3 = a + b + c + d) (eR : 3 = a' + b' + c' + d')
    (s1 : a' + d = d' + a) (s2 : b' + c = c' + b) (cross : 0 < b + c)
    (change : ¬ (a' = a ∧ b' = b ∧ c' = c ∧ d' = d)) :
    ((a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∧ (a' = 2 ∧ b' = 0 ∧ c' = 0 ∧ d' = 1)) ∨
    ((a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∧ (a' = 1 ∧ b' = 0 ∧ c' = 0 ∧ d' = 2)) ∨
    ((a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∧ (a' = 0 ∧ b' = 2 ∧ c' = 1 ∧ d' = 0)) ∨
    ((a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∧ (a' = 0 ∧ b' = 1 ∧ c' = 2 ∧ d' = 0)) ∨
    ((a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 0) ∧ (a' = 1 ∧ b' = 1 ∧ c' = 0 ∧ d' = 1)) ∨
    ((a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 0) ∧ (a' = 1 ∧ b' = 0 ∧ c' = 1 ∧ d' = 1)) := by
  have hne : a' ≠ a := fun h => change ⟨h, by omega, by omega, by omega⟩
  have hk : a' = a + 1 ∨ a = a' + 1 := by omega
  rcases hk with hk | hk
  · have : a = 1 ∨ d = 1 ∨ b = 2 ∨ c = 2 := by omega
    rcases this with h | h | h | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  · have : b = 1 ∨ c = 1 := by omega
    rcases this with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

/-- **Exactly three rules of the grammar are symmetric.** -/
theorem symmetric_iff_three {r : Rule} (hg : Grammar r) : Symmetric r ↔ Same r R53 ∨ Same r R77 ∨ Same r R124 := by
  obtain ⟨h2, hL, hR, ⟨c, hc, hcc⟩, hne⟩ := hg
  have bL : ∀ x, V r.lhs x → x < 2 := fun x hx => (h2.1 x).1 hx
  have bR : ∀ x, V r.rhs x → x < 2 := fun x hx => (h2.2 x).1 hx
  have eL := length_eq_counts bL
  have eR := length_eq_counts bR
  constructor
  · intro hs
    have s1 := hs 0 0 (by omega) (by omega)
    have s2 := hs 0 1 (by omega) (by omega)
    simp only [Nat.sub_zero, Nat.sub_self] at s1 s2
    have cross : 0 < r.lhs.count (0, 1) + r.lhs.count (1, 0) := by
      have k := List.count_pos_iff.2 hc
      have k1 := bL _ (V_fst hc)
      have k2 := bL _ (V_snd hc)
      obtain ⟨a, b⟩ := c
      simp only at k k1 k2 hcc
      have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have change : ¬ (r.rhs.count (0, 0) = r.lhs.count (0, 0) ∧ r.rhs.count (0, 1) = r.lhs.count (0, 1) ∧
        r.rhs.count (1, 0) = r.lhs.count (1, 0) ∧ r.rhs.count (1, 1) = r.lhs.count (1, 1)) :=
      fun h => hne (perm_of_four bR bL h.1 h.2.1 h.2.2.1 h.2.2.2)
    have six := numbers (hL.symm.trans eL) (hR.symm.trans eR) s1 s2 cross change
    have fin : ∀ (G H : Graph) (n00 n01 n10 n11 : Nat), (∀ x, V G x → x < 2) →
        H.all (fun e => decide (e.1 < 2) && decide (e.2 < 2)) = true →
        G.count (0,0) = n00 → G.count (0,1) = n01 → G.count (1,0) = n10 → G.count (1,1) = n11 →
        H.count (0,0) = n00 → H.count (0,1) = n01 → H.count (1,0) = n10 → H.count (1,1) = n11 → G.Perm H := by
      intro G H n00 n01 n10 n11 g h a1 a2 a3 a4 b1 b2 b3 b4
      exact perm_of_four g (lt_of_all h) (a1.trans b1.symm) (a2.trans b2.symm) (a3.trans b3.symm) (a4.trans b4.symm)
    rcases six with ⟨⟨a, b, c, d⟩, a', b', c', d'⟩ | ⟨⟨a, b, c, d⟩, a', b', c', d'⟩ | ⟨⟨a, b, c, d⟩, a', b', c', d'⟩ |
      ⟨⟨a, b, c, d⟩, a', b', c', d'⟩ | ⟨⟨a, b, c, d⟩, a', b', c', d'⟩ | ⟨⟨a, b, c, d⟩, a', b', c', d'⟩
    · exact Or.inl (Or.inl ⟨fin _ R53.lhs 1 1 1 0 bL (by decide) a b c d (by decide) (by decide) (by decide) (by decide),
        fin _ R53.rhs 2 0 0 1 bR (by decide) a' b' c' d' (by decide) (by decide) (by decide) (by decide)⟩)
    · exact Or.inl (Or.inr ⟨fin _ (R53.lhs.map (ren sw)) 0 1 1 1 bL (by decide) a b c d (by decide) (by decide) (by decide) (by decide),
        fin _ (R53.rhs.map (ren sw)) 1 0 0 2 bR (by decide) a' b' c' d' (by decide) (by decide) (by decide) (by decide)⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨fin _ R77.lhs 1 1 0 1 bL (by decide) a b c d (by decide) (by decide) (by decide) (by decide),
        fin _ R77.rhs 0 2 1 0 bR (by decide) a' b' c' d' (by decide) (by decide) (by decide) (by decide)⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨fin _ (R77.lhs.map (ren sw)) 1 0 1 1 bL (by decide) a b c d (by decide) (by decide) (by decide) (by decide),
        fin _ (R77.rhs.map (ren sw)) 0 1 2 0 bR (by decide) a' b' c' d' (by decide) (by decide) (by decide) (by decide)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨fin _ R124.lhs 0 2 1 0 bL (by decide) a b c d (by decide) (by decide) (by decide) (by decide),
        fin _ R124.rhs 1 1 0 1 bR (by decide) a' b' c' d' (by decide) (by decide) (by decide) (by decide)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨fin _ (R124.lhs.map (ren sw)) 0 1 2 0 bL (by decide) a b c d (by decide) (by decide) (by decide) (by decide),
        fin _ (R124.rhs.map (ren sw)) 1 0 1 1 bR (by decide) a' b' c' d' (by decide) (by decide) (by decide) (by decide)⟩))
  · have base : ∀ (L R : Graph), r.lhs.Perm L → r.rhs.Perm R →
        (∀ a, a < 2 → ∀ b, b < 2 → R.count (a, b) + L.count (1 - a, 1 - b) = R.count (1 - a, 1 - b) + L.count (a, b)) → Symmetric r := by
      intro L R hL hR h a b ha hb
      rw [hL.count_eq, hL.count_eq, hR.count_eq, hR.count_eq]; exact h a ha b hb
    rintro ((h | h) | (h | h) | (h | h)) <;> exact base _ _ h.1 h.2 (by decide)

/-- **Exactly three rules of the grammar have at most one predecessor class for every target on two vertices.** -/
theorem three_rules {r : Rule} (hg : Grammar r) : UniquePast r ↔ Same r R53 ∨ Same r R77 ∨ Same r R124 :=
  (criterion hg.1).trans (symmetric_iff_three hg)

/-- The three rules belong to the grammar and are different. -/
theorem three_different : (¬ Same R53 R77 ∧ ¬ Same R53 R124 ∧ ¬ Same R77 R124) := by
  have no : ∀ {A B : Graph} (e : Edge), A.count e ≠ B.count e → ¬ A.Perm B := fun e h hp => h (hp.count_eq e)
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact no (1, 0) (by decide) h
    · exact no (0, 1) (by decide) h
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact no (0, 0) (by decide) h
    · exact no (0, 0) (by decide) h
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact no (0, 0) (by decide) h
    · exact no (0, 0) (by decide) h


/-- The number of rules in the grammar.  A side is given by its edge numbers `(00, 01, 10, 11)`; the exchange of the
    variables reverses them, and of the two forms of a rule the smaller one is counted. -/
def sidesOf : List (Nat × Nat × Nat × Nat) :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b => (List.range 4).flatMap fun c =>
    (List.range 4).filterMap fun d =>
      if a + b + c + d = 3 ∧ 0 < a + b + c ∧ 0 < b + c + d then some (a, b, c, d) else none

def code (p : (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) : Nat :=
  let f := fun q : Nat × Nat × Nat × Nat => ((q.1 * 4 + q.2.1) * 4 + q.2.2.1) * 4 + q.2.2.2
  f p.1 * 256 + f p.2

def flip (q : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat := (q.2.2.2, q.2.2.1, q.2.1, q.1)

def ruleNumbers : List ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) :=
  sidesOf.flatMap fun l => sidesOf.filterMap fun r => if 0 < l.2.1 + l.2.2.1 ∧ r ≠ l then some (l, r) else none

theorem grammar_136 : ruleNumbers.length = 272 ∧ (∀ p ∈ ruleNumbers, code p ≠ code (flip p.1, flip p.2)) ∧
    (ruleNumbers.filter fun p => decide (code p < code (flip p.1, flip p.2))).length = 136 := by decide +kernel

/-! ### histories: every edge has its own identity -/

/-- A graph with named edges. -/
abbrev Tokens := List (Nat × Edge)

/-- What an event uses up and what it makes. -/
structure Event where
  used : List Nat
  made : List Nat

/-- The event `e` of rule `r` turns `A` into `B`: the edges `X` are used up, the edges `Y` are made under new names. -/
def Fires (r : Rule) (A B : Tokens) (e : Event) : Prop :=
  ∃ (C X Y : Tokens) (m : Nat → Nat), A.Perm (C ++ X) ∧ B.Perm (C ++ Y) ∧ InjOn m r.var ∧
    (∀ x, r.fresh x → ¬ V (A.map Prod.snd) (m x)) ∧
    X.map Prod.snd = r.lhs.map (ren m) ∧ Y.map Prod.snd = r.rhs.map (ren m) ∧
    e.used = X.map Prod.fst ∧ e.made = Y.map Prod.fst ∧ (Y.map Prod.fst).Nodup ∧ ∀ t ∈ Y.map Prod.fst, t ∉ A.map Prod.fst

/-- An event is a step of the graph without the names. -/
theorem Fires.step {r : Rule} {A B : Tokens} {e : Event} (h : Fires r A B e) : Step r (A.map Prod.snd) (B.map Prod.snd) := by
  obtain ⟨C, X, Y, m, hA, hB, hm, hf, hX, hY, _⟩ := h
  refine ⟨C.map Prod.snd, m, hm, hf, ?_, ?_⟩
  · have := hA.map Prod.snd; rwa [List.map_append, hX] at this
  · have := hB.map Prod.snd; rwa [List.map_append, hY] at this

/-- Histories: the events in the order in which they happen. -/
inductive History (r : Rule) : Tokens → List Event → Tokens → Prop
  | nil (A : Tokens) : History r A [] A
  | cons {A B D : Tokens} {e : Event} {es : List Event} : Fires r A B e → History r B es D → History r A (e :: es) D

/-- Nothing more can happen. -/
def Final (r : Rule) (A : Tokens) : Prop := ¬ Active r (A.map Prod.snd)

/-- `f` uses an edge that `e` has made. -/
def Feeds (e f : Event) : Prop := ∃ t ∈ e.made, t ∈ f.used

/-- Two histories with two events each, the same start and the same end: once the second event does not depend on the
    first, once it does. -/
def TwoOrders (r : Rule) : Prop := ∃ (S T T' : Tokens) (a b c d : Event), (S.map Prod.fst).Nodup ∧
  History r S [a, b] T ∧ History r S [c, d] T' ∧ (T.map Prod.snd).Perm (T'.map Prod.snd) ∧ Final r T ∧ Final r T' ∧
  ¬ Feeds a b ∧ Feeds c d

theorem fires_of {r : Rule} (h2 : TwoVar r) {A B : Tokens} (C X Y : Tokens) (m : Nat → Nat) (hm : m 0 ≠ m 1)
    (hA : A.Perm (C ++ X)) (hB : B.Perm (C ++ Y)) (hX : X.map Prod.snd = r.lhs.map (ren m))
    (hY : Y.map Prod.snd = r.rhs.map (ren m)) (hn : (Y.map Prod.fst).Nodup)
    (hnew : ∀ t ∈ Y.map Prod.fst, t ∉ A.map Prod.fst) : Fires r A B ⟨X.map Prod.fst, Y.map Prod.fst⟩ := by
  refine ⟨C, X, Y, m, hA, hB, ?_, ?_, hX, hY, rfl, rfl, hn, hnew⟩
  · intro x y hx hy h
    have h1 := (var_iff h2 x).1 hx
    have h3 := (var_iff h2 y).1 hy
    have : (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by omega
    rcases this with ⟨rfl | rfl, rfl | rfl⟩
    · rfl
    · exact absurd h hm
    · exact absurd h.symm hm
    · rfl
  · intro x hx; exact absurd ((h2.1 x).2 ((h2.2 x).1 hx.1)) hx.2

theorem twoVar_of {r : Rule} (hl : r.lhs.all (fun e => decide (e.1 < 2) && decide (e.2 < 2)) = true)
    (hr : r.rhs.all (fun e => decide (e.1 < 2) && decide (e.2 < 2)) = true)
    (l0 : V r.lhs 0) (l1 : V r.lhs 1) (r0 : V r.rhs 0) (r1 : V r.rhs 1) : TwoVar r := by
  constructor
  · intro x; refine ⟨lt_of_all hl x, fun h => ?_⟩
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> assumption
  · intro x; refine ⟨lt_of_all hr x, fun h => ?_⟩
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> assumption

theorem two53 : TwoVar R53 := twoVar_of (by decide) (by decide) ⟨(0,0), by decide, Or.inl rfl⟩ ⟨(0,1), by decide, Or.inr rfl⟩
  ⟨(0,0), by decide, Or.inl rfl⟩ ⟨(1,1), by decide, Or.inl rfl⟩
theorem two77 : TwoVar R77 := twoVar_of (by decide) (by decide) ⟨(0,0), by decide, Or.inl rfl⟩ ⟨(0,1), by decide, Or.inr rfl⟩
  ⟨(0,1), by decide, Or.inl rfl⟩ ⟨(0,1), by decide, Or.inr rfl⟩
theorem two124 : TwoVar R124 := twoVar_of (by decide) (by decide) ⟨(0,1), by decide, Or.inl rfl⟩ ⟨(0,1), by decide, Or.inr rfl⟩
  ⟨(0,0), by decide, Or.inl rfl⟩ ⟨(1,1), by decide, Or.inl rfl⟩

/-- The three rules belong to the grammar. -/
theorem in_grammar : Grammar R53 ∧ Grammar R77 ∧ Grammar R124 :=
  ⟨⟨two53, rfl, rfl, ⟨(0,1), by decide, by decide⟩, by decide⟩, ⟨two77, rfl, rfl, ⟨(0,1), by decide, by decide⟩, by decide⟩,
   ⟨two124, rfl, rfl, ⟨(0,1), by decide, by decide⟩, by decide⟩⟩

/-- A rule cannot act on a graph in which no edges fit its left side; checked by search. -/
theorem final_of {r : Rule} {A : Tokens} (h : succs r (A.map Prod.snd) = []) : Final r A := by
  rintro ⟨H, hs⟩
  obtain ⟨K, hK, _⟩ := succs_complete hs
  rw [h] at hK; exact absurd hK (List.not_mem_nil)

def S53 : Tokens := [(0,(0,0)),(1,(0,0)),(2,(0,1)),(3,(0,1)),(4,(1,0)),(5,(1,0))]
def S77 : Tokens := [(0,(0,0)),(1,(0,0)),(2,(0,1)),(3,(0,1)),(4,(1,1)),(5,(1,1))]
def S124 : Tokens := [(0,(0,1)),(1,(0,1)),(2,(0,1)),(3,(0,1)),(4,(1,0)),(5,(1,0))]

/-- **Two orders of events for each of the three rules.**  For the first rule these are the two histories shown on the
    page: the first event uses the edges 0, 2, 4; the second uses 1, 3, 5 or 6, 3, 5. -/
theorem two_orders : TwoOrders R53 ∧ TwoOrders R77 ∧ TwoOrders R124 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨S53, [(6,(0,0)),(7,(0,0)),(8,(1,1)),(9,(0,0)),(10,(0,0)),(11,(1,1))],
      [(1,(0,0)),(7,(0,0)),(8,(1,1)),(9,(0,0)),(10,(0,0)),(11,(1,1))], ⟨[0,2,4],[6,7,8]⟩, ⟨[1,3,5],[9,10,11]⟩,
      ⟨[0,2,4],[6,7,8]⟩, ⟨[6,3,5],[9,10,11]⟩, by decide, ?_, ?_, by decide, final_of (by decide), final_of (by decide), ?_, ?_⟩
    · exact .cons (B := [(1,(0,0)),(3,(0,1)),(5,(1,0)),(6,(0,0)),(7,(0,0)),(8,(1,1))])
        (fires_of two53 [(1,(0,0)),(3,(0,1)),(5,(1,0))] [(0,(0,0)),(2,(0,1)),(4,(1,0))] [(6,(0,0)),(7,(0,0)),(8,(1,1))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (.cons (fires_of two53 [(6,(0,0)),(7,(0,0)),(8,(1,1))] [(1,(0,0)),(3,(0,1)),(5,(1,0))] [(9,(0,0)),(10,(0,0)),(11,(1,1))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (.nil _))
    · exact .cons (B := [(1,(0,0)),(3,(0,1)),(5,(1,0)),(6,(0,0)),(7,(0,0)),(8,(1,1))])
        (fires_of two53 [(1,(0,0)),(3,(0,1)),(5,(1,0))] [(0,(0,0)),(2,(0,1)),(4,(1,0))] [(6,(0,0)),(7,(0,0)),(8,(1,1))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (.cons (fires_of two53 [(1,(0,0)),(7,(0,0)),(8,(1,1))] [(6,(0,0)),(3,(0,1)),(5,(1,0))] [(9,(0,0)),(10,(0,0)),(11,(1,1))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (.nil _))
    · unfold Feeds; decide
    · unfold Feeds; decide
  · refine ⟨S77, [(6,(0,1)),(7,(0,1)),(8,(1,0)),(9,(0,1)),(10,(0,1)),(11,(1,0))],
      [(3,(0,1)),(7,(0,1)),(8,(1,0)),(9,(0,1)),(10,(0,1)),(11,(1,0))], ⟨[0,2,4],[6,7,8]⟩, ⟨[1,3,5],[9,10,11]⟩,
      ⟨[0,2,4],[6,7,8]⟩, ⟨[1,6,5],[9,10,11]⟩, by decide, ?_, ?_, by decide, final_of (by decide), final_of (by decide), ?_, ?_⟩
    · exact .cons (B := [(1,(0,0)),(3,(0,1)),(5,(1,1)),(6,(0,1)),(7,(0,1)),(8,(1,0))])
        (fires_of two77 [(1,(0,0)),(3,(0,1)),(5,(1,1))] [(0,(0,0)),(2,(0,1)),(4,(1,1))] [(6,(0,1)),(7,(0,1)),(8,(1,0))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (.cons (fires_of two77 [(6,(0,1)),(7,(0,1)),(8,(1,0))] [(1,(0,0)),(3,(0,1)),(5,(1,1))] [(9,(0,1)),(10,(0,1)),(11,(1,0))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (.nil _))
    · exact .cons (B := [(1,(0,0)),(3,(0,1)),(5,(1,1)),(6,(0,1)),(7,(0,1)),(8,(1,0))])
        (fires_of two77 [(1,(0,0)),(3,(0,1)),(5,(1,1))] [(0,(0,0)),(2,(0,1)),(4,(1,1))] [(6,(0,1)),(7,(0,1)),(8,(1,0))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (.cons (fires_of two77 [(3,(0,1)),(7,(0,1)),(8,(1,0))] [(1,(0,0)),(6,(0,1)),(5,(1,1))] [(9,(0,1)),(10,(0,1)),(11,(1,0))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (.nil _))
    · unfold Feeds; decide
    · unfold Feeds; decide
  · refine ⟨S124, [(6,(0,0)),(7,(0,1)),(8,(1,1)),(9,(0,0)),(10,(0,1)),(11,(1,1))],
      [(3,(0,1)),(6,(0,0)),(8,(1,1)),(9,(0,0)),(10,(0,1)),(11,(1,1))], ⟨[0,1,4],[6,7,8]⟩, ⟨[2,3,5],[9,10,11]⟩,
      ⟨[0,1,4],[6,7,8]⟩, ⟨[2,7,5],[9,10,11]⟩, by decide, ?_, ?_, by decide, final_of (by decide), final_of (by decide), ?_, ?_⟩
    · exact .cons (B := [(2,(0,1)),(3,(0,1)),(5,(1,0)),(6,(0,0)),(7,(0,1)),(8,(1,1))])
        (fires_of two124 [(2,(0,1)),(3,(0,1)),(5,(1,0))] [(0,(0,1)),(1,(0,1)),(4,(1,0))] [(6,(0,0)),(7,(0,1)),(8,(1,1))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (.cons (fires_of two124 [(6,(0,0)),(7,(0,1)),(8,(1,1))] [(2,(0,1)),(3,(0,1)),(5,(1,0))] [(9,(0,0)),(10,(0,1)),(11,(1,1))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (.nil _))
    · exact .cons (B := [(2,(0,1)),(3,(0,1)),(5,(1,0)),(6,(0,0)),(7,(0,1)),(8,(1,1))])
        (fires_of two124 [(2,(0,1)),(3,(0,1)),(5,(1,0))] [(0,(0,1)),(1,(0,1)),(4,(1,0))] [(6,(0,0)),(7,(0,1)),(8,(1,1))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (.cons (fires_of two124 [(3,(0,1)),(6,(0,0)),(8,(1,1))] [(2,(0,1)),(7,(0,1)),(5,(1,0))] [(9,(0,0)),(10,(0,1)),(11,(1,1))] id
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (.nil _))
    · unfold Feeds; decide
    · unfold Feeds; decide

/-! ### six edges are needed -/

theorem Fires.nodup {r : Rule} {A B : Tokens} {e : Event} (h : Fires r A B e) (hA : (A.map Prod.fst).Nodup) :
    (B.map Prod.fst).Nodup := by
  obtain ⟨C, X, Y, m, pA, pB, _, _, _, _, _, _, hn, hnew⟩ := h
  have a := pA.map Prod.fst
  have b := pB.map Prod.fst
  rw [List.map_append] at a b
  rw [b.nodup_iff, List.nodup_append]
  have hA' := (a.nodup_iff.1 hA)
  rw [List.nodup_append] at hA'
  refine ⟨hA'.1, hn, ?_⟩
  intro x hx y hy hxy
  subst hxy
  exact hnew x hy (a.mem_iff.2 (List.mem_append.2 (Or.inl hx)))

/-- **With at most five edges every event uses an edge that the event just before it has made.** -/
theorem below_six {r : Rule} (hL : r.lhs.length = 3) {A B D : Tokens} {e f : Event} (hA : (A.map Prod.fst).Nodup)
    (h5 : A.length ≤ 5) (h₁ : Fires r A B e) (h₂ : Fires r B D f) : Feeds e f := by
  have hB := h₁.nodup hA
  obtain ⟨C, X, Y, m, pA, pB, _, _, hX, _, _, he, _, _⟩ := h₁
  obtain ⟨C', X', Y', m', pB', _, _, _, hX', _, hf, _, _, _⟩ := h₂
  apply Classical.byContradiction
  intro hno
  have lX : X.length = 3 := by have := congrArg List.length hX; simpa [hL] using this
  have lX' : X'.length = 3 := by have := congrArg List.length hX'; simpa [hL] using this
  have lA := pA.length_eq
  rw [List.length_append] at lA
  have b := pB.map Prod.fst
  have b' := pB'.map Prod.fst
  rw [List.map_append] at b b'
  have nX' : (X'.map Prod.fst).Nodup := by
    have := b'.nodup_iff.1 hB
    rw [List.nodup_append] at this; exact this.2.1
  have sub : ∀ t ∈ X'.map Prod.fst, t ∈ C.map Prod.fst := by
    intro t ht
    have h1 : t ∈ B.map Prod.fst := b'.mem_iff.2 (List.mem_append.2 (Or.inr ht))
    rcases List.mem_append.1 (b.mem_iff.1 h1) with h | h
    · exact h
    · exact absurd ⟨t, by rw [he]; exact h, by rw [hf]; exact ht⟩ hno
  have := List.Nodup.length_le_of_subset nX' (fun t ht => sub t ht)
  simp only [List.length_map] at this
  omega

theorem Fires.length {r : Rule} (hr : r.lhs.length = r.rhs.length) {A B : Tokens} {e : Event} (h : Fires r A B e) :
    B.length = A.length := by
  obtain ⟨C, X, Y, m, pA, pB, _, _, hX, hY, _⟩ := h
  have a := pA.length_eq
  have b := pB.length_eq
  have x := congrArg List.length hX
  have y := congrArg List.length hY
  simp only [List.length_append, List.length_map] at a b x y
  omega

/-- The events of a history on at most five edges form a chain: each one feeds the next. -/
inductive Chain : List Event → Prop
  | nil : Chain []
  | one (e : Event) : Chain [e]
  | cons {e f : Event} {es : List Event} : Feeds e f → Chain (f :: es) → Chain (e :: f :: es)

theorem chain_below_six {r : Rule} (hL : r.lhs.length = 3) (hR : r.rhs.length = 3) {A D : Tokens} {es : List Event}
    (h : History r A es D) (hA : (A.map Prod.fst).Nodup) (h5 : A.length ≤ 5) : Chain es := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 ih =>
    have hB := h1.nodup hA
    have lB := h1.length (hL.trans hR.symm)
    have ih := ih hB (by omega)
    cases h2 with
    | nil => exact .one _
    | cons h3 _ => exact .cons (below_six hL hA h5 h1 h3) ih

/-- Number of edges that are not loops. -/
def cross (G : Graph) : Nat := (G.filter fun e => !decide (e.1 = e.2)).length

theorem cross_perm {G H : Graph} (h : G.Perm H) : cross G = cross H := (h.filter _).length_eq
theorem cross_append (G H : Graph) : cross (G ++ H) = cross G + cross H := by simp [cross, List.filter_append]

theorem cross_ren {f : Nat → Nat} : ∀ {G : Graph}, InjOn f (V G) → cross (G.map (ren f)) = cross G
  | [], _ => rfl
  | e :: G, h => by
    have ih := cross_ren (f := f) (G := G) (fun x y hx hy => h x y (V_cons.2 (Or.inr hx)) (V_cons.2 (Or.inr hy)))
    have he : (f e.1 = f e.2) ↔ e.1 = e.2 :=
      ⟨fun hh => h _ _ (V_cons.2 (Or.inl (Or.inl rfl))) (V_cons.2 (Or.inl (Or.inr rfl))) hh, fun hh => by rw [hh]⟩
    simp only [cross, List.map_cons, List.filter_cons, ren] at ih ⊢
    by_cases h' : e.1 = e.2
    · simp [h', ih]
    · have : ¬ f e.1 = f e.2 := fun hh => h' (he.1 hh)
      simp [h', this, ih]

theorem cross_iso {G H : Graph} : Iso G H → cross G = cross H := by
  rintro ⟨f, hf, hp⟩; rw [← cross_ren hf]; exact cross_perm hp

theorem cross_step {r : Rule} {S T : Graph} (h : Step r S T) : cross S + cross r.rhs = cross T + cross r.lhs := by
  obtain ⟨C, m, h⟩ := h
  rw [cross_perm h.src, cross_perm h.tgt, cross_append, cross_append,
    cross_ren (fun x y hx hy => h.inj x y (Or.inl hx) (Or.inl hy)), cross_ren (fun x y hx hy => h.inj x y (Or.inr hx) (Or.inr hy))]
  omega

theorem History.cross {r : Rule} {A D : Tokens} {es : List Event} (h : History r A es D) :
    August.cross (A.map Prod.snd) + es.length * August.cross r.rhs = August.cross (D.map Prod.snd) + es.length * August.cross r.lhs := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    have := cross_step h.step
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- **Start and end fix the number of events**, for each of the three rules. -/
theorem same_number {r : Rule} (hr : r = R53 ∨ r = R77 ∨ r = R124) {A D D' : Tokens} {es es' : List Event}
    (h : History r A es D) (h' : History r A es' D') (hD : Iso (D.map Prod.snd) (D'.map Prod.snd)) : es.length = es'.length := by
  have a := h.cross
  have b := h'.cross
  have c := cross_iso hD
  rcases hr with rfl | rfl | rfl
  · have x : August.cross R53.lhs = 2 := by decide
    have y : August.cross R53.rhs = 0 := by decide
    rw [x, y] at a b; omega
  · have x : August.cross R77.lhs = 1 := by decide
    have y : August.cross R77.rhs = 3 := by decide
    rw [x, y] at a b; omega
  · have x : August.cross R124.lhs = 3 := by decide
    have y : August.cross R124.rhs = 1 := by decide
    rw [x, y] at a b; omega

/-! ### without the bound on the vertices -/

/-- Some target on three vertices has two different predecessors. -/
def ThreeVertices (r : Rule) : Prop := ∃ S₁ S₂ T : Graph, (∀ x, V T x → x < 3) ∧ Step r S₁ T ∧ Step r S₂ T ∧ ¬ Iso S₁ S₂

theorem step_of {r : Rule} (h2 : TwoVar r) {S T : Graph} (C : Graph) (m : Nat → Nat) (hm : m 0 ≠ m 1)
    (hS : S.Perm (C ++ r.lhs.map (ren m))) (hT : T.Perm (C ++ r.rhs.map (ren m))) : Step r S T := by
  refine ⟨C, m, ?_, fun x hx => absurd ((h2.1 x).2 ((h2.2 x).1 hx.1)) hx.2, hS, hT⟩
  intro x y hx hy h
  have h1 := (var_iff h2 x).1 hx
  have h3 := (var_iff h2 y).1 hy
  have : (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by omega
  rcases this with ⟨rfl | rfl, rfl | rfl⟩
  · rfl
  · exact absurd h hm
  · exact absurd h.symm hm
  · rfl

/-- **A third vertex is enough to break uniqueness for each of the three rules.**  For the first rule this is the example
    on the page: the target `2[00] + 2[11] + [22]` has the predecessors `2[00] + [11] + [12] + [21]` and
    `[00] + [01] + [10] + [11] + [22]`. -/
theorem three_vertices : ThreeVertices R53 ∧ ThreeVertices R77 ∧ ThreeVertices R124 := by
  have low : ∀ {G : Graph}, G.all (fun e => decide (e.1 < 3) && decide (e.2 < 3)) = true → ∀ x, V G x → x < 3 := by
    rintro G h x ⟨e, he, hx⟩
    have := List.all_eq_true.1 h e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rcases hx with rfl | rfl
    · exact this.1
    · exact this.2
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨[(0,0),(0,0),(1,1),(1,2),(2,1)], [(0,0),(0,1),(1,0),(1,1),(2,2)], [(0,0),(0,0),(1,1),(1,1),(2,2)], low (by decide),
      step_of two53 [(0,0),(0,0)] (fun x => x + 1) (by decide) (by decide) (by decide),
      step_of two53 [(1,1),(2,2)] id (by decide) (by decide) (by decide), by decide⟩
  · exact ⟨[(0,0),(2,0),(2,2),(0,1),(0,1),(1,0)], [(0,0),(0,1),(1,1),(0,2),(2,0),(2,0)], [(0,1),(0,1),(1,0),(2,0),(2,0),(0,2)],
      low (by decide), step_of two77 [(0,1),(0,1),(1,0)] (fun x => 2 - 2 * x) (by decide) (by decide) (by decide),
      step_of two77 [(0,2),(2,0),(2,0)] id (by decide) (by decide) (by decide), by decide⟩
  · exact ⟨[(0,0),(0,1),(1,2),(1,2),(2,1)], [(0,1),(0,1),(1,0),(1,2),(2,2)], [(0,0),(0,1),(1,1),(1,2),(2,2)], low (by decide),
      step_of two124 [(0,0),(0,1)] (fun x => x + 1) (by decide) (by decide) (by decide),
      step_of two124 [(1,2),(2,2)] id (by decide) (by decide) (by decide), by decide⟩

/-- **A rule that keeps its vertices and changes something has a target with two predecessor classes.**
    (General theorem of `Sched/Cancel.lean`; here for rules of which both sides have the same variables.) -/
theorem global_failure {r : Rule} (same : ∀ x, V r.lhs x ↔ V r.rhs x) (change : ¬ r.rhs.Perm r.lhs) :
    ¬ ∀ G G' H H', Step r G H → Step r G' H' → Iso H H' → Iso G G' := by
  intro h
  obtain ⟨N, hN, hold⟩ := onlyAdds_of_injective h
  cases N with
  | nil => rw [List.append_nil] at hN; exact change hN
  | cons e N =>
    have he : V (e :: N) e.1 := ⟨e, List.mem_cons_self, Or.inl rfl⟩
    exact hold e.1 he ((same e.1).2 ((V_perm hN).2 (V_append.2 (Or.inr he))))

end August
end Sched
