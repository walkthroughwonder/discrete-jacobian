/-
  DiscreteJacobian/Crossover/FatPath.lean

  The fat-path lemma. A fat path (k, j, l) on distinct vertices a, b, c is
  k edges a → b, j edges b → c and l loops on b. It has no match. After the
  sink restart its aeon has ONE ending, whatever the order of the splices:

      j ≤ l              the fat path (k, 2j, l - j) on a, b, c
      l < j, k + l ≤ j   the fat path (k + 2l, k, j - k - l) on b, c, a
      l < j, j < k + l   a triangle of three bundles with no loop, frozen

  Everything is on labelled states: no isomorphism reduction is used.
-/
import DiscreteJacobian.Crossover.Match

namespace DiscreteJacobian.Crossover

open DiscreteJacobian

/-- Count of an edge in a two-element list. -/
theorem count_two (e e1 e2 : Edge) :
    [e1, e2].count e = (if e1 = e then 1 else 0) + (if e2 = e then 1 else 0) := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  omega

/-- A state made only of the five kinds of edge that occur in the aeon of a fat path,
    with their numbers: `a → b`, `c → a`, `b → c`, loops on `c`, loops on `b`. -/
def FatShape (a b c nab nca nbc lc lb : Nat) (s : State) : Prop :=
  (∀ e ∈ s, e = (a, b) ∨ e = (c, a) ∨ e = (b, c) ∨ e = (c, c) ∨ e = (b, b)) ∧
  s.count (a, b) = nab ∧ s.count (c, a) = nca ∧ s.count (b, c) = nbc ∧
  s.count (c, c) = lc ∧ s.count (b, b) = lb

/-- The only two kinds of match in such a state, and what each does. -/
theorem fatShape_step {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {nab nca nbc lc lb : Nat} {s t : State}
    (hs : FatShape a b c nab nca nbc lc lb s) (h : ConcreteStep splice s t) :
    (1 ≤ lc ∧ 1 ≤ nab ∧ FatShape a b c (nab - 1) (nca + 1) (nbc + 1) (lc - 1) lb t) ∨
    (1 ≤ lb ∧ 1 ≤ nca ∧ FatShape a b c (nab + 1) (nca - 1) (nbc + 1) lc (lb - 1) t) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hyzm, hmem, hcount⟩ := concreteStep_event h
  obtain ⟨hall, c1, c2, c3, c4, c5⟩ := hs
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hcb : c ≠ b := Ne.symm hbc
  have k1 := hcount (a, b)
  have k2 := hcount (c, a)
  have k3 := hcount (b, c)
  have k4 := hcount (c, c)
  have k5 := hcount (b, b)
  rw [count_two, count_two] at k1 k2 k3 k4 k5
  rcases hall _ hx with hx' | hx' | hx' | hx' | hx'
  · have h1 := (Prod.mk.inj hx').1; have h2 := (Prod.mk.inj hx').2; omega
  · have h1 := (Prod.mk.inj hx').1; have h2 := (Prod.mk.inj hx').2; omega
  · have h1 := (Prod.mk.inj hx').1; have h2 := (Prod.mk.inj hx').2; omega
  · -- the loop is on c, so the edge is a → b
    have hxc : x = c := (Prod.mk.inj hx').1
    subst hxc
    rcases hall _ hyzm with hy | hy | hy | hy | hy
    · have hya : y = a := (Prod.mk.inj hy).1
      have hzb : z = b := (Prod.mk.inj hy).2
      subst hya; subst hzb
      left
      simp [hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at k1 k2 k3 k4 k5
      refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
      intro e he
      rcases hmem e he with h1 | h1 | h1
      · exact hall e h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · have h1 := (Prod.mk.inj hy).1; omega
    · have h1 := (Prod.mk.inj hy).2; omega
    · have h1 := (Prod.mk.inj hy).1; have h2 := (Prod.mk.inj hy).2; omega
    · have h1 := (Prod.mk.inj hy).1; have h2 := (Prod.mk.inj hy).2; omega
  · -- the loop is on b, so the edge is c → a
    have hxb : x = b := (Prod.mk.inj hx').1
    subst hxb
    rcases hall _ hyzm with hy | hy | hy | hy | hy
    · have h1 := (Prod.mk.inj hy).2; omega
    · have hyc : y = c := (Prod.mk.inj hy).1
      have hza : z = a := (Prod.mk.inj hy).2
      subst hyc; subst hza
      right
      simp [hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at k1 k2 k3 k4 k5
      refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
      intro e he
      rcases hmem e he with h1 | h1 | h1
      · exact hall e h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inl h1
    · have h1 := (Prod.mk.inj hy).1; omega
    · have h1 := (Prod.mk.inj hy).1; have h2 := (Prod.mk.inj hy).2; omega
    · have h1 := (Prod.mk.inj hy).1; have h2 := (Prod.mk.inj hy).2; omega

theorem FatShape.cast {a b c n1 n2 n3 n4 n5 m1 m2 m3 m4 m5 : Nat} {s : State}
    (h : FatShape a b c n1 n2 n3 n4 n5 s) (e1 : n1 = m1) (e2 : n2 = m2) (e3 : n3 = m3)
    (e4 : n4 = m4) (e5 : n5 = m5) : FatShape a b c m1 m2 m3 m4 m5 s := by
  subst e1; subst e2; subst e3; subst e4; subst e5; exact h

/-- The state after `p` splices on a loop of `c` and `q` splices on a loop of `b`,
    starting from `k` edges `a → b`, `j` loops on `c` and `l` loops on `b`. -/
def Inv (a b c k j l p q : Nat) (s : State) : Prop :=
  p ≤ j ∧ q ≤ l ∧ q ≤ p ∧ p ≤ k + q ∧
  FatShape a b c (k + q - p) (p - q) (p + q) (j - p) (l - q) s

/-- A splice moves `(p, q)` to `(p + 1, q)` or to `(p, q + 1)`: the state depends only on `(p, q)`. -/
theorem inv_step {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k j l p q : Nat}
    {s t : State} (hs : Inv a b c k j l p q s) (h : ConcreteStep splice s t) :
    Inv a b c k j l (p + 1) q t ∨ Inv a b c k j l p (q + 1) t := by
  obtain ⟨h1, h2, h3, h4, hshape⟩ := hs
  rcases fatShape_step hab hac hbc hshape h with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · left
    exact ⟨by omega, by omega, by omega, by omega,
      g3.cast (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · right
    exact ⟨by omega, by omega, by omega, by omega,
      g3.cast (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- Every state reached by splices is one of the states `(p, q)`. -/
theorem inv_splices {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k j l : Nat}
    {s t : State} (h : Splices s t) :
    ∀ {p q : Nat}, Inv a b c k j l p q s → ∃ p' q', Inv a b c k j l p' q' t := by
  induction h with
  | refl s => intro p q hs; exact ⟨p, q, hs⟩
  | step hstep _ ih =>
    intro p q hs
    rcases inv_step hab hac hbc hs hstep with h1 | h1
    · exact ih h1
    · exact ih h1

/-- A state `(p, q)` with no match left. -/
theorem inv_matchless {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k j l p q : Nat}
    {s : State} (hs : Inv a b c k j l p q s) (hm : Matchless s) :
    (j - p = 0 ∨ k + q - p = 0) ∧ (l - q = 0 ∨ p - q = 0) := by
  obtain ⟨_, _, _, _, _, c1, c2, _, c4, c5⟩ := hs
  constructor
  · by_cases hA : j - p = 0
    · exact Or.inl hA
    · by_cases hB : k + q - p = 0
      · exact Or.inr hB
      · exfalso
        have m1 : (c, c) ∈ s := List.count_pos_iff.mp (by omega)
        have m2 : (a, b) ∈ s := List.count_pos_iff.mp (by omega)
        exact hm (concreteStep_of_match (Ne.symm hac) (Ne.symm hbc) hab m1 m2)
  · by_cases hA : l - q = 0
    · exact Or.inl hA
    · by_cases hB : p - q = 0
      · exact Or.inr hB
      · exfalso
        have m1 : (b, b) ∈ s := List.count_pos_iff.mp (by omega)
        have m2 : (c, a) ∈ s := List.count_pos_iff.mp (by omega)
        exact hm (concreteStep_of_match hbc (Ne.symm hab) (Ne.symm hac) m1 m2)

/-- Exactly one pair `(p, q)` has no match left. -/
theorem inv_ending {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k j l p q : Nat}
    (hk : 1 ≤ k) {s : State} (hs : Inv a b c k j l p q s) (hm : Matchless s) :
    (j ≤ l → p = j ∧ q = j) ∧
    (l < j → k + l ≤ j → p = k + l ∧ q = l) ∧
    (l < j → j < k + l → p = j ∧ q = l) := by
  have ht := inv_matchless hab hac hbc hs hm
  obtain ⟨h1, h2, h3, h4, _⟩ := hs
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

/-- The five kinds of edge, as an explicit list. -/
def fiveList (a b c n1 n2 n3 n4 n5 : Nat) : State :=
  List.replicate n1 (a, b) ++ List.replicate n2 (c, a) ++ List.replicate n3 (b, c) ++
    List.replicate n4 (c, c) ++ List.replicate n5 (b, b)

set_option linter.unusedSimpArgs false in
/-- A state of the given shape is, as a multiset, the explicit list. -/
theorem fatShape_multisetEq {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {n1 n2 n3 n4 n5 : Nat} {s : State} (h : FatShape a b c n1 n2 n3 n4 n5 s) :
    MultisetEq s (fiveList a b c n1 n2 n3 n4 n5) := by
  obtain ⟨hall, c1, c2, c3, c4, c5⟩ := h
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hcb : c ≠ b := Ne.symm hbc
  intro e
  by_cases h1 : e = (a, b)
  · subst h1
    simp [fiveList, List.count_append, List.count_replicate, c1, hab, hac, hbc, hba, hca, hcb]
  by_cases h2 : e = (c, a)
  · subst h2
    simp [fiveList, List.count_append, List.count_replicate, c2, hab, hac, hbc, hba, hca, hcb]
  by_cases h3 : e = (b, c)
  · subst h3
    simp [fiveList, List.count_append, List.count_replicate, c3, hab, hac, hbc, hba, hca, hcb]
  by_cases h4 : e = (c, c)
  · subst h4
    simp [fiveList, List.count_append, List.count_replicate, c4, hab, hac, hbc, hba, hca, hcb]
  by_cases h5 : e = (b, b)
  · subst h5
    simp [fiveList, List.count_append, List.count_replicate, c5, hab, hac, hbc, hba, hca, hcb]
  · have hmem : e ∉ s := fun hm => by
      rcases hall e hm with h | h | h | h | h <;> contradiction
    rw [List.count_eq_zero.mpr hmem]
    simp [fiveList, List.count_append, List.count_replicate, Ne.symm h1, Ne.symm h2, Ne.symm h3,
      Ne.symm h4, Ne.symm h5]

/-- The fat path `(k, j, l)` on `a, b, c`: `k` edges `a → b`, `j` edges `b → c`, `l` loops on `b`. -/
def fat (a b c k j l : Nat) : State :=
  List.replicate k (a, b) ++ List.replicate j (b, c) ++ List.replicate l (b, b)

/-- The fat path after the sink restart: the `j` edges `b → c` have become `j` loops on `c`. -/
def fatRestarted (a b c k j l : Nat) : State :=
  List.replicate k (a, b) ++ List.replicate j (c, c) ++ List.replicate l (b, b)

/-- A fat path has no match. -/
theorem fat_matchless {a b c : Nat} (hab : a ≠ b) (hbc : b ≠ c) (k j l : Nat) :
    Matchless (fat a b c k j l) := by
  rintro ⟨t, h⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hyzm, _, _⟩ := concreteStep_event h
  simp only [fat, List.mem_append, List.mem_replicate, Prod.mk.injEq] at hx hyzm
  have h1 := hab
  have h2 := hbc
  omega

set_option linter.unusedSimpArgs false in
/-- The sink restart of a fat path turns the `j` edges `b → c` into `j` loops on `c`
    and changes nothing else. -/
theorem restartSink_fat {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k j l : Nat}
    (hj : 1 ≤ j) : restartSink (fat a b c k j l) = fatRestarted a b c k j l := by
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hcb : c ≠ b := Ne.symm hbc
  have hj0 : j ≠ 0 := by omega
  have ob : outDegNL (fat a b c k j l) b = j := by
    simp [outDegNL, fat, isLoop, List.countP_append, List.countP_replicate, hab, hbc, hba, hcb]
  have oc : outDegNL (fat a b c k j l) c = 0 := by
    simp [outDegNL, fat, isLoop, List.countP_append, List.countP_replicate, hac, hbc, hca, hcb]
  unfold restartSink
  generalize hF : (fun e : Edge =>
    if !isLoop e && outDegNL (fat a b c k j l) e.2 == 0 then (e.2, e.2) else e) = F
  have Fab : F (a, b) = (a, b) := by rw [← hF]; simp [isLoop, hab, ob, hj0]
  have Fbc : F (b, c) = (c, c) := by rw [← hF]; simp [isLoop, hbc, oc]
  have Fbb : F (b, b) = (b, b) := by rw [← hF]; simp [isLoop]
  simp [fat, fatRestarted, List.map_append, List.map_replicate, Fab, Fbc, Fbb]

set_option linter.unusedSimpArgs false in
/-- The restarted fat path is the state `(p, q) = (0, 0)`. -/
theorem inv_fatRestarted {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k j l : Nat) :
    Inv a b c k j l 0 0 (fatRestarted a b c k j l) := by
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hcb : c ≠ b := Ne.symm hbc
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [fatRestarted, List.mem_append, List.mem_replicate] at he
    rcases he with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · simp [fatRestarted, List.count_append, List.count_replicate, hab, hac, hbc, hba, hca, hcb]
  · simp [fatRestarted, List.count_append, List.count_replicate, hab, hac, hbc, hba, hca, hcb]
  · simp [fatRestarted, List.count_append, List.count_replicate, hab, hac, hbc, hba, hca, hcb]
  · simp [fatRestarted, List.count_append, List.count_replicate, hab, hac, hbc, hba, hca, hcb]
  · simp [fatRestarted, List.count_append, List.count_replicate, hab, hac, hbc, hba, hca, hcb]

/-- The ending of the aeon of a restarted fat path, as a state `(p, q)`. -/
theorem fat_aeon_inv {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k j l : Nat}
    {t : State} (h : AeonEnds (fatRestarted a b c k j l) t) :
    ∃ p q, Inv a b c k j l p q t ∧ Matchless t := by
  obtain ⟨p, q, hpq⟩ := inv_splices hab hac hbc h.1 (inv_fatRestarted hab hac hbc k j l)
  exact ⟨p, q, hpq, h.2⟩

/-- FIRST CASE, `j ≤ l`: whatever the order of the splices, the aeon ends in the fat
    path `(k, 2j, l - j)` on the same three vertices. -/
theorem fat_aeon_double {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k j l : Nat}
    (hk : 1 ≤ k) (hjl : j ≤ l) {t : State} (h : AeonEnds (fatRestarted a b c k j l) t) :
    MultisetEq t (fat a b c k (2 * j) (l - j)) := by
  obtain ⟨p, q, hinv, hm⟩ := fat_aeon_inv hab hac hbc h
  obtain ⟨hp, hq⟩ := (inv_ending hab hac hbc hk hinv hm).1 hjl
  have hshape := hinv.2.2.2.2.cast (m1 := k) (m2 := 0) (m3 := 2 * j) (m4 := 0) (m5 := l - j)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have h1 := fatShape_multisetEq hab hac hbc hshape
  have h2 : fiveList a b c k 0 (2 * j) 0 (l - j) = fat a b c k (2 * j) (l - j) := by
    simp [fiveList, fat]
  rw [h2] at h1
  exact h1

/-- SECOND CASE, `l < j` and `k + l ≤ j`: whatever the order of the splices, the aeon ends
    in the fat path `(k + 2l, k, j - k - l)` on `b, c, a`. -/
theorem fat_aeon_reset {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k j l : Nat}
    (hk : 1 ≤ k) (hlj : l < j) (hkj : k + l ≤ j) {t : State}
    (h : AeonEnds (fatRestarted a b c k j l) t) :
    MultisetEq t (fat b c a (k + 2 * l) k (j - k - l)) := by
  obtain ⟨p, q, hinv, hm⟩ := fat_aeon_inv hab hac hbc h
  obtain ⟨hp, hq⟩ := (inv_ending hab hac hbc hk hinv hm).2.1 hlj hkj
  have hshape := hinv.2.2.2.2.cast (m1 := 0) (m2 := k) (m3 := k + 2 * l) (m4 := j - k - l) (m5 := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have h1 := fatShape_multisetEq hab hac hbc hshape
  have h2 : (fiveList a b c 0 k (k + 2 * l) (j - k - l) 0).Perm (fat b c a (k + 2 * l) k (j - k - l)) := by
    simp only [fiveList, fat, List.replicate_zero, List.nil_append, List.append_nil]
    exact List.Perm.append_right _ List.perm_append_comm
  exact multisetEq_trans h1 (perm_multisetEq h2)

/-- A triangle of three non-empty bundles with no loop is frozen. -/
theorem triangle_frozen {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {n1 n2 n3 : Nat} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (h3 : 1 ≤ n3) {s : State}
    (hs : FatShape a b c n1 n2 n3 0 0 s) : FrozenSink s := by
  obtain ⟨hall, c1, c2, c3, c4, c5⟩ := hs
  have ncc : (c, c) ∉ s := List.count_eq_zero.mp c4
  have nbb : (b, b) ∉ s := List.count_eq_zero.mp c5
  have mab : (a, b) ∈ s := List.count_pos_iff.mp (by omega)
  have mca : (c, a) ∈ s := List.count_pos_iff.mp (by omega)
  have mbc : (b, c) ∈ s := List.count_pos_iff.mp (by omega)
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨x, y, z, _, _, _, hx, _, _, _⟩ := concreteStep_event h
    rcases hall _ hx with hx' | hx' | hx' | hx' | hx'
    · have e1 := (Prod.mk.inj hx').1; have e2 := (Prod.mk.inj hx').2; omega
    · have e1 := (Prod.mk.inj hx').1; have e2 := (Prod.mk.inj hx').2; omega
    · have e1 := (Prod.mk.inj hx').1; have e2 := (Prod.mk.inj hx').2; omega
    · exact ncc (hx' ▸ hx)
    · exact nbb (hx' ▸ hx)
  · have oa : outDegNL s a ≠ 0 := by
      have : 0 < outDegNL s a := List.countP_pos_iff.mpr ⟨(a, b), mab, by simp [isLoop, hab]⟩
      omega
    have ob : outDegNL s b ≠ 0 := by
      have : 0 < outDegNL s b := List.countP_pos_iff.mpr ⟨(b, c), mbc, by simp [isLoop, hbc]⟩
      omega
    have oc : outDegNL s c ≠ 0 := by
      have : 0 < outDegNL s c := List.countP_pos_iff.mpr ⟨(c, a), mca, by simp [isLoop, Ne.symm hac]⟩
      omega
    unfold restartSink
    have hid : ∀ e ∈ s, (if !isLoop e && outDegNL s e.2 == 0 then (e.2, e.2) else e) = e := by
      intro e he
      rcases hall e he with rfl | rfl | rfl | rfl | rfl
      · simp [ob]
      · simp [oa]
      · simp [oc]
      · exact absurd he ncc
      · exact absurd he nbb
    calc s.map (fun e => if !isLoop e && outDegNL s e.2 == 0 then (e.2, e.2) else e)
        = s.map id := List.map_congr_left hid
      _ = s := List.map_id s

/-- THIRD CASE, `l < j` and `j < k + l`: whatever the order of the splices, the aeon ends
    in a triangle of `k + l - j` edges `a → b`, `j + l` edges `b → c` and `j - l` edges
    `c → a` with no loop, and that state is frozen. -/
theorem fat_aeon_frozen {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k j l : Nat}
    (hk : 1 ≤ k) (hlj : l < j) (hkj : j < k + l) {t : State}
    (h : AeonEnds (fatRestarted a b c k j l) t) :
    FatShape a b c (k + l - j) (j - l) (j + l) 0 0 t ∧ FrozenSink t := by
  obtain ⟨p, q, hinv, hm⟩ := fat_aeon_inv hab hac hbc h
  obtain ⟨hp, hq⟩ := (inv_ending hab hac hbc hk hinv hm).2.2 hlj hkj
  have hshape := hinv.2.2.2.2.cast (m1 := k + l - j) (m2 := j - l) (m3 := j + l) (m4 := 0) (m5 := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨hshape, triangle_frozen hab hac hbc (by omega) (by omega) (by omega) hshape⟩

/-- Every state has an aeon ending (the splices cannot go on for ever). -/
theorem aeon_exists (s : State) : ∃ t, AeonEnds s t := by
  have key : ∀ n : Nat, ∀ s : State, loops s = n → ∃ t, AeonEnds s t := by
    intro n
    induction n with
    | zero =>
      intro s hs
      refine ⟨s, Splices.refl s, ?_⟩
      rintro ⟨t, h⟩
      have := concreteStep_loops h
      omega
    | succ n ih =>
      intro s hs
      by_cases hm : Matchless s
      · exact ⟨s, Splices.refl s, hm⟩
      · have hex : ∃ m, ConcreteStep splice s m := Classical.not_not.mp hm
        obtain ⟨m, hstep⟩ := hex
        have hl := concreteStep_loops hstep
        obtain ⟨t, ht1, ht2⟩ := ih m (by omega)
        exact ⟨t, Splices.step hstep ht1, ht2⟩
  exact key (loops s) s rfl

end DiscreteJacobian.Crossover
