/-
  DiscreteJacobian/Crossover/Clock.lean

  The map `phi` that one sink restart followed by one aeon induces on the
  parameters (k, j, l) of a fat path (justified by `FatPath.lean`), and its
  cycles, the doubling clocks:

      (k, k, E - 2k) → (k, 2k, E - 3k) → ... → (k, k 2^m, 0) → back,

  which exist exactly when E = k (2^m + 1), that is, when E is even or
  divisible by a Fermat number 2^(2^r) + 1.
-/
import DiscreteJacobian.Crossover.FatPath

namespace DiscreteJacobian.Crossover

abbrev Triple := Nat × Nat × Nat

/-- One restart and one aeon on the parameters of a fat path; `none` means frozen. -/
def phi (x : Triple) : Option Triple :=
  if x.2.1 ≤ x.2.2 then some (x.1, 2 * x.2.1, x.2.2 - x.2.1)
  else if x.1 + x.2.2 ≤ x.2.1 then some (x.1 + 2 * x.2.2, x.1, x.2.1 - x.1 - x.2.2)
  else none

/-- `n` restarts and aeons. -/
def iter : Nat → Triple → Option Triple
  | 0, x => some x
  | n + 1, x => (phi x).bind (iter n)

/-- A fat path that comes back to itself after at least one big bang. -/
def Periodic (x : Triple) : Prop := ∃ n, 1 ≤ n ∧ iter n x = some x

theorem phi_cases {k j l : Nat} {y : Triple} (h : phi (k, j, l) = some y) :
    (j ≤ l ∧ y = (k, 2 * j, l - j)) ∨ (l < j ∧ k + l ≤ j ∧ y = (k + 2 * l, k, j - k - l)) := by
  unfold phi at h
  by_cases h1 : j ≤ l
  · left
    simp [h1] at h
    exact ⟨h1, h.symm⟩
  · right
    by_cases h2 : k + l ≤ j
    · simp [h1, h2] at h
      exact ⟨by omega, h2, h.symm⟩
    · simp [h1, h2] at h

theorem iter_add (m n : Nat) (x : Triple) : iter (m + n) x = (iter m x).bind (iter n) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    rw [e]
    simp only [iter]
    cases phi x with
    | none => rfl
    | some y => simp [ih]

theorem iter_one (x : Triple) : iter 1 x = phi x := by
  simp only [iter]
  cases phi x <;> rfl

/-- The first parameter never decreases. -/
theorem phi_fst_le {x y : Triple} (h : phi x = some y) : x.1 ≤ y.1 := by
  obtain ⟨k, j, l⟩ := x
  rcases phi_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

theorem iter_fst_le {n : Nat} {x y : Triple} (h : iter n x = some y) : x.1 ≤ y.1 := by
  induction n generalizing x with
  | zero => simp [iter] at h; subst h; exact Nat.le_refl _
  | succ n ih =>
    simp only [iter] at h
    cases hp : phi x with
    | none => simp [hp] at h
    | some z =>
      simp [hp] at h
      exact Nat.le_trans (phi_fst_le hp) (ih h)

/-- The state `i` of the clock `(k, m)`. -/
def clockState (k m i : Nat) : Triple := (k, k * 2 ^ i, k * 2 ^ m - k * 2 ^ i)

theorem two_pow_succ' (i : Nat) : 2 ^ (i + 1) = 2 * 2 ^ i := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-- Doubling step of a clock. -/
theorem clock_step {k m i : Nat} (hi : i < m) :
    phi (clockState k m i) = some (clockState k m (i + 1)) := by
  have hpow : 2 ^ (i + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hi
  have hmul : k * 2 ^ (i + 1) ≤ k * 2 ^ m := Nat.mul_le_mul_left k hpow
  have e : k * 2 ^ (i + 1) = 2 * (k * 2 ^ i) := by
    rw [two_pow_succ', ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
  have hle : k * 2 ^ i ≤ k * 2 ^ m - k * 2 ^ i := by omega
  unfold phi clockState
  simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
  omega

/-- Reset step of a clock. -/
theorem clock_reset {k m : Nat} (hk : 1 ≤ k) :
    phi (clockState k m m) = some (clockState k m 0) := by
  have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
  have hkm : k ≤ k * 2 ^ m := Nat.le_mul_of_pos_right k hpos
  unfold phi clockState
  simp only [Nat.pow_zero, Nat.mul_one]
  generalize k * 2 ^ m = X at *
  have h1 : ¬ (X ≤ X - X) := by omega
  have h2 : k + (X - X) ≤ X := by omega
  simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
  exact ⟨by omega, trivial, by omega⟩

theorem clock_iter {k m : Nat} : ∀ (d i : Nat), i + d ≤ m →
    iter d (clockState k m i) = some (clockState k m (i + d)) := by
  intro d
  induction d with
  | zero => intro i _; rfl
  | succ d ih =>
    intro i hi
    simp only [iter]
    rw [clock_step (by omega)]
    simp only [Option.bind_some]
    rw [ih (i + 1) (by omega)]
    have e : i + 1 + d = i + (d + 1) := by omega
    rw [e]

/-- A doubling clock is periodic: `m + 1` big bangs bring it back. -/
theorem clock_periodic {k m i : Nat} (hk : 1 ≤ k) (hi : i ≤ m) : Periodic (clockState k m i) := by
  refine ⟨(m - i) + (1 + i), by omega, ?_⟩
  rw [iter_add, clock_iter (m - i) i (by omega)]
  simp only [Option.bind_some]
  rw [iter_add, iter_one]
  have e : i + (m - i) = m := by omega
  rw [e, clock_reset hk]
  simp only [Option.bind_some]
  rw [clock_iter i 0 (by omega)]
  simp

/-! ### Every cycle of `phi` is a doubling clock -/

theorem iter_mul_period {n : Nat} {x : Triple} (h : iter n x = some x) :
    ∀ t : Nat, iter (n * t) x = some x := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : n * (t + 1) = n * t + n := by rw [Nat.mul_succ]
    rw [e, iter_add, ih]
    simpa using h

/-- On a cycle every iterate is defined and comes back to the starting point. -/
theorem iter_defined {n : Nat} {x : Triple} (h : iter n x = some x) (hn : 1 ≤ n) (r : Nat) :
    ∃ y, iter r x = some y ∧ ∃ d, iter d y = some x := by
  have hle : r ≤ n * r := Nat.le_mul_of_pos_left r hn
  have h1 := iter_mul_period h r
  have e : n * r = r + (n * r - r) := by omega
  rw [e, iter_add] at h1
  cases hy : iter r x with
  | none => rw [hy] at h1; simp at h1
  | some y =>
    rw [hy] at h1
    exact ⟨y, rfl, n * r - r, by simpa using h1⟩

/-- The states of the cycle through `x`. -/
def OnCycle (x y : Triple) : Prop := ∃ r, iter r x = some y

theorem onCycle_fst {n : Nat} {x y : Triple} (h : iter n x = some x) (hn : 1 ≤ n)
    (hy : OnCycle x y) : y.1 = x.1 := by
  obtain ⟨r, hr⟩ := hy
  obtain ⟨y', hy', d, hd⟩ := iter_defined h hn r
  rw [hr] at hy'
  have e : y = y' := Option.some.inj hy'
  subst e
  have h1 := iter_fst_le hr
  have h2 := iter_fst_le hd
  omega

theorem onCycle_next {n : Nat} {x y : Triple} (h : iter n x = some x) (hn : 1 ≤ n)
    (hy : OnCycle x y) : ∃ y', phi y = some y' ∧ OnCycle x y' := by
  obtain ⟨r, hr⟩ := hy
  obtain ⟨y', hy', _⟩ := iter_defined h hn (r + 1)
  have h1 : iter (r + 1) x = phi y := by
    rw [iter_add, hr]
    simp [iter_one]
  rw [h1] at hy'
  exact ⟨y', hy', r + 1, by rw [h1]; exact hy'⟩

theorem onCycle_back {n : Nat} {x y : Triple} (h : iter n x = some x) (hn : 1 ≤ n)
    (hy : OnCycle x y) : ∃ d, iter d y = some x := by
  obtain ⟨r, hr⟩ := hy
  obtain ⟨y', hy', d, hd⟩ := iter_defined h hn r
  rw [hr] at hy'
  have e : y = y' := Option.some.inj hy'
  subst e
  exact ⟨d, hd⟩

/-- A state of the form `(k, k 2^i, S - k 2^i)`. -/
def Lvl (k S : Nat) (y : Triple) : Prop := ∃ i, y = (k, k * 2 ^ i, S - k * 2 ^ i) ∧ k * 2 ^ i ≤ S

theorem lvl_step {k S : Nat} {y y' : Triple} (hl : Lvl k S y) (hp : phi y = some y')
    (hfst : y'.1 = k) : Lvl k S y' := by
  obtain ⟨i, rfl, hle⟩ := hl
  have e : k * 2 ^ (i + 1) = 2 * (k * 2 ^ i) := by
    rw [two_pow_succ', ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
  rcases phi_cases hp with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
  · refine ⟨i + 1, ?_, ?_⟩
    · rw [e]
      generalize k * 2 ^ i = X at *
      simp only [Prod.mk.injEq, true_and]
      omega
    · rw [e]; omega
  · refine ⟨0, ?_, ?_⟩
    · simp only [Nat.pow_zero, Nat.mul_one]
      generalize k * 2 ^ i = X at *
      simp only at hfst
      simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, by omega⟩
    · simp only [Nat.pow_zero, Nat.mul_one]
      generalize k * 2 ^ i = X at *
      simp only at hfst
      omega

theorem lvl_iter {n : Nat} {x : Triple} (h : iter n x = some x) (hn : 1 ≤ n) {S : Nat} :
    ∀ (d : Nat) (y : Triple), Lvl x.1 S y → OnCycle x y →
      ∀ z, iter d y = some z → Lvl x.1 S z := by
  intro d
  induction d with
  | zero =>
    intro y hl _ z hz
    simp [iter] at hz
    subst hz
    exact hl
  | succ d ih =>
    intro y hl hy z hz
    obtain ⟨y', hy', hc'⟩ := onCycle_next h hn hy
    simp only [iter, hy', Option.bind_some] at hz
    exact ih y' (lvl_step hl hy' (onCycle_fst h hn hc')) hc' z hz

/-- If every step of the cycle doubled the second bundle, it would never come back. -/
theorem all_double {n : Nat} {x : Triple} (h : iter n x = some x) (hn : 1 ≤ n)
    (hall : ∀ y, OnCycle x y → y.2.1 ≤ y.2.2) :
    ∀ d, ∃ z, iter d x = some z ∧ z.2.1 = x.2.1 * 2 ^ d := by
  intro d
  induction d with
  | zero => exact ⟨x, rfl, by simp⟩
  | succ d ih =>
    obtain ⟨z, hz, hzj⟩ := ih
    have hc : OnCycle x z := ⟨d, hz⟩
    obtain ⟨z', hz', _⟩ := onCycle_next h hn hc
    have hA := hall z hc
    obtain ⟨zk, zj, zl⟩ := z
    rcases phi_cases hz' with ⟨_, rfl⟩ | ⟨h1, _, _⟩
    · refine ⟨(zk, 2 * zj, zl - zj), ?_, ?_⟩
      · rw [iter_add, hz]
        simp only [Option.bind_some, iter_one]
        exact hz'
      · simp only at hzj ⊢
        rw [hzj, two_pow_succ']
        exact Nat.mul_left_comm 2 x.2.1 (2 ^ d)
    · simp only at hA
      omega

/-- Every periodic fat path is a state of a doubling clock. -/
theorem periodic_clock {k j l : Nat} (hk : 1 ≤ k) (hj : 1 ≤ j) (h : Periodic (k, j, l)) :
    ∃ m i, i ≤ m ∧ (k, j, l) = clockState k m i := by
  obtain ⟨n, hn, hper⟩ := h
  -- some step of the cycle is not a doubling step
  have hex : ∃ y, OnCycle (k, j, l) y ∧ ¬ y.2.1 ≤ y.2.2 := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ y, OnCycle (k, j, l) y → y.2.1 ≤ y.2.2 := by
      intro y hy
      apply Classical.byContradiction
      intro hc
      exact hno ⟨y, hy, hc⟩
    obtain ⟨z, hz, hzj⟩ := all_double hper hn hall n
    rw [hper] at hz
    have e : z = (k, j, l) := (Option.some.inj hz).symm
    subst e
    simp only at hzj
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    have h3 : j * 2 ≤ j * 2 ^ n := Nat.mul_le_mul_left j h2
    omega
  obtain ⟨z0, hz0, hnot⟩ := hex
  obtain ⟨z1, hz1, hc1⟩ := onCycle_next hper hn hz0
  have hf0 := onCycle_fst hper hn hz0
  have hf1 := onCycle_fst hper hn hc1
  obtain ⟨k0, j0, l0⟩ := z0
  simp only at hf0 hnot
  subst hf0
  rcases phi_cases hz1 with ⟨h1, _⟩ | ⟨h1, h2, rfl⟩
  · omega
  · simp only at hf1
    have hl0 : l0 = 0 := by omega
    subst hl0
    -- z1 = (k, k, j0 - k) is the state 0 of the clock with S = j0
    have hlvl1 : Lvl k0 j0 (k0 + 2 * 0, k0, j0 - k0 - 0) := by
      refine ⟨0, ?_, ?_⟩
      · simp
      · simp only [Nat.pow_zero, Nat.mul_one]; omega
    -- from z1 the cycle reaches x, and from x it reaches z0
    obtain ⟨d1, hd1⟩ := onCycle_back hper hn hc1
    obtain ⟨r0, hr0⟩ := hz0
    have hx : Lvl k0 j0 (k0, j, l) := lvl_iter hper hn d1 _ hlvl1 hc1 _ hd1
    have hd2 : iter (d1 + r0) (k0 + 2 * 0, k0, j0 - k0 - 0) = some (k0, j0, 0) := by
      rw [iter_add, hd1]
      simpa using hr0
    have hz : Lvl k0 j0 (k0, j0, 0) := lvl_iter hper hn (d1 + r0) _ hlvl1 hc1 _ hd2
    obtain ⟨i, hxi, hile⟩ := hx
    obtain ⟨m, hzm, _⟩ := hz
    have ej : j0 = k0 * 2 ^ m := (Prod.mk.inj (Prod.mk.inj hzm).2).1
    have exj : j = k0 * 2 ^ i := (Prod.mk.inj (Prod.mk.inj hxi).2).1
    have exl : l = j0 - k0 * 2 ^ i := (Prod.mk.inj (Prod.mk.inj hxi).2).2
    refine ⟨m, i, ?_, ?_⟩
    · have h4 : k0 * 2 ^ i ≤ k0 * 2 ^ m := by omega
      have h3 : 2 ^ i ≤ 2 ^ m := Nat.le_of_mul_le_mul_left h4 (by omega)
      exact (Nat.pow_le_pow_iff_right (by omega)).mp h3
    · unfold clockState
      rw [exj, exl, ej]

/-- The periodic fat paths are exactly the states of the doubling clocks. -/
theorem periodic_iff {k j l : Nat} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    Periodic (k, j, l) ↔ ∃ m i, i ≤ m ∧ (k, j, l) = clockState k m i := by
  constructor
  · exact periodic_clock hk hj
  · rintro ⟨m, i, hi, hx⟩
    rw [hx]
    exact clock_periodic hk hi

/-! ### For which numbers of edges a clock exists -/

/-- A doubling clock with `E` edges exists exactly when `E = k (2^m + 1)`. -/
theorem clock_exists_iff (E : Nat) :
    (∃ k j l, 1 ≤ k ∧ 1 ≤ j ∧ k + j + l = E ∧ Periodic (k, j, l)) ↔
      ∃ k m, 1 ≤ k ∧ E = k * (2 ^ m + 1) := by
  constructor
  · rintro ⟨k, j, l, hk, hj, hE, hper⟩
    obtain ⟨m, i, hi, hx⟩ := periodic_clock hk hj hper
    refine ⟨k, m, hk, ?_⟩
    unfold clockState at hx
    have ej : j = k * 2 ^ i := (Prod.mk.inj (Prod.mk.inj hx).2).1
    have el : l = k * 2 ^ m - k * 2 ^ i := (Prod.mk.inj (Prod.mk.inj hx).2).2
    have hle : k * 2 ^ i ≤ k * 2 ^ m :=
      Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · rintro ⟨k, m, hk, hE⟩
    have hle : k * 2 ^ 0 ≤ k * 2 ^ m :=
      Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega) (Nat.zero_le m))
    refine ⟨k, k * 2 ^ 0, k * 2 ^ m - k * 2 ^ 0, hk, ?_, ?_, ?_⟩
    · simp only [Nat.pow_zero, Nat.mul_one]; exact hk
    · rw [hE, Nat.mul_add, Nat.mul_one]
      simp only [Nat.pow_zero, Nat.mul_one] at hle ⊢
      omega
    · exact clock_periodic hk (Nat.zero_le m)

/-- `x + 1` divides `x^q + 1` for odd `q`. -/
theorem add_one_dvd_pow_odd (x : Nat) (hx : 1 ≤ x) (t : Nat) : (x + 1) ∣ x ^ (2 * t + 1) + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e1 : x ^ (2 * (t + 1) + 1) = x * x * x ^ (2 * t + 1) := by
      have e : 2 * (t + 1) + 1 = 2 + (2 * t + 1) := by omega
      rw [e, Nat.pow_add, Nat.pow_two]
    have hxx : 1 ≤ x * x := Nat.mul_pos hx hx
    have e2 : (x * x - 1) + (x ^ (2 * (t + 1) + 1) + 1) = x * x * (x ^ (2 * t + 1) + 1) := by
      rw [e1, Nat.mul_add, Nat.mul_one]
      omega
    have d1 : (x + 1) ∣ x * x * (x ^ (2 * t + 1) + 1) := Nat.dvd_trans ih (Nat.dvd_mul_left _ _)
    have d2 : (x + 1) ∣ (x * x - 1) := by
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      refine ⟨y, ?_⟩
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    rw [← e2] at d1
    exact (Nat.dvd_add_right d2).mp d1

/-- Every positive number is a power of two times an odd number. -/
theorem exists_pow_two_mul_odd (m : Nat) (hm : 1 ≤ m) : ∃ r t, m = 2 ^ r * (2 * t + 1) := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m / 2, by simp only [Nat.pow_zero, Nat.one_mul]; omega⟩
    · obtain ⟨r, t, hrt⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨r + 1, t, ?_⟩
      rw [two_pow_succ', Nat.mul_assoc, ← hrt]
      omega

/-- `E = k (2^m + 1)` for some `k ≥ 1` exactly when `E` is even or divisible by a
    Fermat number `2^(2^r) + 1`. -/
theorem clock_fermat (E : Nat) (hE : 1 ≤ E) :
    (∃ k m, 1 ≤ k ∧ E = k * (2 ^ m + 1)) ↔ (2 ∣ E ∨ ∃ r, (2 ^ 2 ^ r + 1) ∣ E) := by
  constructor
  · rintro ⟨k, m, _, rfl⟩
    by_cases hm : m = 0
    · left
      subst hm
      exact ⟨k, by simp only [Nat.pow_zero]; omega⟩
    · right
      obtain ⟨r, t, hrt⟩ := exists_pow_two_mul_odd m (by omega)
      refine ⟨r, ?_⟩
      have hd : (2 ^ 2 ^ r + 1) ∣ 2 ^ m + 1 := by
        rw [hrt, Nat.pow_mul]
        exact add_one_dvd_pow_odd _ (Nat.two_pow_pos _) t
      exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _)
  · rintro (⟨c, hc⟩ | ⟨r, c, hc⟩)
    · exact ⟨c, 0, by omega, by simp only [Nat.pow_zero]; omega⟩
    · have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; simp at hc; omega
        · exact h
      exact ⟨c, 2 ^ r, hc1, by rw [hc, Nat.mul_comm]⟩

/-- THE CLOCK THEOREM. A doubling clock with `E ≥ 1` edges exists exactly when `E` is
    even or divisible by a Fermat number. -/
theorem clock_exists_iff_fermat (E : Nat) (hE : 1 ≤ E) :
    (∃ k j l, 1 ≤ k ∧ 1 ≤ j ∧ k + j + l = E ∧ Periodic (k, j, l)) ↔
      (2 ∣ E ∨ ∃ r, (2 ^ 2 ^ r + 1) ∣ E) :=
  (clock_exists_iff E).trans (clock_fermat E hE)

/-! ### `phi` is what a restart and an aeon do to a fat path -/

/-- One sink restart and one aeon applied to the fat path `(k, j, l)` on `a, b, c`,
    whatever the order of the splices: if `phi (k, j, l) = some (k', j', l')` the aeon
    ends in the fat path `(k', j', l')` on `a, b, c` or on `b, c, a`; if `phi` is `none`
    it ends in a frozen state. -/
theorem fat_phi {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k j l : Nat}
    (hk : 1 ≤ k) (hj : 1 ≤ j) {t : State}
    (h : AeonEnds (restartSink (fat a b c k j l)) t) :
    match phi (k, j, l) with
    | some (k', j', l') => MultisetEq t (fat a b c k' j' l') ∨ MultisetEq t (fat b c a k' j' l')
    | none => FrozenSink t := by
  rw [restartSink_fat hab hac hbc hj] at h
  unfold phi
  by_cases h1 : j ≤ l
  · simp only [h1, ↓reduceIte]
    exact Or.inl (fat_aeon_double hab hac hbc hk h1 h)
  · by_cases h2 : k + l ≤ j
    · simp only [h1, h2, ↓reduceIte]
      exact Or.inr (fat_aeon_reset hab hac hbc hk (by omega) h2 h)
    · simp only [h1, h2, ↓reduceIte]
      exact (fat_aeon_frozen hab hac hbc hk (by omega) (by omega) h).2

end DiscreteJacobian.Crossover
