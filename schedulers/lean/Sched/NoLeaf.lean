/-
  Sched/NoLeaf.lean -- a connected left-hand side without a source leaf, or without a sink leaf.

  If `R` has as many edges as `L` and differs from `L`, the rule has no reversible scheduler.  The symmetries of `L` do not matter.
-/
import Sched.Safe
import Sched.Rigid
import Sched.Entry
namespace Sched.Mirror

/-! ### directed paths that leave one vertex in two directions -/

/-- If `L` without its loops consists of directed paths that leave one place in two directions, it has no symmetry, or both paths
    have at least two edges, or both have one edge. -/
theorem vshape_cases {L : Graph} (hc : Conn L) (hV : VShape L) (hr : ¬ Rigid L) :
    ∃ x₀ y z, y ≠ z ∧ (x₀, y) ∈ nl L ∧ (x₀, z) ∈ nl L ∧ (∀ x, V (nl L) x → (∀ a, (a, x) ∉ nl L) → x = x₀) ∧
      (((∃ y', (y, y') ∈ nl L) ∧ ∃ z', (z, z') ∈ nl L) ∨ (nl L).Perm [(x₀, y), (x₀, z)]) := by
  classical
  obtain ⟨hnd, N, p, ip, he⟩ := hV
  have hG := conn_nl hc
  -- `x` is the only vertex without incoming edges
  have low : ∀ x, V (nl L) x → (∀ a, (a, x) ∉ nl L) → N < p x → ∀ u, V (nl L) u → p x ≤ p u := by
    intro x hx hno hN
    refine hG (fun u => p x ≤ p u) (fun e hee => ?_) ⟨x, hx, Nat.le_refl _⟩
    rcases he e hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · intro h; omega
      · intro h
        by_cases h3 : p x = p e.2
        · have := ip _ _ (V_nl hx) (V_nl (V_snd hee)) h3
          exact absurd hee (by rw [this] at hno; exact hno e.1)
        · omega
    · constructor <;> intro h <;> omega
  have high : ∀ x, V (nl L) x → (∀ a, (a, x) ∉ nl L) → p x < N → ∀ u, V (nl L) u → p u ≤ p x := by
    intro x hx hno hN
    refine hG (fun u => p u ≤ p x) (fun e hee => ?_) ⟨x, hx, Nat.le_refl _⟩
    rcases he e hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> intro h <;> omega
    · constructor
      · intro h; omega
      · intro h
        by_cases h3 : p x = p e.2
        · have := ip _ _ (V_nl hx) (V_nl (V_snd hee)) h3
          exact absurd hee (by rw [this] at hno; exact hno e.1)
        · omega
  have root : ∀ x x', V (nl L) x → V (nl L) x' → (∀ a, (a, x) ∉ nl L) → (∀ a, (a, x') ∉ nl L) → x = x' := by
    intro x x' hx hx' h h'
    apply ip x x' (V_nl hx) (V_nl hx')
    have l1 := low x hx h
    have l2 := low x' hx' h'
    have l3 := high x hx h
    have l4 := high x' hx' h'
    have a1 := fun hh => l1 hh x' hx'
    have a2 := fun hh => l2 hh x hx
    have a3 := fun hh => l3 hh x' hx'
    have a4 := fun hh => l4 hh x hx
    omega
  -- a symmetry that moves something exchanges two neighbours of this vertex
  have hr' : ∃ π, IsAut (nl L) π ∧ ∃ x, V (nl L) x ∧ π x ≠ x := by
    apply Classical.byContradiction
    intro hno
    exact hr fun π hπ x hx => Classical.byContradiction fun h => hno ⟨π, hπ, x, hx, h⟩
  obtain ⟨π, ⟨iπ, pπ⟩, x₁, hx₁, hne₁⟩ := hr'
  have fwd : ∀ {a b : Nat}, (a, b) ∈ nl L → (π a, π b) ∈ nl L := fun h => pπ.mem_iff.1 (List.mem_map.2 ⟨_, h, rfl⟩)
  have bwd : ∀ {c d : Nat}, (c, d) ∈ nl L → ∃ a b, (a, b) ∈ nl L ∧ π a = c ∧ π b = d := by
    intro c d h
    obtain ⟨e, h1, h2⟩ := List.mem_map.1 (pπ.mem_iff.2 h)
    exact ⟨e.1, e.2, h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have hπV : ∀ {x : Nat}, V (nl L) x → V (nl L) (π x) := by
    rintro x ⟨e, h1, h2 | h2⟩
    · rw [← h2]; exact V_fst (fwd (a := e.1) (b := e.2) h1)
    · rw [← h2]; exact V_snd (fwd (a := e.1) (b := e.2) h1)
  have hπroot : ∀ {x : Nat}, V (nl L) x → (∀ a, (a, x) ∉ nl L) → π x = x := by
    intro x hx hno
    refine root _ _ (hπV hx) hx (fun a ha => ?_) hno
    obtain ⟨a', b', h1, _, h3⟩ := bwd ha
    have := iπ _ _ (V_snd h1) hx h3
    simp only at this; subst this; exact hno a' h1
  have hex : ∃ x₀ y, p x₀ = N ∧ (x₀, y) ∈ nl L ∧ π x₀ = x₀ ∧ π y ≠ y := by
    apply Classical.byContradiction
    intro hno
    have all : ∀ n x, V (nl L) x → (p x - N) + (N - p x) = n → π x = x := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x hx hd
        by_cases hroot : ∀ a, (a, x) ∉ nl L
        · exact hπroot hx hroot
        · have : ∃ a, (a, x) ∈ nl L := Classical.byContradiction fun h => hroot fun a ha => h ⟨a, ha⟩
          obtain ⟨a, ha⟩ := this
          have h1 := he _ ha
          simp only at h1
          have h2 : π a = a := ih _ (by omega) a (V_fst ha) rfl
          have h3 := fwd ha
          rw [h2] at h3
          have h4 := he _ h3
          simp only at h4
          by_cases hN : p a = N
          · exact Classical.byContradiction fun h => hno ⟨a, x, hN, ha, h2, h⟩
          · exact ip _ _ (V_nl (V_snd h3)) (V_nl (V_snd ha)) (by omega)
    exact hne₁ (all _ x₁ hx₁ rfl)
  obtain ⟨x₀, y, hN, hy, h0, hne⟩ := hex
  have hz := fwd hy
  rw [h0] at hz
  have hno : ∀ a, (a, x₀) ∉ nl L := by
    intro a ha
    have := he _ ha
    simp only at this; omega
  refine ⟨x₀, y, π y, Ne.symm hne, hy, hz, fun x hx h => root x x₀ hx (V_fst hy) h hno, ?_⟩
  by_cases hout : ∃ y', (y, y') ∈ nl L
  · obtain ⟨y', hy'⟩ := hout
    exact Or.inl ⟨⟨y', hy'⟩, ⟨π y', fwd hy'⟩⟩
  · right
    have hout' : ¬ ∃ z', (π y, z') ∈ nl L := by
      rintro ⟨z', h⟩
      obtain ⟨a, b, h1, h2, _⟩ := bwd h
      have := iπ _ _ (V_fst h1) (V_snd hy) h2
      simp only at this; subst this; exact hout ⟨b, h1⟩
    have hy1 := he _ hy
    have hz1 := he _ hz
    simp only at hy1 hz1
    have hpne : p y ≠ p (π y) := fun h => hne (ip _ _ (V_nl (V_snd hy)) (V_nl (V_snd hz)) h).symm
    have out : ∀ {b : Nat}, (x₀, b) ∈ nl L → b = y ∨ b = π y := by
      intro b hb
      have hb1 := he _ hb
      simp only at hb1
      by_cases h : p b = p y
      · exact Or.inl (ip _ _ (V_nl (V_snd hb)) (V_nl (V_snd hy)) h)
      · exact Or.inr (ip _ _ (V_nl (V_snd hb)) (V_nl (V_snd hz)) (by omega))
    have uniq : ∀ {a b c : Nat}, (a, c) ∈ nl L → (b, c) ∈ nl L → a = b := by
      intro a b c h1 h2
      have h3 := he _ h1
      have h4 := he _ h2
      simp only at h3 h4
      exact ip _ _ (V_nl (V_fst h1)) (V_nl (V_fst h2)) (by omega)
    have hall : ∀ u, V (nl L) u → (u = x₀ ∨ u = y ∨ u = π y) := by
      refine hG (fun u => u = x₀ ∨ u = y ∨ u = π y) (fun e hee => ?_) ⟨x₀, V_fst hy, Or.inl rfl⟩
      obtain ⟨a, b⟩ := e
      simp only
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inr (out hee)
        · exact absurd ⟨b, hee⟩ hout
        · exact absurd ⟨b, hee⟩ hout'
      · rintro (rfl | rfl | rfl)
        · exact absurd hee (hno a)
        · exact Or.inl (uniq hee hy)
        · exact Or.inl (uniq hee hz)
    rw [List.perm_ext_iff_of_nodup hnd (by simp [Ne.symm hne])]
    rintro ⟨a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · intro h
      have ha : a = x₀ := by
        rcases hall a (V_fst h) with h1 | h1 | h1
        · exact h1
        · subst h1; exact absurd ⟨b, h⟩ hout
        · subst h1; exact absurd ⟨b, h⟩ hout'
      subst ha
      exact (out h).imp (fun h => ⟨rfl, h⟩) (fun h => ⟨rfl, h⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hy
      · exact hz

/-! ### two more kinds of links -/

variable {B J : Nat} {W : List Tuple}

/-- if no edge of `L` uses the frame, no vertex does -/
theorem safe_of_edges {L : Graph} (hc : Conn L) (hne : nl L ≠ []) {T : Nat} {o : Nat → Bool × Bool} {Z : GV} {m : Nat → Vx} (hZ : Pts Z)
    (hmem : ∀ e ∈ L, (m e.1, m e.2) ∈ Z ++ frame T o B J W) (h : ∀ e ∈ nl L, (m e.1, m e.2) ∉ frame T o B J W) :
    ∀ x, V L x → ∃ p, m x = ptOf p := by
  intro x hx
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨e, he, hv⟩ := conn_cover hc ⟨e₀, (mem_nl.1 he₀).1, (mem_nl.1 he₀).2⟩ x hx
  rcases List.mem_append.1 (hmem e (mem_nl.1 he).1) with h1 | h1
  · obtain ⟨p, q, h2⟩ := hZ _ h1
    rcases hv with rfl | rfl
    · exact ⟨p, congrArg Prod.fst h2⟩
    · exact ⟨q, congrArg Prod.snd h2⟩
  · exact absurd h1 (h e he)

/-- links with four edges in alternating directions, all inner vertices marked -/
def alternate (s : Nat) : Bool × Bool := (decide (s % 2 = 1), true)

theorem alternate_safe {L : Graph} (hc : Conn L) {x₀ y z : Nat} (hyz : y ≠ z) (hy : (x₀, y) ∈ nl L) (hz : (x₀, z) ∈ nl L)
    (root : ∀ x, V (nl L) x → (∀ a, (a, x) ∉ nl L) → x = x₀) (hy' : ∃ y', (y, y') ∈ nl L) (hz' : ∃ z', (z, z') ∈ nl L) :
    Safe L 4 alternate B J W := by
  intro Z m hZ im hcount
  have hmem : ∀ e ∈ L, (m e.1, m e.2) ∈ Z ++ frame 4 alternate B J W := fun e he => edge_mem hcount he
  refine safe_of_edges hc (List.ne_nil_of_mem hy) hZ hmem (fun e he hf => ?_)
  obtain ⟨he', hne⟩ := mem_nl.1 he
  have hinj : ∀ {a b : Nat}, V L a → V L b → a ≠ b → m a ≠ m b := fun ha hb h h' => h (im _ _ ha hb h')
  -- the edge starts at a vertex with an odd place
  have h1 : ∃ t j r, r % 2 = 1 ∧ r < 4 ∧ m e.1 = .lk t j r := by
    obtain ⟨t, _, j, _, s, hs, h⟩ := mem_frame.1 hf
    rcases mem_seg h with ⟨ho, h⟩ | ⟨ho, h⟩ | ⟨_, h⟩
    · simp only [alternate, decide_eq_true_eq] at ho
      exact ⟨t, j, s, ho, hs, (congrArg Prod.fst h).trans (pos_inner (by omega) hs)⟩
    · simp only [alternate, decide_eq_false_iff_not] at ho
      exact ⟨t, j, s + 1, by omega, by omega, (congrArg Prod.fst h).trans (pos_inner (s := s + 1) (by omega) (by omega))⟩
    · exact absurd ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm) (hinj (V_fst he') (V_snd he') hne)
  obtain ⟨t, j, r, hr, hr4, h1⟩ := h1
  have h2 : e.1 = x₀ := by
    refine root _ (V_fst he) (fun a ha => ?_)
    obtain ⟨ha', hne'⟩ := mem_nl.1 ha
    have h3 := hmem _ ha'
    have h4 := hinj (V_fst ha') (V_snd ha') hne'
    simp only at h3 h4
    rw [h1] at h3 h4
    rcases in_inner hZ h3 h4 with ⟨ho, _⟩ | ⟨_, ho, _⟩
    · simp only [alternate, decide_eq_false_iff_not] at ho; omega
    · simp only [alternate, decide_eq_true_eq] at ho; omega
  rw [h2] at h1
  -- both neighbours have the same place
  have h3 : ∀ {w : Nat}, (x₀, w) ∈ nl L → (∃ w', (w, w') ∈ nl L) → m w = pos 4 t j (r + 1) := by
    rintro w hw ⟨w', hw'⟩
    obtain ⟨hw1, hw2⟩ := mem_nl.1 hw
    obtain ⟨hw3, hw4⟩ := mem_nl.1 hw'
    have h4 := hmem _ hw1
    have h5 := hinj (V_snd hw1) (V_fst hw1) (Ne.symm hw2)
    have h6 := hmem _ hw3
    have h7 := hinj (V_snd hw3) (V_fst hw3) (Ne.symm hw4)
    simp only at h4 h5 h6 h7
    rw [h1] at h4 h5
    rcases out_inner hZ h4 h5 with ⟨_, h⟩ | ⟨_, _, h⟩
    · exact h
    · exfalso
      by_cases h0 : r = 1
      · subst h0
        rw [show 1 - 1 = 0 by rfl, pos_zero] at h
        rw [h] at h6
        have := out_hub hZ h6
        simp [alternate] at this
      · rw [pos_inner (by omega) (by omega)] at h
        rw [h] at h6 h7
        rcases out_inner hZ h6 h7 with ⟨ho, _⟩ | ⟨_, ho, _⟩
        · simp only [alternate, decide_eq_true_eq] at ho; omega
        · simp only [alternate, decide_eq_false_iff_not] at ho; omega
  exact hyz (im _ _ (V_snd (mem_nl.1 hy).1) (V_snd (mem_nl.1 hz).1) ((h3 hy hy').trans (h3 hz hz').symm))

/-- links with six edges; the middle has distance 2 from the hub, the vertices with distance 4 and 5 are marked -/
def star (s : Nat) : Bool × Bool := (decide (2 ≤ s), decide (4 ≤ s))

theorem star_safe {L : Graph} (hc : Conn L) {x₀ y z : Nat} (hyz : y ≠ z) (hp : (nl L).Perm [(x₀, y), (x₀, z)]) {a : Nat} (ha : (a, a) ∈ L) :
    Safe L 6 star B J W := by
  intro Z m hZ im hcount
  have hmem : ∀ e ∈ L, (m e.1, m e.2) ∈ Z ++ frame 6 star B J W := fun e he => edge_mem hcount he
  have hy : (x₀, y) ∈ nl L := hp.mem_iff.2 List.mem_cons_self
  have hz : (x₀, z) ∈ nl L := hp.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self)
  refine safe_of_edges hc (List.ne_nil_of_mem hy) hZ hmem (fun e he hf => ?_)
  obtain ⟨he', hne⟩ := mem_nl.1 he
  have hinj : ∀ {a b : Nat}, V L a → V L b → a ≠ b → m a ≠ m b := fun ha hb h h' => h (im _ _ ha hb h')
  have h1 : ∃ t j r, 0 < r ∧ r < 6 ∧ m e.1 = .lk t j r := by
    obtain ⟨t, _, j, _, s, hs, h⟩ := mem_frame.1 hf
    rcases mem_seg h with ⟨ho, h⟩ | ⟨ho, h⟩ | ⟨_, h⟩
    · simp only [star, decide_eq_true_eq] at ho
      exact ⟨t, j, s, by omega, hs, (congrArg Prod.fst h).trans (pos_inner (by omega) hs)⟩
    · simp only [star, decide_eq_false_iff_not] at ho
      exact ⟨t, j, s + 1, by omega, by omega, (congrArg Prod.fst h).trans (pos_inner (s := s + 1) (by omega) (by omega))⟩
    · exact absurd ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm) (hinj (V_fst he') (V_snd he') hne)
  obtain ⟨t, j, r, hr0, hr6, h1⟩ := h1
  have h2 : e.1 = x₀ := by
    have := hp.mem_iff.1 he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> rfl
  rw [h2] at h1
  have h3 : ∀ {w : Nat}, (x₀, w) ∈ nl L → (2 ≤ r ∧ m w = pos 6 t j (r + 1)) ∨ (r ≤ 2 ∧ m w = pos 6 t j (r - 1)) := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_nl.1 hw
    have h4 := hmem _ hw1
    have h5 := hinj (V_snd hw1) (V_fst hw1) (Ne.symm hw2)
    simp only at h4 h5
    rw [h1] at h4 h5
    rcases out_inner hZ h4 h5 with ⟨ho, h⟩ | ⟨_, ho, h⟩
    · simp only [star, decide_eq_true_eq] at ho; exact Or.inl ⟨ho, h⟩
    · simp only [star, decide_eq_false_iff_not] at ho; exact Or.inr ⟨by omega, h⟩
  have h4 : m y ≠ m z := hinj (V_snd (mem_nl.1 hy).1) (V_snd (mem_nl.1 hz).1) hyz
  -- so the copy lies in the middle, where no vertex is marked
  have h5 : ∀ u, V (nl L) u → ∃ s, s < 4 ∧ m u = .lk t j s := by
    have hr : r = 2 := by
      rcases h3 hy with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h3 hz with ⟨a3, a4⟩ | ⟨a3, a4⟩
      · exact absurd (a2.trans a4.symm) h4
      · omega
      · omega
      · exact absurd (a2.trans a4.symm) h4
    subst hr
    have h6 : ∀ {w : Nat}, (x₀, w) ∈ nl L → ∃ s, s < 4 ∧ m w = .lk t j s := by
      intro w hw
      rcases h3 hw with ⟨_, a2⟩ | ⟨_, a2⟩
      · exact ⟨3, by omega, a2.trans (pos_inner (by omega) (by omega))⟩
      · exact ⟨1, by omega, a2.trans (pos_inner (by omega) (by omega))⟩
    rintro u ⟨d, hd, hu⟩
    have := hp.mem_iff.1 hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> rcases hu with rfl | rfl
    · exact ⟨2, by omega, h1⟩
    · exact h6 hy
    · exact ⟨2, by omega, h1⟩
    · exact h6 hz
  obtain ⟨s, hs, h6⟩ := h5 a (conn_cover hc ⟨_, (mem_nl.1 hy).1, (mem_nl.1 hy).2⟩ a (V_fst ha))
  have h7 := hmem _ ha
  simp only at h7
  rw [h6] at h7
  have := loop_marked hZ h7
  simp only [star, decide_eq_true_eq] at this; omega

/-! ### the star with two leaves and no loops -/

theorem star_fails : ¬ ∃ s : Scheduler ⟨[(0,1),(0,2)], [(1,0),(1,2)]⟩, s.Reversible :=
  no_reversible_scheduler (A := [[(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)], [(0,1),(0,1),(0,1),(0,2),(0,2),(0,2)]])
    (N := [[(0,1),(0,1),(0,2),(0,2),(1,0),(1,2)]]) (by decide +kernel)

theorem star_rule {L R : Graph} {x₀ y z : Nat} (h1 : x₀ ≠ y) (h2 : x₀ ≠ z) (h3 : y ≠ z) (hL : L.Perm [(x₀, y), (x₀, z)])
    (hR : R.Perm [(y, x₀), (y, z)]) : ¬ ∃ s : Scheduler ⟨L, R⟩, s.Reversible := by
  intro h
  apply star_fails
  have e : RuleEquiv ⟨[(0,1),(0,2)], [(1,0),(1,2)]⟩ ⟨L, R⟩ := by
    refine ⟨fun i => if i = 0 then x₀ else if i = 1 then y else z, ?_, hL.symm, hR.symm⟩
    have hv : ∀ i, Rule.var ⟨[(0,1),(0,2)], [(1,0),(1,2)]⟩ i → i < 3 := by
      rintro i (⟨e, he, hi⟩ | ⟨e, he, hi⟩) <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rcases hi with rfl | rfl <;> decide
    intro i j hi hj hij
    have hi := hv i hi
    have hj := hv j hj
    match i, j, hi, hj with
    | 0, 0, _, _ => rfl
    | 0, 1, _, _ => exact absurd hij h1
    | 0, 2, _, _ => exact absurd hij h2
    | 1, 0, _, _ => exact absurd hij.symm h1
    | 1, 1, _, _ => rfl
    | 1, 2, _, _ => exact absurd hij h3
    | 2, 0, _, _ => exact absurd hij.symm h2
    | 2, 1, _, _ => exact absurd hij.symm h3
    | 2, 2, _, _ => rfl
  exact e.symm.some h

/-! ### no source leaf -/

/-- **Theorem.**  Let `L` be connected and without a source leaf.  A rule `L → R` with as many edges on the right as on the left
    has a reversible scheduler only if it changes nothing. -/
theorem no_source_leaf {L R : Graph} (hc : Conn L) (hlen : R.length = L.length) (hLR : ¬ L.Perm R) (hs : ∀ x, ¬ SourceLeaf L x) :
    ¬ ∃ s : Scheduler ⟨L, R⟩, s.Reversible := by
  intro h
  have hne : L ≠ [] := by
    rintro rfl
    rw [List.length_nil, List.length_eq_zero_iff] at hlen
    exact hLR (hlen ▸ List.Perm.refl _)
  obtain ⟨hVR, hiso⟩ := (connected_rules (r := ⟨L, R⟩) hc hne h).2.2 hlen.symm
  by_cases hV : VShape L
  · by_cases hr : Rigid L
    · rcases rigid_rules (r := ⟨L, R⟩) hc hne hr h with h1 | h1
      · exact hLR h1
      · simp only at h1; omega
    · obtain ⟨x₀, y, z, hyz, hy, hz, root, hcase⟩ := vshape_cases hc hV hr
      rcases hcase with ⟨hy', hz'⟩ | hp
      · exact mirror hc hne hlen hVR hLR (T := 4) (o := alternate) (d := 1) (by omega) (by omega) rfl rfl
          (fun B J W _ => alternate_safe hc hyz hy hz root hy' hz') h
      · by_cases hl : ∃ a, (a, a) ∈ L
        · obtain ⟨a, ha⟩ := hl
          exact mirror hc hne hlen hVR hLR (T := 6) (o := star) (d := 4) (by omega) (by omega) rfl rfl
            (fun B J W _ => star_safe hc hyz hp ha) h
        · -- the star without loops
          have eL : nl L = L := List.filter_eq_self.2 fun e he => by
            have : e.1 ≠ e.2 := fun h1 => hl ⟨e.1, by have h2 : e = (e.1, e.1) := Prod.ext rfl h1.symm
                                                      rw [← h2]; exact he⟩
            simp [this]
          obtain ⟨f, hf, hfp⟩ := hiso
          simp only at hf hfp
          have hlR : (nl R).length = R.length := by rw [← hfp.length_eq, List.length_map, eL, hlen]
          have eR : nl R = R := List.filter_sublist.eq_of_length hlR
          rw [eR] at hfp
          rw [eL] at hp hy hz hf hfp
          have hR : R.Perm [(f x₀, f y), (f x₀, f z)] := hfp.symm.trans (hp.map (ren f))
          have hx : x₀ ≠ y := fun h1 => hl ⟨x₀, by rw [← h1] at hy; exact hy⟩
          have hx' : x₀ ≠ z := fun h1 => hl ⟨x₀, by rw [← h1] at hz; exact hz⟩
          have hv : ∀ u, V L u → u = x₀ ∨ u = y ∨ u = z := by
            rintro u ⟨e, he, hu⟩
            have := hp.mem_iff.1 he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl | rfl <;> rcases hu with rfl | rfl <;> simp
          have m1 : (f x₀, f y) ∈ R := hR.mem_iff.2 List.mem_cons_self
          have m2 : (f x₀, f z) ∈ R := hR.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self)
          have v0 := hv _ (hVR _ (V_fst m1))
          have v1 := hv _ (hVR _ (V_snd m1))
          have v2 := hv _ (hVR _ (V_snd m2))
          have n1 : f x₀ ≠ f y := fun h1 => hx (hf _ _ (V_fst hy) (V_snd hy) h1)
          have n2 : f x₀ ≠ f z := fun h1 => hx' (hf _ _ (V_fst hz) (V_snd hz) h1)
          have n3 : f y ≠ f z := fun h1 => hyz (hf _ _ (V_snd hy) (V_snd hz) h1)
          simp only at v0 v1 v2
          have swap : ∀ a b c d : Nat, [(a, b), (c, d)].Perm [(c, d), (a, b)] := fun a b c d => List.Perm.swap _ _ _
          rcases v0 with v0 | v0 | v0 <;> rw [v0] at hR n1 n2
          · rcases v1 with v1 | v1 | v1
            · exact n1 v1.symm
            · rcases v2 with v2 | v2 | v2
              · exact n2 v2.symm
              · exact n3 (v1.trans v2.symm)
              · rw [v1, v2] at hR; exact hLR (hp.trans hR.symm)
            · rcases v2 with v2 | v2 | v2
              · exact n2 v2.symm
              · rw [v1, v2] at hR; exact hLR (hp.trans ((swap _ _ _ _).trans hR.symm))
              · exact n3 (v1.trans v2.symm)
          · rcases v1 with v1 | v1 | v1
            · rcases v2 with v2 | v2 | v2
              · exact n3 (v1.trans v2.symm)
              · exact n2 v2.symm
              · rw [v1, v2] at hR; exact star_rule hx hx' hyz hp hR h
            · exact n1 v1.symm
            · rcases v2 with v2 | v2 | v2
              · rw [v1, v2] at hR; exact star_rule hx hx' hyz hp (hR.trans (swap _ _ _ _)) h
              · exact n2 v2.symm
              · exact n3 (v1.trans v2.symm)
          · rcases v1 with v1 | v1 | v1
            · rcases v2 with v2 | v2 | v2
              · exact n3 (v1.trans v2.symm)
              · rw [v1, v2] at hR; exact star_rule hx' hx (Ne.symm hyz) (hp.trans (swap _ _ _ _)) hR h
              · exact n2 v2.symm
            · rcases v2 with v2 | v2 | v2
              · rw [v1, v2] at hR; exact star_rule hx' hx (Ne.symm hyz) (hp.trans (swap _ _ _ _)) (hR.trans (swap _ _ _ _)) h
              · exact n3 (v1.trans v2.symm)
              · exact n2 v2.symm
            · exact n1 v1.symm
  · refine mirror hc hne hlen hVR hLR (T := 2 * (verts L).length + 4) (o := direct (verts L).length) (d := (verts L).length + 1)
      (by omega) (by omega) ?_ ?_ (fun B J W hn => direct_safe hc hs hV hn) h
    · simp only [direct, decide_eq_true_eq]; omega
    · simp only [direct, decide_eq_true_eq]; omega

/-! ### all arrows reversed -/

def turn (e : Edge) : Edge := (e.2, e.1)
def Turn (G : Graph) : Graph := G.map turn

theorem turn_turn (G : Graph) : Turn (Turn G) = G := by
  unfold Turn; rw [List.map_map]; exact List.map_id _

theorem V_turn {G : Graph} {v : Nat} : V (Turn G) v ↔ V G v := by
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    exact ⟨d, hd, hv.symm⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨turn e, List.mem_map.2 ⟨e, he, rfl⟩, hv.symm⟩

theorem turn_perm {G H : Graph} (h : G.Perm H) : (Turn G).Perm (Turn H) := h.map _
theorem turn_append {G H : Graph} : Turn (G ++ H) = Turn G ++ Turn H := List.map_append
theorem turn_ren (f : Nat → Nat) (G : Graph) : (Turn G).map (ren f) = Turn (G.map (ren f)) := by
  unfold Turn; rw [List.map_map, List.map_map]; rfl

theorem turn_iso {G H : Graph} : Iso G H → Iso (Turn G) (Turn H) := by
  rintro ⟨f, hf, hp⟩
  exact ⟨f, fun x y hx hy => hf x y (V_turn.1 hx) (V_turn.1 hy), by rw [turn_ren]; exact turn_perm hp⟩

theorem turn_step {L R G H : Graph} : Step ⟨L, R⟩ G H → Step ⟨Turn L, Turn R⟩ (Turn G) (Turn H) := by
  rintro ⟨C, m, h⟩
  refine ⟨Turn C, m, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact h.inj x y (hx.imp V_turn.1 V_turn.1) (hy.imp V_turn.1 V_turn.1)
  · intro x hx hv
    exact h.new x ⟨V_turn.1 hx.1, fun h1 => hx.2 (V_turn.2 h1)⟩ (V_turn.1 hv)
  · have := turn_perm h.src
    rwa [turn_append, ← turn_ren] at this
  · have := turn_perm h.tgt
    rwa [turn_append, ← turn_ren] at this

theorem turn_scheduler {L R : Graph} (h : ∃ s : Scheduler ⟨L, R⟩, s.Reversible) : ∃ s : Scheduler ⟨Turn L, Turn R⟩, s.Reversible := by
  obtain ⟨s, hs⟩ := h
  have back : ∀ {G H : Graph}, Step ⟨Turn L, Turn R⟩ G H → Step ⟨L, R⟩ (Turn G) (Turn H) := by
    intro G H h
    have := turn_step h
    rwa [turn_turn, turn_turn] at this
  have act : ∀ {G : Graph}, Active ⟨Turn L, Turn R⟩ G → Active ⟨L, R⟩ (Turn G) := fun ⟨H, h⟩ => ⟨Turn H, back h⟩
  refine ⟨⟨fun G => Turn (s.next (Turn G)), fun G hG => ?_, fun G G' h => turn_iso (s.iso _ _ (turn_iso h))⟩, fun G G' hG hG' h => ?_⟩
  · have := turn_step (s.step _ (act hG))
    rwa [turn_turn] at this
  · have h1 := turn_iso h
    simp only [turn_turn] at h1
    have h2 := turn_iso (hs _ _ (act hG) (act hG') h1)
    rwa [turn_turn, turn_turn] at h2

/-- a vertex that belongs to one edge only, and this edge enters it -/
def SinkLeaf (L : Graph) (x : Nat) : Prop := ∃ y C, y ≠ x ∧ L.Perm ((y, x) :: C) ∧ ¬ V C x

theorem turn_conn {L : Graph} (hc : Conn L) : Conn (Turn L) := by
  rintro P hP ⟨v, hv, h⟩ w hw
  exact hc P (fun e he => (hP (turn e) (List.mem_map.2 ⟨e, he, rfl⟩)).symm) ⟨v, V_turn.1 hv, h⟩ w (V_turn.1 hw)

theorem no_sink_leaf {L R : Graph} (hc : Conn L) (hlen : R.length = L.length) (hLR : ¬ L.Perm R) (hs : ∀ x, ¬ SinkLeaf L x) :
    ¬ ∃ s : Scheduler ⟨L, R⟩, s.Reversible := by
  intro h
  refine no_source_leaf (turn_conn hc) (by simp only [Turn, List.length_map]; exact hlen) (fun hp => hLR ?_) ?_ (turn_scheduler h)
  · have := turn_perm hp
    rwa [turn_turn, turn_turn] at this
  · rintro x ⟨y, C, hne, hp, hV⟩
    refine hs x ⟨y, Turn C, hne, ?_, fun h1 => hV (V_turn.1 h1)⟩
    have := turn_perm hp
    rwa [turn_turn] at this

/-- **Theorem.**  Let `L` be connected, let `R` have as many edges as `L` and differ from it.  If `L` has no source leaf or no sink
    leaf, the rule `L → R` has no reversible scheduler. -/
theorem no_leaf {r : Rule} (hc : Conn r.lhs) (hlen : r.rhs.length = r.lhs.length) (hLR : ¬ r.lhs.Perm r.rhs)
    (hs : (∀ x, ¬ SourceLeaf r.lhs x) ∨ (∀ x, ¬ SinkLeaf r.lhs x)) : ¬ ∃ s : Scheduler r, s.Reversible := by
  obtain ⟨L, R⟩ := r
  rcases hs with hs | hs
  · exact no_source_leaf hc hlen hLR hs
  · exact no_sink_leaf hc hlen hLR hs

/-- The same theorem in the form of `rigid_rules`: a reversible rule adds edges or changes nothing. -/
theorem no_leaf_rules {r : Rule} (hc : Conn r.lhs) (hs : (∀ x, ¬ SourceLeaf r.lhs x) ∨ (∀ x, ¬ SinkLeaf r.lhs x))
    (h : ∃ s : Scheduler r, s.Reversible) : r.lhs.Perm r.rhs ∨ r.lhs.length < r.rhs.length := by
  by_cases hne : r.lhs = []
  · rw [hne]
    by_cases hR : r.rhs = []
    · rw [hR]; exact Or.inl (List.Perm.refl _)
    · exact Or.inr (List.length_pos_iff.2 hR)
  · have h1 := (connected_rules hc hne h).2.1
    by_cases h2 : r.rhs.length = r.lhs.length
    · exact Or.inl (Classical.byContradiction fun hp => no_leaf hc h2 hp hs h)
    · exact Or.inr (by omega)

/-- **Theorem.**  Let `L` be connected, and suppose that `L` without its loops has no symmetry, or that `L` has no source leaf, or
    that `L` has no sink leaf.  Then a rule `L → R` with a reversible scheduler adds edges or changes nothing. -/
theorem grow_or_same {r : Rule} (hc : Conn r.lhs)
    (h' : Rigid r.lhs ∨ (∀ x, ¬ SourceLeaf r.lhs x) ∨ (∀ x, ¬ SinkLeaf r.lhs x))
    (h : ∃ s : Scheduler r, s.Reversible) : r.lhs.Perm r.rhs ∨ r.lhs.length < r.rhs.length := by
  rcases h' with h' | h'
  · by_cases hne : r.lhs = []
    · refine no_leaf_rules hc (Or.inl ?_) h
      rintro x ⟨y, C, _, hp, _⟩
      rw [hne] at hp
      have := hp.length_eq
      simp at this
    · exact rigid_rules hc hne h' h
  · exact no_leaf_rules hc h' h

/-- An example with six symmetries, which `rigid_rules` does not cover: the centre of a star with three leaves moves,
    `ab ac ad → ba bc bd`. -/
theorem star_three : ¬ ∃ s : Scheduler ⟨[(0,1),(0,2),(0,3)], [(1,0),(1,2),(1,3)]⟩, s.Reversible := by
  refine no_leaf ?_ rfl (fun h => absurd (h.mem_iff.1 (show ((0,1) : Edge) ∈ [(0,1),(0,2),(0,3)] by decide)) (by decide)) (Or.inl ?_)
  · rintro P hP ⟨v, ⟨e, he, hv⟩, h⟩ w ⟨d, hd, hw⟩
    have h1 := hP (0,1) (by decide)
    have h2 := hP (0,2) (by decide)
    have h3 := hP (0,3) (by decide)
    have h0 : P 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all
  · rintro x ⟨y, C, _, hp, hV⟩
    have h1 : ((x, y) : Edge) ∈ [(0,1),(0,2),(0,3)] := hp.mem_iff.2 List.mem_cons_self
    have h2 : x = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1; omega
    subst h2
    -- the other two edges contain the centre as well
    have h3 : C ≠ [] := by
      intro h; subst h; have := hp.length_eq; simp at this
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h3
    have h4 : e ∈ [(0,1),(0,2),(0,3)] := hp.mem_iff.2 (List.mem_cons_of_mem _ he)
    refine hV ⟨e, he, Or.inl ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl | rfl <;> rfl

end Sched.Mirror
