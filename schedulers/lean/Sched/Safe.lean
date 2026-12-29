/-
  Sched/Safe.lean -- three kinds of links, and the left-hand sides whose copies do not use them.

  * direct links: two directed paths that leave the middle.  They are safe for every connected `L` without a source leaf,
    except when `L` without its loops consists of directed paths that leave one vertex in two directions.
  * alternating links: safe if `L` has only one vertex without incoming edges, and two neighbours of it have outgoing edges.
  * star links: direct links without loops near the middle.  Safe if `L` without its loops is `ab ac`, and `L` has a loop.
-/
import Sched.Mirror
namespace Sched.Mirror

/-- a vertex that belongs to one edge only, and this edge leaves it -/
def SourceLeaf (L : Graph) (x : Nat) : Prop := ∃ y C, y ≠ x ∧ L.Perm ((x, y) :: C) ∧ ¬ V C x

theorem mem_nl {L : Graph} {e : Edge} : e ∈ nl L ↔ e ∈ L ∧ e.1 ≠ e.2 := by
  unfold nl; rw [List.mem_filter]; simp

/-! ### edges of the links -/

variable {T : Nat} {o : Nat → Bool × Bool} {B J : Nat} {W : List Tuple}

theorem pos_far {t : Tuple} {j s : Nat} (hs : s + 2 ≤ T) : pos T t j s ≠ pos T t j (s + 2) := by
  intro h
  by_cases h0 : s = 0
  · subst h0; rw [pos_zero] at h
    have := (pos_hub h.symm).2; omega
  · rw [pos_inner (by omega) (by omega)] at h
    have := (pos_lk h.symm).2.2.1; omega

/-- two edges of links between the same vertices are at the same place -/
theorem seg_unique {t t' : Tuple} {j j' s s' : Nat} {a b : Vx} (hs : s < T) (hs' : s' < T) (hab : a ≠ b)
    (hi : (∃ t j s, a = .lk t j s) ∨ (∃ t j s, b = .lk t j s))
    (h : (a, b) ∈ seg T o B t j s) (h' : (a, b) ∈ seg T o B t' j' s') : t' = t ∧ j' = j ∧ s' = s := by
  -- the inner vertex shows the link
  have same : ∀ {x x' : Nat} {v : Vx}, (∃ t j s, v = .lk t j s) → v = pos T t j x → v = pos T t' j' x' → t' = t ∧ j' = j ∧ x' = x := by
    rintro x x' v ⟨t₁, j₁, s₁, rfl⟩ h1 h2
    obtain ⟨rfl, rfl, rfl, _⟩ := pos_lk h1.symm
    obtain ⟨rfl, rfl, rfl, _⟩ := pos_lk h2.symm
    exact ⟨rfl, rfl, rfl⟩
  have key : ∀ (x y x' y' : Nat), a = pos T t j x → b = pos T t j y → a = pos T t' j' x' → b = pos T t' j' y' →
      (t' = t ∧ j' = j) ∧ (x' = x ∨ y' = y) := by
    intro x y x' y' h1 h2 h3 h4
    rcases hi with hi | hi
    · have := same hi h1 h3; exact ⟨⟨this.1, this.2.1⟩, Or.inl this.2.2⟩
    · have := same hi h2 h4; exact ⟨⟨this.1, this.2.1⟩, Or.inr this.2.2⟩
  rcases mem_seg h with ⟨ho, h⟩ | ⟨ho, h⟩ | ⟨_, h⟩
  · have h1 : a = pos T t j s := congrArg Prod.fst h
    have h2 : b = pos T t j (s + 1) := congrArg Prod.snd h
    rcases mem_seg h' with ⟨ho', h'⟩ | ⟨ho', h'⟩ | ⟨_, h'⟩
    · have h3 : a = pos T t' j' s' := congrArg Prod.fst h'
      have h4 : b = pos T t' j' (s' + 1) := congrArg Prod.snd h'
      obtain ⟨h5, h6⟩ := key _ _ _ _ h1 h2 h3 h4
      exact ⟨h5.1, h5.2, by omega⟩
    · have h3 : a = pos T t' j' (s' + 1) := congrArg Prod.fst h'
      have h4 : b = pos T t' j' s' := congrArg Prod.snd h'
      obtain ⟨⟨rfl, rfl⟩, h6⟩ := key _ _ _ _ h1 h2 h3 h4
      rcases h6 with h6 | h6
      · subst h6; exact absurd (h4.symm.trans h2) (pos_far (by omega))
      · subst h6; exact absurd (h1.symm.trans h3) (pos_far (by omega))
    · exact absurd ((congrArg Prod.fst h').trans (congrArg Prod.snd h').symm) hab
  · have h1 : a = pos T t j (s + 1) := congrArg Prod.fst h
    have h2 : b = pos T t j s := congrArg Prod.snd h
    rcases mem_seg h' with ⟨ho', h'⟩ | ⟨ho', h'⟩ | ⟨_, h'⟩
    · have h3 : a = pos T t' j' s' := congrArg Prod.fst h'
      have h4 : b = pos T t' j' (s' + 1) := congrArg Prod.snd h'
      obtain ⟨⟨rfl, rfl⟩, h6⟩ := key _ _ _ _ h1 h2 h3 h4
      rcases h6 with h6 | h6
      · subst h6; exact absurd (h2.symm.trans h4) (pos_far (by omega))
      · subst h6; exact absurd (h3.symm.trans h1) (pos_far (by omega))
    · have h3 : a = pos T t' j' (s' + 1) := congrArg Prod.fst h'
      have h4 : b = pos T t' j' s' := congrArg Prod.snd h'
      obtain ⟨h5, h6⟩ := key _ _ _ _ h1 h2 h3 h4
      exact ⟨h5.1, h5.2, by omega⟩
    · exact absurd ((congrArg Prod.fst h').trans (congrArg Prod.snd h').symm) hab
  · exact absurd ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm) hab

/-- the edges of the links are simple -/
theorem count_link (hn : W.Nodup) {Z : GV} (hZ : Pts Z) {a b : Vx} (hab : a ≠ b)
    (hi : (∃ t j s, a = .lk t j s) ∨ (∃ t j s, b = .lk t j s)) : (Z ++ frame T o B J W).count (a, b) ≤ 1 := by
  have h0 : Z.count (a, b) = 0 := by
    rw [List.count_eq_zero]
    intro h
    obtain ⟨p, q, h⟩ := hZ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [ptOf] at h1 h2
    rcases hi with ⟨_, _, _, hi⟩ | ⟨_, _, _, hi⟩
    · rw [hi] at h1; exact absurd h1 (by simp)
    · rw [hi] at h2; exact absurd h2 (by simp)
  rw [List.count_append, h0, Nat.zero_add]
  by_cases h : (a, b) ∈ frame T o B J W
  · obtain ⟨t, ht, j, hj, s, hs, h⟩ := mem_frame.1 h
    rw [frame, count_flatMap_unique hn ht, block, count_flatMap_unique List.nodup_range (List.mem_range.2 hj), link,
      count_flatMap_unique List.nodup_range (List.mem_range.2 hs)]
    · unfold seg
      have h1 : (if s ≠ 0 ∧ (o s).2 = true then List.replicate (mark T B j s) (pos T t j s, pos T t j s) else []).count (a, b) = 0 := by
        rw [List.count_eq_zero]
        intro h
        split at h
        · have := List.eq_of_mem_replicate h
          exact hab ((congrArg Prod.fst this).trans (congrArg Prod.snd this).symm)
        · exact absurd h List.not_mem_nil
      rw [List.count_cons, h1, Nat.zero_add]
      split <;> split <;> omega
    · intro s' hs' hne h'; exact hne (seg_unique hs (List.mem_range.1 hs') hab hi h h').2.2
    · intro j' _ hne h'
      obtain ⟨s', hs', h'⟩ := List.mem_flatMap.1 h'
      exact hne (seg_unique hs (List.mem_range.1 hs') hab hi h h').2.1
    · intro t' _ hne h'
      obtain ⟨j', _, h'⟩ := List.mem_flatMap.1 h'
      obtain ⟨s', hs', h'⟩ := List.mem_flatMap.1 h'
      exact hne (seg_unique hs (List.mem_range.1 hs') hab hi h h').1
  · rw [List.count_eq_zero.2 h]; omega

/-- only marked vertices have loops -/
theorem loop_marked {Z : GV} (hZ : Pts Z) {t : Tuple} {j s : Nat} (h : (Vx.lk t j s, Vx.lk t j s) ∈ Z ++ frame T o B J W) : (o s).2 = true := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p, q, h6⟩ := hZ _ h
    have h7 := congrArg Prod.fst h6
    simp [ptOf] at h7
  · obtain ⟨t', _, j', _, s', hs', h3⟩ := mem_frame.1 h
    rcases mem_seg h3 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h0, h⟩
    · exact absurd ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)) (pos_ne hs')
    · exact absurd ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h)) (pos_ne hs')
    · obtain ⟨_, _, rfl, _⟩ := pos_lk (congrArg Prod.fst h).symm
      exact h0.2

/-- edges that leave a hub -/
theorem out_hub {Z : GV} (hZ : Pts Z) {t : Tuple} {b : Vx} (h : (.hub t, b) ∈ Z ++ frame T o B J W) : (o 0).1 = true := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p, q, h6⟩ := hZ _ h
    have h7 := congrArg Prod.fst h6
    simp [ptOf] at h7
  · obtain ⟨t', _, j', _, s', hs', h3⟩ := mem_frame.1 h
    rcases mem_seg h3 with ⟨ho, h⟩ | ⟨ho, h⟩ | ⟨h0, h⟩
    · obtain ⟨_, rfl⟩ := pos_hub (congrArg Prod.fst h).symm; exact ho
    · have h7 : pos T t' j' (s' + 1) = .hub t := (congrArg Prod.fst h).symm
      have := (pos_hub h7).2; omega
    · have := (pos_hub (congrArg Prod.fst h).symm).2; omega

/-! ### following a path backwards -/

section trace
variable {L : Graph} {X : GV} {m : Nat → Vx} {q : Nat → Vx} {k : Nat}

theorem edge_mem (hc : ∀ e ∈ L, L.count e ≤ X.count (m e.1, m e.2)) {e : Edge} (he : e ∈ L) : (m e.1, m e.2) ∈ X :=
  List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 he) (hc e he))

/-- A copy of a graph without source leaves that contains an edge of a one-way path contains the path before this edge. -/
theorem trace (hs : ∀ x, ¬ SourceLeaf L x) (im : ∀ x y, V L x → V L y → m x = m y → x = y)
    (hc : ∀ e ∈ L, L.count e ≤ X.count (m e.1, m e.2))
    (hq : ∀ i, i < k → (∀ b, (q (i + 1), b) ∈ X → b = q (i + 2)) ∧ (∀ b, (b, q (i + 1)) ∈ X → b = q i) ∧ X.count (q (i + 1), q (i + 2)) ≤ 1)
    {x y : Nat} (hx : (x, y) ∈ L) (hxy : y ≠ x) (hm : m x = q k) :
    ∀ i, i ≤ k → ∃ z w, (z, w) ∈ L ∧ w ≠ z ∧ m z = q (k - i) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨x, y, hx, hxy, hm⟩
  | succ i ih =>
    intro hi
    obtain ⟨z, w, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨hout, hin, hone⟩ := hq (k - (i + 1)) (by omega)
    rw [show k - (i + 1) + 1 = k - i by omega, ← h3] at hout hin hone
    have p := List.perm_cons_erase h1
    have h4 : V (L.erase (z, w)) z := Classical.byContradiction fun h => hs z ⟨w, _, h2, p, h⟩
    obtain ⟨e, he, h5⟩ := h4
    have he' : e ∈ L := List.mem_of_mem_erase he
    have e1 : ∀ u, (z, u) ∈ L.erase (z, w) → False := by
      intro u hu
      have hu' : (z, u) ∈ L := List.mem_of_mem_erase hu
      have a1 := hout _ (edge_mem hc h1)
      have a2 := hout _ (edge_mem hc hu')
      have : u = w := im u w (V_snd hu') (V_snd h1) (a2.trans a1.symm)
      subst this
      have c1 := hc _ h1
      have c2 : L.count (z, u) = (L.erase (z, u)).count (z, u) + 1 := by rw [p.count_eq, List.count_cons_self]
      have c3 : 0 < (L.erase (z, u)).count (z, u) := List.count_pos_iff.2 hu
      have a1' : m u = q (k - (i + 1) + 2) := a1
      simp only at c1
      rw [a1'] at c1
      omega
    obtain ⟨a, b⟩ := e
    rcases h5 with h5 | h5
    · simp only at h5; subst h5; exact absurd he (e1 b)
    · simp only at h5; subst h5
      by_cases hab : a = b
      · subst hab; exact absurd he (e1 a)
      · exact ⟨a, b, he', Ne.symm hab, hin _ (edge_mem hc he')⟩

/-- the path is not longer than `L` -/
theorem trace_short (hs : ∀ x, ¬ SourceLeaf L x) (im : ∀ x y, V L x → V L y → m x = m y → x = y)
    (hc : ∀ e ∈ L, L.count e ≤ X.count (m e.1, m e.2))
    (hq : ∀ i, i < k → (∀ b, (q (i + 1), b) ∈ X → b = q (i + 2)) ∧ (∀ b, (b, q (i + 1)) ∈ X → b = q i) ∧ X.count (q (i + 1), q (i + 2)) ≤ 1)
    (hinj : ∀ i j, i ≤ k → j ≤ k → q i = q j → i = j)
    {x y : Nat} (hx : (x, y) ∈ L) (hxy : y ≠ x) (hm : m x = q k) : k < (verts L).length := by
  classical
  have h := trace hs im hc hq hx hxy hm
  let f : Nat → Nat := fun i => if hi : i ≤ k then Classical.choose (h i hi) else 0
  have hf : ∀ i, i ≤ k → V L (f i) ∧ m (f i) = q (k - i) := by
    intro i hi
    simp only [f, hi, dite_true]
    obtain ⟨w, h1, _, h2⟩ := Classical.choose_spec (h i hi)
    exact ⟨V_fst h1, h2⟩
  have h1 : ((List.range (k + 1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 (List.nodup_range (n := k + 1)))
    intro a b ha hb hne heq
    have ha := List.mem_range.1 ha
    have hb := List.mem_range.1 hb
    have h2 := (hf a (by omega)).2
    rw [heq, (hf b (by omega)).2] at h2
    have := hinj _ _ (by omega) (by omega) h2
    omega
  have h2 := h1.length_le_of_subset (l₂ := verts L) (by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    exact mem_verts.2 (hf i (by have := List.mem_range.1 hi; omega)).1)
  rw [List.length_map, List.length_range] at h2
  omega

end trace

/-! ### direct links -/

/-- `L` without its loops consists of directed paths that leave one place in two directions -/
def VShape (L : Graph) : Prop :=
  (nl L).Nodup ∧ ∃ N p, InjOn p (V L) ∧ ∀ e ∈ nl L, (N ≤ p e.1 ∧ p e.2 = p e.1 + 1) ∨ (p e.1 ≤ N ∧ p e.2 + 1 = p e.1)

/-- Links with `2 * v + 4` edges.  The middle has the distance `v + 2` from both ends.  The middle and its two neighbours are
    marked. -/
def direct (v s : Nat) : Bool × Bool := (decide (v + 2 ≤ s), decide (v < s ∧ s < v + 4))

theorem direct_safe {L : Graph} (hc : Conn L) (hs : ∀ x, ¬ SourceLeaf L x) (hV : ¬ VShape L) (hn : W.Nodup) :
    Safe L (2 * (verts L).length + 4) (direct (verts L).length) B J W := by
  classical
  intro Z m hZ im hcount
  generalize hv : (verts L).length = v at hcount
  have hmem : ∀ e ∈ L, (m e.1, m e.2) ∈ Z ++ frame (2 * v + 4) (direct v) B J W := fun e he => edge_mem hcount he
  have unmarked : ∀ {t : Tuple} {j s : Nat}, s ≤ v ∨ v + 4 ≤ s → (Vx.lk t j s, Vx.lk t j s) ∉ Z ++ frame (2 * v + 4) (direct v) B J W := by
    intro t j s h h1
    have := loop_marked hZ h1
    simp only [direct, decide_eq_true_eq] at this; omega
  -- no edge of the copy enters a point
  have up : ∀ {t : Tuple} {j x y : Nat}, (x, y) ∈ L → y ≠ x → m x ≠ pos (2 * v + 4) t j (2 * v + 3) := by
    intro t j x y hxy hne hm
    have inner : ∀ i, 0 < i → i ≤ v → pos (2 * v + 4) t j (v + 3 + i) = .lk t j (v + 3 + i) := fun i _ _ => pos_inner (by omega) (by omega)
    have := trace_short (q := fun i => pos (2 * v + 4) t j (v + 3 + i)) (k := v) hs im hcount (by
      intro i hi
      rw [inner (i + 1) (by omega) (by omega)]
      refine ⟨fun b hb => ?_, fun b hb => ?_, ?_⟩
      · by_cases h : b = .lk t j (v + 3 + (i + 1))
        · subst h; exact absurd hb (unmarked (Or.inr (by omega)))
        · rcases out_inner hZ hb h with ⟨_, h⟩ | ⟨_, h, _⟩
          · exact h
          · simp only [direct, decide_eq_false_iff_not] at h; omega
      · by_cases h : b = .lk t j (v + 3 + (i + 1))
        · subst h; exact absurd hb (unmarked (Or.inr (by omega)))
        · rcases in_inner hZ hb h with ⟨h, _⟩ | ⟨_, _, h⟩
          · simp only [direct, decide_eq_false_iff_not] at h; omega
          · exact h
      · refine count_link hn hZ ?_ (Or.inl ⟨_, _, _, rfl⟩)
        rw [← inner (i + 1) (by omega) (by omega)]
        exact pos_ne (by omega)) (by
      intro a b ha hb hab
      rw [pos_inner (by omega) (by omega), pos_inner (by omega) (by omega)] at hab
      simp only [Vx.lk.injEq] at hab; omega) hxy hne (by rw [hm]; congr 1; omega)
    omega
  -- no edge of the copy enters a hub
  have down : ∀ {t : Tuple} {j x y : Nat}, (x, y) ∈ L → y ≠ x → m x ≠ pos (2 * v + 4) t j 1 := by
    intro t j x y hxy hne hm
    have inner : ∀ i, i ≤ v → pos (2 * v + 4) t j (v + 1 - i) = .lk t j (v + 1 - i) := fun i _ => pos_inner (by omega) (by omega)
    have := trace_short (q := fun i => pos (2 * v + 4) t j (v + 1 - i)) (k := v) hs im hcount (by
      intro i hi
      rw [inner (i + 1) (by omega)]
      refine ⟨fun b hb => ?_, fun b hb => ?_, ?_⟩
      · by_cases h : b = .lk t j (v + 1 - (i + 1))
        · subst h; exact absurd hb (unmarked (Or.inl (by omega)))
        · rcases out_inner hZ hb h with ⟨h, _⟩ | ⟨_, _, h⟩
          · simp only [direct, decide_eq_true_eq] at h; omega
          · rw [h]; congr 1
      · by_cases h : b = .lk t j (v + 1 - (i + 1))
        · subst h; exact absurd hb (unmarked (Or.inl (by omega)))
        · rcases in_inner hZ hb h with ⟨_, h⟩ | ⟨_, h, _⟩
          · rw [h]; congr 1; omega
          · simp only [direct, decide_eq_true_eq] at h; omega
      · refine count_link hn hZ ?_ (Or.inl ⟨_, _, _, rfl⟩)
        rw [← inner (i + 1) (by omega)]
        have := pos_ne (T := 2 * v + 4) (t := t) (j := j) (s := v + 1 - (i + 2)) (by omega)
        rw [show v + 1 - (i + 2) + 1 = v + 1 - (i + 1) by omega] at this
        exact Ne.symm this) (by
      intro a b ha hb hab
      rw [inner a ha, inner b hb] at hab
      simp only [Vx.lk.injEq] at hab; omega) hxy hne (by rw [hm]; congr 1; omega)
    omega
  -- the places of the edges
  have key : ∀ e ∈ L, e.1 = e.2 ∨ ((∃ p, m e.1 = ptOf p) ∧ ∃ p, m e.2 = ptOf p) ∨
      ∃ t j s s', m e.1 = .lk t j s ∧ m e.2 = .lk t j s' ∧ ((v + 2 ≤ s ∧ s' = s + 1) ∨ (s ≤ v + 2 ∧ s' + 1 = s)) := by
    intro e he
    by_cases hne : e.1 = e.2
    · exact Or.inl hne
    · refine Or.inr ?_
      rcases List.mem_append.1 (hmem e he) with h | h
      · obtain ⟨p, q, h⟩ := hZ _ h
        exact Or.inl ⟨⟨p, congrArg Prod.fst h⟩, ⟨q, congrArg Prod.snd h⟩⟩
      · obtain ⟨t, _, j, _, s, hs', h⟩ := mem_frame.1 h
        rcases mem_seg h with ⟨ho, h⟩ | ⟨ho, h⟩ | ⟨_, h⟩
        · simp only [direct, decide_eq_true_eq] at ho
          have h1 : m e.1 = pos (2 * v + 4) t j s := congrArg Prod.fst h
          have h2 : m e.2 = pos (2 * v + 4) t j (s + 1) := congrArg Prod.snd h
          by_cases hl : s = 2 * v + 3
          · subst hl; exact absurd h1 (up (y := e.2) he (Ne.symm hne))
          · rw [pos_inner (by omega) hs'] at h1
            rw [pos_inner (by omega) (by omega)] at h2
            exact Or.inr ⟨t, j, s, s + 1, h1, h2, Or.inl ⟨ho, rfl⟩⟩
        · simp only [direct, decide_eq_false_iff_not] at ho
          have h1 : m e.1 = pos (2 * v + 4) t j (s + 1) := congrArg Prod.fst h
          have h2 : m e.2 = pos (2 * v + 4) t j s := congrArg Prod.snd h
          by_cases hl : s = 0
          · subst hl; exact absurd h1 (down (y := e.2) he (Ne.symm hne))
          · rw [pos_inner (by omega) (by omega)] at h1
            rw [pos_inner (by omega) hs'] at h2
            exact Or.inr ⟨t, j, s + 1, s, h1, h2, Or.inr ⟨by omega, rfl⟩⟩
        · exact absurd (im _ _ (V_fst he) (V_snd he) ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)) hne
  by_cases hP : ∃ x, V L x ∧ ∃ p, m x = ptOf p
  · refine hc (fun x => ∃ p, m x = ptOf p) (fun e he => ?_) hP
    rcases key e he with h | h | ⟨t, j, s, s', h1, h2, _⟩
    · rw [h]
    · exact ⟨fun _ => h.2, fun _ => h.1⟩
    · constructor
      · rintro ⟨p, h⟩; rw [h1] at h; simp [ptOf] at h
      · rintro ⟨p, h⟩; rw [h2] at h; simp [ptOf] at h
  · -- otherwise `L` lies in one link
    exfalso
    apply hV
    have key' : ∀ e ∈ nl L, ∃ t j s s', m e.1 = .lk t j s ∧ m e.2 = .lk t j s' ∧ ((v + 2 ≤ s ∧ s' = s + 1) ∨ (s ≤ v + 2 ∧ s' + 1 = s)) := by
      intro e he
      obtain ⟨he, hne⟩ := mem_nl.1 he
      rcases key e he with h | h | h
      · exact absurd h hne
      · exact absurd ⟨e.1, V_fst he, h.1⟩ hP
      · exact h
    refine ⟨?_, ?_⟩
    · rw [List.nodup_iff_count]
      intro e
      by_cases he : e ∈ nl L
      · obtain ⟨t, j, s, s', h1, h2, h3⟩ := key' e he
        obtain ⟨he', hne⟩ := mem_nl.1 he
        have c1 := hcount e he'
        have c2 := count_link (T := 2 * v + 4) (o := direct v) (B := B) (J := J) hn hZ (a := m e.1) (b := m e.2)
          (fun h => hne (im _ _ (V_fst he') (V_snd he') h)) (Or.inl ⟨_, _, _, h1⟩)
        have c3 : (nl L).count e ≤ L.count e := (List.filter_sublist).count_le e
        omega
      · rw [List.count_eq_zero.2 he]; omega
    · by_cases hnl : nl L = []
      · exact ⟨0, id, fun _ _ _ _ h => h, by rw [hnl]; intro e he; exact absurd he List.not_mem_nil⟩
      · obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hnl
        obtain ⟨t₀, j₀, s₀, _, h0, _, _⟩ := key' e₀ he₀
        have hall : ∀ x, V L x → ∃ s, m x = .lk t₀ j₀ s := by
          refine hc (fun x => ∃ s, m x = .lk t₀ j₀ s) (fun e he => ?_) ⟨e₀.1, V_nl (V_fst he₀), s₀, h0⟩
          rcases key e he with h | h | ⟨t, j, s, s', h1, h2, _⟩
          · rw [h]
          · exact absurd ⟨e.1, V_fst he, h.1⟩ hP
          · constructor
            · rintro ⟨s₁, h⟩; rw [h1] at h; simp only [Vx.lk.injEq] at h; exact ⟨s', by rw [h2, h.1, h.2.1]⟩
            · rintro ⟨s₁, h⟩; rw [h2] at h; simp only [Vx.lk.injEq] at h; exact ⟨s, by rw [h1, h.1, h.2.1]⟩
        let p : Nat → Nat := fun x => match m x with | .lk _ _ s => s | _ => 0
        have hp : ∀ x, V L x → m x = .lk t₀ j₀ (p x) := by
          intro x hx; obtain ⟨s, h⟩ := hall x hx; simp only [p, h]
        refine ⟨v + 2, p, fun x y hx hy h => im x y hx hy (by rw [hp x hx, hp y hy, h]), fun e he => ?_⟩
        obtain ⟨t, j, s, s', h1, h2, h3⟩ := key' e he
        have e1 : p e.1 = s := by simp only [p, h1]
        have e2 : p e.2 = s' := by simp only [p, h2]
        rw [e1, e2]; exact h3

end Sched.Mirror
