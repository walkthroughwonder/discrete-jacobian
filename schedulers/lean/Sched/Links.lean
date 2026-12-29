/-
  Sched/Links.lean -- the frame of a list of tuples of points.

  For every tuple `t` the frame has a hub, and for every place `j` of the tuple a path of `T` edges, the link, from the hub to the
  point `t j`.  The parameter `o` gives the directions of the edges and says which inner vertices are marked.  A mark is a number
  of loops that shows the place `j` and the distance from the hub, and it is larger than the number of loops at any point.

  `frame_ext`: a map of the points that permutes the tuples extends to a symmetry of the frame.
  `frame_rigid`: conversely, an isomorphism between two graphs with the same frame maps every tuple to a tuple, if two
  consecutive vertices of the links are marked.
-/
import Sched.Frame
namespace Sched.Mirror

abbrev Tuple := List (Nat × Nat)

def ptOf (p : Nat × Nat) : Vx := .pt p.1 p.2

theorem ptOf_inj {p q : Nat × Nat} (h : ptOf p = ptOf q) : p = q := by
  simp only [ptOf, Vx.pt.injEq] at h; exact Prod.ext h.1 h.2

/-- the vertex at distance `s` from the hub on link `j` of the tuple `t` -/
def pos (T : Nat) (t : Tuple) (j s : Nat) : Vx :=
  if s = 0 then .hub t else if s = T then ptOf (t.getD j (0, 0)) else .lk t j s

/-- number of loops at a marked vertex -/
def mark (T B j s : Nat) : Nat := B + (j * T + s)

/-- the edge between distance `s` and `s + 1`, with the loops at distance `s`.  The first component of `o s` is the direction
    of the edge, the second says whether the vertex at distance `s` is marked by loops. -/
def seg (T : Nat) (o : Nat → Bool × Bool) (B : Nat) (t : Tuple) (j s : Nat) : GV :=
  (if (o s).1 then (pos T t j s, pos T t j (s + 1)) else (pos T t j (s + 1), pos T t j s)) ::
    (if s ≠ 0 ∧ (o s).2 = true then List.replicate (mark T B j s) (pos T t j s, pos T t j s) else [])

def link (T : Nat) (o : Nat → Bool × Bool) (B : Nat) (t : Tuple) (j : Nat) : GV := (List.range T).flatMap (seg T o B t j)
def block (T : Nat) (o : Nat → Bool × Bool) (B J : Nat) (t : Tuple) : GV := (List.range J).flatMap (link T o B t)
def frame (T : Nat) (o : Nat → Bool × Bool) (B J : Nat) (W : List Tuple) : GV := W.flatMap (block T o B J)

variable {T : Nat} {o : Nat → Bool × Bool} {B J : Nat} {W : List Tuple}

theorem mem_frame {e : Vx × Vx} : e ∈ frame T o B J W ↔ ∃ t ∈ W, ∃ j, j < J ∧ ∃ s, s < T ∧ e ∈ seg T o B t j s := by
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
    obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 h
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
    exact ⟨t, ht, j, List.mem_range.1 hj, s, List.mem_range.1 hs, h⟩
  · rintro ⟨t, ht, j, hj, s, hs, h⟩
    exact List.mem_flatMap.2 ⟨t, ht, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_flatMap.2 ⟨s, List.mem_range.2 hs, h⟩⟩⟩

theorem mem_seg {t : Tuple} {j s : Nat} {e : Vx × Vx} (h : e ∈ seg T o B t j s) :
    ((o s).1 = true ∧ e = (pos T t j s, pos T t j (s + 1))) ∨ ((o s).1 = false ∧ e = (pos T t j (s + 1), pos T t j s)) ∨
      ((s ≠ 0 ∧ (o s).2 = true) ∧ e = (pos T t j s, pos T t j s)) := by
  rcases List.mem_cons.1 h with h | h
  · split at h
    · rename_i h1; exact Or.inl ⟨h1, h⟩
    · rename_i h1; exact Or.inr (Or.inl ⟨by simpa using h1, h⟩)
  · split at h
    · rename_i h1; exact Or.inr (Or.inr ⟨h1, List.eq_of_mem_replicate h⟩)
    · exact absurd h List.not_mem_nil

theorem pos_inner {t : Tuple} {j s : Nat} (h0 : 0 < s) (h1 : s < T) : pos T t j s = .lk t j s := by
  simp [pos, show s ≠ 0 by omega, show s ≠ T by omega]

theorem pos_zero {t : Tuple} {j : Nat} : pos T t j 0 = .hub t := by simp [pos]

theorem pos_end {t : Tuple} {j : Nat} (h : 0 < T) : pos T t j T = ptOf (t.getD j (0, 0)) := by
  simp [pos, show T ≠ 0 by omega]

theorem pos_lk {t t' : Tuple} {j j' s s' : Nat} (h : pos T t j s = .lk t' j' s') : t = t' ∧ j = j' ∧ s = s' ∧ 0 < s ∧ s ≠ T := by
  unfold pos at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp [ptOf])
    · simp only [Vx.lk.injEq] at h; exact ⟨h.1, h.2.1, h.2.2, by omega, by omega⟩

theorem pos_hub {t t' : Tuple} {j s : Nat} (h : pos T t j s = .hub t') : t = t' ∧ s = 0 := by
  unfold pos at h
  split at h
  · simp only [Vx.hub.injEq] at h; exact ⟨h, by omega⟩
  · split at h
    · exact absurd h (by simp [ptOf])
    · exact absurd h (by simp)

theorem pos_ne {t : Tuple} {j s : Nat} (hs : s < T) : pos T t j s ≠ pos T t j (s + 1) := by
  intro h
  by_cases h0 : s = 0
  · subst h0; rw [pos_zero] at h
    have := (pos_hub h.symm).2; omega
  · rw [pos_inner (by omega) hs] at h
    have := (pos_lk h.symm).2.2.1; omega

/-! ### symmetry -/

/-- a map of the points, extended to the frames -/
def ext (h : Nat × Nat → Nat × Nat) : Vx → Vx
  | .pt i x => ptOf (h (i, x))
  | .hub t => .hub (t.map h)
  | .lk t j s => .lk (t.map h) j s

theorem pos_ext {h : Nat × Nat → Nat × Nat} {t : Tuple} {j s : Nat} (hj : j < t.length) :
    ext h (pos T t j s) = pos T (t.map h) j s := by
  unfold pos
  split
  · rfl
  · split
    · simp only [ext, ptOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.getD_some]
    · rfl

theorem seg_ext {h : Nat × Nat → Nat × Nat} {t : Tuple} {j s : Nat} (hj : j < t.length) :
    (seg T o B t j s).map (mv (ext h)) = seg T o B (t.map h) j s := by
  unfold seg
  rw [List.map_cons]
  congr 1
  · split <;> simp only [mv, pos_ext hj]
  · split
    · simp only [List.map_replicate, mv, pos_ext hj]
    · rfl

theorem frame_map {h : Nat × Nat → Nat × Nat} (hW : ∀ t ∈ W, t.length = J) :
    (frame T o B J W).map (mv (ext h)) = frame T o B J (W.map (List.map h)) := by
  unfold frame
  rw [List.map_flatMap, List.flatMap_map]
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro t ht
  unfold block
  rw [List.map_flatMap, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro j hj
  unfold link
  rw [List.map_flatMap, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro s _
  exact seg_ext (by rw [hW t ht]; exact List.mem_range.1 hj)

/-- a map of the points that permutes the tuples extends to a symmetry of the frame -/
theorem frame_ext {h : Nat × Nat → Nat × Nat} (hW : ∀ t ∈ W, t.length = J) (hp : (W.map (List.map h)).Perm W) :
    ((frame T o B J W).map (mv (ext h))).Perm (frame T o B J W) := by
  rw [frame_map hW]; exact hp.flatMap_right _

/-! ### loops -/

theorem count_mark (hn : W.Nodup) {t : Tuple} (ht : t ∈ W) {j s : Nat} (hj : j < J) (h0 : 0 < s) (hs : s < T) (hm : (o s).2 = true) :
    (frame T o B J W).count (.lk t j s, .lk t j s) = mark T B j s := by
  have loop : ∀ {t' : Tuple} {j' s' : Nat}, s' < T → (Vx.lk t j s, Vx.lk t j s) ∈ seg T o B t' j' s' → t' = t ∧ j' = j ∧ s' = s := by
    intro t' j' s' hs' h
    rcases mem_seg h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact absurd ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)) (pos_ne hs')
    · exact absurd ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h)) (pos_ne hs')
    · have := pos_lk (congrArg Prod.fst h).symm; exact ⟨this.1, this.2.1, this.2.2.1⟩
  rw [frame, count_flatMap_unique hn ht, block, count_flatMap_unique List.nodup_range (List.mem_range.2 hj), link,
    count_flatMap_unique List.nodup_range (List.mem_range.2 hs)]
  · unfold seg
    rw [pos_inner h0 hs, List.count_cons, ite_eq_left (And.intro (by omega) hm), List.count_replicate_self]
    have hne := pos_ne (t := t) (j := j) hs
    rw [pos_inner h0 hs] at hne
    split
    · rw [ite_eq_right (by simp only [beq_iff_eq, Prod.mk.injEq, not_and]; intro _ h; exact hne h.symm)]; rfl
    · rw [ite_eq_right (by simp only [beq_iff_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hne)]; rfl
  · intro s' hs' hne h; exact hne (loop (List.mem_range.1 hs') h).2.2
  · intro j' _ hne h
    obtain ⟨s', hs', h⟩ := List.mem_flatMap.1 h
    exact hne (loop (List.mem_range.1 hs') h).2.1
  · intro t' _ hne h
    obtain ⟨j', _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨s', hs', h⟩ := List.mem_flatMap.1 h
    exact hne (loop (List.mem_range.1 hs') h).1

theorem mark_inj {j s j' s' : Nat} (hs : s < T) (hs' : s' < T) (h : mark T B j s = mark T B j' s') : j = j' ∧ s = s' := by
  have h1 : j * T + s = j' * T + s' := by unfold mark at h; omega
  have h2 : (j * T + s) % T = s := by rw [Nat.mul_add_mod_of_lt hs]
  have h3 : (j' * T + s') % T = s' := by rw [Nat.mul_add_mod_of_lt hs']
  have h4 : s = s' := by rw [← h2, h1, h3]
  subst h4
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h1), rfl⟩

/-! ### rigidity -/

/-- all edges run between points -/
def Pts (Z : GV) : Prop := ∀ e ∈ Z, ∃ p q, e = (ptOf p, ptOf q)

/-- only the marked vertices of the links have many loops -/
theorem many_loops (hn : W.Nodup) {Z : GV} (hZ : Pts Z) (hB : ∀ v, Z.count (v, v) < B) {v : Vx}
    (h : B ≤ (Z ++ frame T o B J W).count (v, v)) : ∃ t ∈ W, ∃ j, j < J ∧ ∃ s, 0 < s ∧ s < T ∧ v = .lk t j s ∧
      (Z ++ frame T o B J W).count (v, v) = mark T B j s := by
  have h1 := hB v
  rw [List.count_append] at h
  have h2 : (v, v) ∈ frame T o B J W := List.count_pos_iff.1 (by omega)
  obtain ⟨t, ht, j, hj, s, hs, h3⟩ := mem_frame.1 h2
  have h4 : (s ≠ 0 ∧ (o s).2 = true) ∧ v = pos T t j s := by
    rcases mem_seg h3 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h0, h⟩
    · exact absurd ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)) (pos_ne hs)
    · exact absurd ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h)) (pos_ne hs)
    · exact ⟨h0, congrArg Prod.fst h⟩
  have h5 : 0 < s := by have := h4.1.1; omega
  rw [pos_inner h5 hs] at h4
  refine ⟨t, ht, j, hj, s, h5, hs, h4.2, ?_⟩
  rw [List.count_append, h4.2, count_mark hn ht hj h5 hs h4.1.2]
  have : Z.count (Vx.lk t j s, Vx.lk t j s) = 0 := by
    rw [List.count_eq_zero]
    intro h5
    obtain ⟨p, q, h6⟩ := hZ _ h5
    have := congrArg Prod.fst h6
    simp [ptOf] at this
  omega

def Adj (X : GV) (a b : Vx) : Prop := (a, b) ∈ X ∨ (b, a) ∈ X

/-- edges that leave an inner vertex -/
theorem out_inner {Z : GV} (hZ : Pts Z) {t : Tuple} {j s : Nat} {b : Vx} (h : (.lk t j s, b) ∈ Z ++ frame T o B J W)
    (hb : b ≠ .lk t j s) : ((o s).1 = true ∧ b = pos T t j (s + 1)) ∨ (0 < s ∧ (o (s - 1)).1 = false ∧ b = pos T t j (s - 1)) := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p, q, h6⟩ := hZ _ h
    have h7 := congrArg Prod.fst h6
    simp [ptOf] at h7
  · obtain ⟨t', _, j', _, s', hs', h3⟩ := mem_frame.1 h
    rcases mem_seg h3 with ⟨ho, h⟩ | ⟨ho, h⟩ | ⟨_, h⟩
    · obtain ⟨rfl, rfl, rfl, _⟩ := pos_lk (congrArg Prod.fst h).symm
      exact Or.inl ⟨ho, congrArg Prod.snd h⟩
    · have h7 : pos T t' j' (s' + 1) = .lk t j s := (congrArg Prod.fst h).symm
      obtain ⟨rfl, rfl, rfl, _⟩ := pos_lk h7
      exact Or.inr ⟨by omega, ho, congrArg Prod.snd h⟩
    · exact absurd ((congrArg Prod.snd h).trans (congrArg Prod.fst h).symm) hb

/-- edges that enter an inner vertex -/
theorem in_inner {Z : GV} (hZ : Pts Z) {t : Tuple} {j s : Nat} {b : Vx} (h : (b, .lk t j s) ∈ Z ++ frame T o B J W)
    (hb : b ≠ .lk t j s) : ((o s).1 = false ∧ b = pos T t j (s + 1)) ∨ (0 < s ∧ (o (s - 1)).1 = true ∧ b = pos T t j (s - 1)) := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p, q, h6⟩ := hZ _ h
    have h7 := congrArg Prod.snd h6
    simp [ptOf] at h7
  · obtain ⟨t', _, j', _, s', hs', h3⟩ := mem_frame.1 h
    rcases mem_seg h3 with ⟨ho, h⟩ | ⟨ho, h⟩ | ⟨_, h⟩
    · have h7 : pos T t' j' (s' + 1) = .lk t j s := (congrArg Prod.snd h).symm
      obtain ⟨rfl, rfl, rfl, _⟩ := pos_lk h7
      exact Or.inr ⟨by omega, ho, congrArg Prod.fst h⟩
    · obtain ⟨rfl, rfl, rfl, _⟩ := pos_lk (congrArg Prod.snd h).symm
      exact Or.inl ⟨ho, congrArg Prod.fst h⟩
    · exact absurd ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm) hb

/-- the neighbours of an inner vertex -/
theorem adj_inner {Z : GV} (hZ : Pts Z) {t : Tuple} {j s : Nat} {b : Vx} (h : Adj (Z ++ frame T o B J W) (.lk t j s) b)
    (hb : b ≠ .lk t j s) : b = pos T t j (s + 1) ∨ (0 < s ∧ b = pos T t j (s - 1)) := by
  rcases h with h | h
  · rcases out_inner hZ h hb with h | h
    · exact Or.inl h.2
    · exact Or.inr ⟨h.1, h.2.2⟩
  · rcases in_inner hZ h hb with h | h
    · exact Or.inl h.2
    · exact Or.inr ⟨h.1, h.2.2⟩

/-- consecutive vertices of a link are neighbours -/
theorem adj_link {Z : GV} {t : Tuple} (ht : t ∈ W) {j s : Nat} (hj : j < J) (hs : s < T) :
    Adj (Z ++ frame T o B J W) (pos T t j s) (pos T t j (s + 1)) := by
  have h : (if (o s).1 then (pos T t j s, pos T t j (s + 1)) else (pos T t j (s + 1), pos T t j s)) ∈ Z ++ frame T o B J W :=
    List.mem_append.2 (Or.inr (mem_frame.2 ⟨t, ht, j, hj, s, hs, List.mem_cons_self⟩))
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- An isomorphism between two graphs with the same frame maps every tuple to a tuple, if two consecutive vertices of the links
    are marked. -/
theorem frame_rigid (hn : W.Nodup) {c : Nat} (hc : 0 < c) (hcT : c + 1 < T) (hm : (o c).2 = true) (hm' : (o (c + 1)).2 = true)
    {Z Z' : GV} (hZ : Pts Z) (hZ' : Pts Z')
    (hB : ∀ v, Z.count (v, v) < B) (hB' : ∀ v, Z'.count (v, v) < B) {φ : Vx → Vx}
    (hφ : ∀ a b, VV (Z ++ frame T o B J W) a → VV (Z ++ frame T o B J W) b → φ a = φ b → a = b)
    (hp : ((Z ++ frame T o B J W).map (mv φ)).Perm (Z' ++ frame T o B J W)) {t : Tuple} (ht : t ∈ W) :
    ∃ t' ∈ W, ∀ j, j < J → φ (ptOf (t.getD j (0, 0))) = ptOf (t'.getD j (0, 0)) := by
  -- vertices and neighbours
  have vert : ∀ {j s : Nat}, j < J → s ≤ T → VV (Z ++ frame T o B J W) (pos T t j s) := by
    intro j s hj hs
    by_cases h : s < T
    · rcases adj_link (Z := Z) (o := o) (B := B) ht hj h with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    · have : s = T - 1 + 1 := by omega
      subst this
      rcases adj_link (Z := Z) (o := o) (B := B) ht hj (show T - 1 < T by omega) with h | h
      · exact ⟨_, h, Or.inr rfl⟩
      · exact ⟨_, h, Or.inl rfl⟩
  have move : ∀ {a b : Vx}, Adj (Z ++ frame T o B J W) a b → Adj (Z' ++ frame T o B J W) (φ a) (φ b) := by
    intro a b h
    rcases h with h | h
    · exact Or.inl (hp.mem_iff.1 (List.mem_map.2 ⟨_, h, rfl⟩))
    · exact Or.inr (hp.mem_iff.1 (List.mem_map.2 ⟨_, h, rfl⟩))
  have dist : ∀ {j s s' : Nat}, j < J → s ≤ T → s' ≤ T → pos T t j s ≠ pos T t j s' → φ (pos T t j s) ≠ φ (pos T t j s') :=
    fun hj hs hs' h h' => h (hφ _ _ (vert hj hs) (vert hj hs') h')
  have far : ∀ {j s : Nat}, s + 2 ≤ T → pos T t j s ≠ pos T t j (s + 2) := by
    intro j s hs h
    have h1 := pos_inner (T := T) (t := t) (j := j) (s := s + 1) (by omega) (by omega)
    by_cases h0 : s = 0
    · subst h0; rw [pos_zero] at h
      have := (pos_hub h.symm).2; omega
    · rw [pos_inner (by omega) (by omega)] at h
      have := (pos_lk h.symm).2.2.1; omega
  -- marked vertices go to marked vertices with the same place and distance
  have marked : ∀ {j s : Nat}, j < J → 0 < s → s < T → (o s).2 = true → ∃ t₁ ∈ W, φ (pos T t j s) = pos T t₁ j s := by
    intro j s hj h0 hs hms
    have v := vert hj (Nat.le_of_lt hs)
    rw [pos_inner h0 hs] at v
    have c1 := count_move hφ hp v v
    have c2 : (Z ++ frame T o B J W).count (Vx.lk t j s, Vx.lk t j s) = mark T B j s := by
      obtain ⟨t', _, j', _, s', _, _, h1, h2⟩ := many_loops (T := T) (o := o) (J := J) hn hZ hB (v := .lk t j s) (by
        rw [List.count_append, count_mark hn ht hj h0 hs hms]; unfold mark; omega)
      simp only [Vx.lk.injEq] at h1
      rw [h2, h1.2.1, h1.2.2]
    obtain ⟨t₁, ht₁, j₁, _, s₁, _, hs₁, h1, h2⟩ := many_loops (T := T) (o := o) (J := J) hn hZ' hB' (v := φ (.lk t j s)) (by
      rw [c1, c2]; unfold mark; omega)
    rw [c1, c2] at h2
    obtain ⟨rfl, rfl⟩ := mark_inj hs hs₁ h2
    exact ⟨t₁, ht₁, by rw [pos_inner h0 hs, pos_inner h0 hs, h1]⟩
  -- both marked vertices go to the same link
  have start : ∀ {j : Nat}, j < J → ∃ t₁ ∈ W, φ (pos T t j c) = pos T t₁ j c ∧ φ (pos T t j (c + 1)) = pos T t₁ j (c + 1) := by
    intro j hj
    obtain ⟨t₁, ht₁, h1⟩ := marked hj hc (show c < T by omega) hm
    obtain ⟨t₂, _, h2⟩ := marked hj (show 0 < c + 1 by omega) hcT hm'
    refine ⟨t₁, ht₁, h1, ?_⟩
    have a1 := move (adj_link (Z := Z) (o := o) (B := B) ht hj (show c < T by omega))
    have d := dist hj (show c + 1 ≤ T by omega) (show c ≤ T by omega) (Ne.symm (pos_ne (by omega)))
    rw [h1, h2, pos_inner (s := c) hc (by omega)] at a1 d
    rcases adj_inner hZ' a1 d with h | h
    · rw [h2, h]
    · rw [pos_inner (by omega) hcT] at h
      have := pos_lk h.2.symm; omega
  -- along the link in both directions
  have up : ∀ {j : Nat} {t₁ : Tuple}, j < J → φ (pos T t j c) = pos T t₁ j c → φ (pos T t j (c + 1)) = pos T t₁ j (c + 1) →
      ∀ i, c + 1 + i ≤ T → φ (pos T t j (c + i)) = pos T t₁ j (c + i) ∧ φ (pos T t j (c + 1 + i)) = pos T t₁ j (c + 1 + i) := by
    intro j t₁ hj h1 h2 i
    induction i with
    | zero => intro _; exact ⟨h1, h2⟩
    | succ i ih =>
      intro hi
      obtain ⟨h3, h4⟩ := ih (by omega)
      have e1 : c + (i + 1) = c + 1 + i := by omega
      have e2 : c + 1 + (i + 1) = c + 1 + i + 1 := by omega
      refine ⟨by rw [e1]; exact h4, ?_⟩
      have a1 := move (adj_link (Z := Z) (o := o) (B := B) ht hj (show c + 1 + i < T by omega))
      have d := dist hj (show c + 1 + i + 1 ≤ T by omega) (show c + 1 + i ≤ T by omega) (Ne.symm (pos_ne (by omega)))
      have d2 := dist hj (show c + 1 + i + 1 ≤ T by omega) (show c + i ≤ T by omega) (by
        have := far (j := j) (s := c + i) (by omega)
        rw [show c + i + 2 = c + 1 + i + 1 by omega] at this; exact Ne.symm this)
      rw [h4] at a1 d
      rw [h3] at d2
      rw [pos_inner (t := t₁) (s := c + 1 + i) (by omega) (by omega)] at a1 d
      rw [e2]
      rcases adj_inner hZ' a1 d with h | h
      · exact h
      · rw [show c + 1 + i - 1 = c + i by omega] at h
        exact absurd h.2 d2
  have down : ∀ {j : Nat} {t₁ : Tuple}, j < J → φ (pos T t j c) = pos T t₁ j c → φ (pos T t j (c + 1)) = pos T t₁ j (c + 1) →
      ∀ i, i ≤ c → φ (pos T t j (c - i)) = pos T t₁ j (c - i) ∧ φ (pos T t j (c - i + 1)) = pos T t₁ j (c - i + 1) := by
    intro j t₁ hj h1 h2 i
    induction i with
    | zero => intro _; exact ⟨h1, h2⟩
    | succ i ih =>
      intro hi
      obtain ⟨h3, h4⟩ := ih (by omega)
      have e1 : c - (i + 1) + 1 = c - i := by omega
      refine ⟨?_, by rw [e1]; exact h3⟩
      have a1 := move (adj_link (Z := Z) (o := o) (B := B) ht hj (show c - (i + 1) < T by omega))
      have d := dist hj (show c - (i + 1) ≤ T by omega) (show c - (i + 1) + 1 ≤ T by omega) (pos_ne (by omega))
      have d2 := dist hj (show c - (i + 1) ≤ T by omega) (show c - i + 1 ≤ T by omega) (by
        have := far (j := j) (s := c - (i + 1)) (by omega)
        rw [show c - (i + 1) + 2 = c - i + 1 by omega] at this; exact this)
      rw [e1, h3] at a1 d
      rw [h4] at d2
      rw [pos_inner (t := t₁) (s := c - i) (by omega) (by omega)] at a1 d
      rcases adj_inner hZ' (Or.symm a1) d with h | h
      · exact absurd h d2
      · rw [h.2, show c - i - 1 = c - (i + 1) by omega]
  have hub : ∀ {j : Nat} {t₁ : Tuple}, j < J → φ (pos T t j c) = pos T t₁ j c → φ (pos T t j (c + 1)) = pos T t₁ j (c + 1) →
      φ (.hub t) = .hub t₁ := by
    intro j t₁ hj h1 h2
    have := (down hj h1 h2 c (Nat.le_refl c)).1
    rwa [Nat.sub_self, pos_zero, pos_zero] at this
  by_cases hJ : 0 < J
  · obtain ⟨t', ht', h1, h2⟩ := start hJ
    have hh := hub hJ h1 h2
    refine ⟨t', ht', fun j hj => ?_⟩
    obtain ⟨t₁, _, h3, h4⟩ := start hj
    have h5 := hub hj h3 h4
    rw [hh] at h5; simp only [Vx.hub.injEq] at h5; subst h5
    have := (up hj h3 h4 (T - (c + 1)) (by omega)).2
    rw [show c + 1 + (T - (c + 1)) = T by omega, pos_end (by omega), pos_end (by omega)] at this
    exact this
  · exact ⟨t, ht, fun j hj => absurd hj (by omega)⟩

end Sched.Mirror
