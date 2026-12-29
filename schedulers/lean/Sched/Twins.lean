/-
  Sched/Twins.lean -- cells with contents, and a match of `L` in the graph of the mirror.

  `X`: cell `i` carries the graph `k i`, and the frame is attached to the points of the cells.
  `Safe`: copies of `L` do not use the frame.  Then `step_cell` shows that a match of `L` covers the content of one cell.
-/
import Sched.Cells
namespace Sched.Mirror

/-! ### blocks -/

theorem flatMap_perm {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => List.Perm.refl _
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a List.mem_cons_self).append (flatMap_perm fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- changing one block -/
theorem flatMap_update {α β : Type} {f f' : α → List β} {a₀ : α} : ∀ {l : List α}, l.Nodup → a₀ ∈ l → (∀ a ∈ l, a ≠ a₀ → f a = f' a) →
    ∃ D, (l.flatMap f).Perm (D ++ f a₀) ∧ (l.flatMap f').Perm (D ++ f' a₀)
  | [], _, h, _ => absurd h List.not_mem_nil
  | a :: l, hn, h, he => by
    classical
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases ha : a = a₀
    · subst ha
      have : l.flatMap f = l.flatMap f' := by
        rw [List.flatMap_def, List.flatMap_def]; congr 1
        exact List.map_congr_left fun b hb => he b (List.mem_cons_of_mem _ hb) (fun h' => h1 (h' ▸ hb))
      exact ⟨l.flatMap f, List.perm_append_comm, by rw [this]; exact List.perm_append_comm⟩
    · obtain ⟨D, h3, h4⟩ := flatMap_update h2 ((List.mem_cons.1 h).resolve_left (fun h' => ha h'.symm))
        (fun b hb => he b (List.mem_cons_of_mem _ hb))
      refine ⟨f a ++ D, ?_, ?_⟩
      · rw [List.append_assoc]; exact (List.Perm.refl _).append h3
      · rw [he a List.mem_cons_self ha, List.append_assoc]; exact (List.Perm.refl _).append h4

/-! ### cells with contents -/

/-- the graph `G` in cell `i` -/
def cell (i : Nat) (G : Graph) : GV := G.map fun e => (.pt i e.1, .pt i e.2)

theorem cell_perm {i : Nat} {G H : Graph} (h : G.Perm H) : (cell i G).Perm (cell i H) := h.map _

theorem count_cell (i : Nat) (G : Graph) (x y : Nat) : (cell i G).count (.pt i x, .pt i y) = G.count (x, y) :=
  count_map_inj (f := fun e : Edge => ((.pt i e.1, .pt i e.2) : Vx × Vx)) (P := fun _ => True) (a := (x, y))
    (fun a b _ _ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Vx.pt.injEq, true_and] at h1 h2
      exact Prod.ext h1 h2) trivial (fun _ _ => trivial)

theorem frame_no_pts {T : Nat} (_ : 2 ≤ T) {o : Nat → Bool × Bool} {B J : Nat} {W : List Tuple} {p q : Nat × Nat} :
    (ptOf p, ptOf q) ∉ frame T o B J W := by
  intro h
  obtain ⟨t, _, j, _, s, hs, h⟩ := mem_frame.1 h
  have key : ∀ p : Nat × Nat, pos T t j s ≠ ptOf p := by
    intro p h
    by_cases h0 : s = 0
    · subst h0; rw [pos_zero] at h; simp [ptOf] at h
    · rw [pos_inner (by omega) hs] at h; simp [ptOf] at h
  rcases mem_seg h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact key _ (congrArg Prod.fst h).symm
  · exact key _ (congrArg Prod.snd h).symm
  · exact key _ (congrArg Prod.fst h).symm

/-- copies of `L` do not use the frame -/
def Safe (L : Graph) (T : Nat) (o : Nat → Bool × Bool) (B J : Nat) (W : List Tuple) : Prop :=
  ∀ (Z : GV) (m : Nat → Vx), Pts Z → (∀ x y, V L x → V L y → m x = m y → x = y) →
    (∀ e ∈ L, L.count e ≤ (Z ++ frame T o B J W).count (m e.1, m e.2)) → ∀ x, V L x → ∃ p, m x = ptOf p

namespace Cells
variable (c : Cells)

def Z (k : Nat → Graph) : GV := (List.range c.M).flatMap fun i => cell i (k i)

theorem mem_Z {k : Nat → Graph} {e : Vx × Vx} : e ∈ c.Z k ↔ ∃ i, i < c.M ∧ ∃ d ∈ k i, e = (.pt i d.1, .pt i d.2) := by
  constructor
  · intro h
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact ⟨i, List.mem_range.1 hi, d, hd, rfl⟩
  · rintro ⟨i, hi, d, hd, rfl⟩
    exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨d, hd, rfl⟩⟩

theorem pts_Z (k : Nat → Graph) : Pts (c.Z k) := by
  intro e he
  obtain ⟨i, _, d, _, rfl⟩ := c.mem_Z.1 he
  exact ⟨(i, d.1), (i, d.2), rfl⟩

theorem count_Z {k : Nat → Graph} {i : Nat} (hi : i < c.M) (x y : Nat) : (c.Z k).count (.pt i x, .pt i y) = (k i).count (x, y) := by
  rw [Z, count_flatMap_unique List.nodup_range (List.mem_range.2 hi), count_cell]
  intro a _ hne h
  obtain ⟨d, _, h⟩ := List.mem_map.1 h
  have := congrArg Prod.fst h
  simp only [Vx.pt.injEq] at this
  exact hne this.1

theorem loops_Z {k : Nat → Graph} (hk : ∀ i, i < c.M → (k i).length = c.n) (v : Vx) : (c.Z k).count (v, v) < c.n + 1 := by
  by_cases h : (v, v) ∈ c.Z k
  · obtain ⟨i, hi, d, _, h1⟩ := c.mem_Z.1 h
    have h2 := congrArg Prod.fst h1
    simp only at h2
    rw [h2, c.count_Z hi, ← hk i hi]
    exact Nat.lt_succ_of_le List.count_le_length
  · rw [List.count_eq_zero.2 h]; omega

/-- moving the points moves the contents -/
theorem Z_move {k k' : Nat → Graph} {π g : Nat → Nat} (hπ : PermOn c.M π) (h : ∀ i, i < c.M → ((k i).map (ren g)).Perm (k' (π i))) :
    ((c.Z k).map (mv (ext (hp π g)))).Perm (c.Z k') := by
  have h1 : (c.Z k).map (mv (ext (hp π g))) = (List.range c.M).flatMap fun i => cell (π i) ((k i).map (ren g)) := by
    rw [Z, List.map_flatMap, List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [cell, List.map_map]
    rfl
  have h2 : ((List.range c.M).flatMap fun i => cell (π i) (k' (π i))) = ((List.range c.M).map π).flatMap fun i => cell i (k' i) := by
    rw [List.flatMap_map]
  rw [h1]
  refine (flatMap_perm fun i hi => cell_perm (h i (List.mem_range.1 hi))).trans ?_
  rw [h2]
  exact (nodup_map_perm List.nodup_range (fun a ha b hb => hπ.2 a b (List.mem_range.1 ha) (List.mem_range.1 hb))
    (fun a ha => List.mem_range.2 (hπ.1 a (List.mem_range.1 ha)))).flatMap_right _

/-- cells with the contents `k`, and the frame -/
def X (T : Nat) (o : Nat → Bool × Bool) (W : List Tuple) (k : Nat → Graph) : GV := c.Z k ++ frame T o (c.n + 1) c.om.length W

variable {c} {T : Nat} {o : Nat → Bool × Bool} {W : List Tuple}

theorem count_X (hT : 2 ≤ T) {k : Nat → Graph} {i : Nat} (hi : i < c.M) (x y : Nat) : (c.X T o W k).count (.pt i x, .pt i y) = (k i).count (x, y) := by
  have h0 : (frame T o (c.n + 1) c.om.length W).count (.pt i x, .pt i y) = 0 :=
    List.count_eq_zero.2 (frame_no_pts hT (p := (i, x)) (q := (i, y)))
  rw [X, List.count_append, c.count_Z hi, h0]; rfl

theorem mem_X_pts (hT : 2 ≤ T) {k : Nat → Graph} {p q : Nat × Nat} (h : (ptOf p, ptOf q) ∈ c.X T o W k) :
    ∃ i, i < c.M ∧ p.1 = i ∧ q.1 = i ∧ (p.2, q.2) ∈ k i := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, hi, d, hd, h⟩ := c.mem_Z.1 h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [ptOf, Vx.pt.injEq] at h1 h2
    refine ⟨i, hi, h1.1, h2.1, ?_⟩
    rw [h1.2, h2.2]; exact hd
  · exact absurd h (frame_no_pts hT)

/-- a match lies in one cell -/
theorem step_cell (hT : 2 ≤ T) {L R : Graph} (hc : Conn L) (hne : L ≠ []) (hlen : L.length = c.n) (hvs : ∀ x, x ∈ c.vs ↔ V L x)
    (safe : Safe L T o (c.n + 1) c.om.length W) {k : Nat → Graph} (hk : ∀ i, i < c.M → On c.vs c.n (k i)) {H C : Graph} {m : Nat → Nat}
    (h : StepAt ⟨L, R⟩ (cg (c.X T o W k)) H C m) :
    ∃ i₀ g, i₀ < c.M ∧ c.PV g ∧ (∀ x, V L x → m x = code (.pt i₀ (g x))) ∧ (L.map (ren g)).Perm (k i₀) := by
  classical
  have im : InjOn m (V L) := fun a b ha hb => h.inj a b (Or.inl ha) (Or.inl hb)
  have hmem : ∀ e ∈ L, ren m e ∈ cg (c.X T o W k) := fun e he =>
    h.src.mem_iff.2 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨e, he, rfl⟩)))
  -- names of the vertices
  have hn : ∀ x, V L x → code (dec (m x)) = m x := by
    rintro x ⟨e, he, hx⟩
    obtain ⟨d, _, hd⟩ := List.mem_map.1 (hmem e he)
    rcases hx with rfl | rfl
    · have := congrArg Prod.fst hd; simp only [ren] at this; rw [← this, dec_code]
    · have := congrArg Prod.snd hd; simp only [ren] at this; rw [← this, dec_code]
  have hcount : ∀ e ∈ L, L.count e ≤ (c.X T o W k).count (dec (m e.1), dec (m e.2)) := by
    intro e he
    rw [← count_cg, hn _ (V_fst he), hn _ (V_snd he), h.src.count_eq, List.count_append]
    have := count_map_ren im e ⟨V_fst he, V_snd he⟩ L (fun _ hv => hv)
    simp only [ren] at this
    show L.count e ≤ C.count (m e.1, m e.2) + (L.map (ren m)).count (m e.1, m e.2)
    omega
  have hpt := safe (c.Z k) (fun x => dec (m x)) (c.pts_Z k) (fun x y hx hy hxy => im x y hx hy (by
    have := congrArg code hxy; rwa [hn x hx, hn y hy] at this)) hcount
  let q : Nat → Nat × Nat := fun x => if hx : V L x then Classical.choose (hpt x hx) else (0, 0)
  have hq : ∀ x, V L x → dec (m x) = ptOf (q x) := by
    intro x hx; simp only [q, hx, dite_true]; exact Classical.choose_spec (hpt x hx)
  have hedge : ∀ e ∈ L, ∃ i, i < c.M ∧ (q e.1).1 = i ∧ (q e.2).1 = i ∧ ((q e.1).2, (q e.2).2) ∈ k i := by
    intro e he
    have h1 := hcount e he
    rw [hq _ (V_fst he), hq _ (V_snd he)] at h1
    have h2 : 0 < L.count e := List.count_pos_iff.2 he
    have h3 : 0 < (c.X T o W k).count (ptOf (q e.1), ptOf (q e.2)) := Nat.lt_of_lt_of_le h2 h1
    exact mem_X_pts hT (List.count_pos_iff.1 h3)
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil L hne
  obtain ⟨i₀, hi₀, h1, _, _⟩ := hedge e₀ he₀
  have hall : ∀ x, V L x → (q x).1 = i₀ := hc (fun x => (q x).1 = i₀) (fun e he => by
    obtain ⟨i, _, h2, h3, _⟩ := hedge e he; rw [h2, h3]) ⟨e₀.1, V_fst he₀, h1⟩
  have hmx : ∀ x, V L x → m x = code (.pt i₀ (q x).2) := by
    intro x hx
    rw [← hn x hx, hq x hx, ← hall x hx]; rfl
  refine ⟨i₀, fun x => (q x).2, hi₀, ⟨?_, ?_⟩, hmx, ?_⟩
  · intro x hx
    obtain ⟨e, he, hx'⟩ := (hvs x).1 hx
    obtain ⟨i, hi, _, _, h4⟩ := hedge e he
    rcases hx' with rfl | rfl
    · exact ((hk i hi).2 _ h4).1
    · exact ((hk i hi).2 _ h4).2
  · intro x hx y hy hxy
    refine im x y ((hvs x).1 hx) ((hvs y).1 hy) ?_
    rw [hmx x ((hvs x).1 hx), hmx y ((hvs y).1 hy)]
    simp only at hxy; rw [hxy]
  · have ig : InjOn (fun x => (q x).2) (V L) := by
      intro x y hx hy hxy
      refine im x y hx hy ?_
      rw [hmx x hx, hmx y hy]; simp only at hxy; rw [hxy]
    apply perm_of_count_le
    · intro d
      by_cases hd : d ∈ L.map (ren fun x => (q x).2)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
        rw [count_map_ren ig e ⟨V_fst he, V_snd he⟩ L (fun _ hv => hv)]
        have h1 := hcount e he
        rw [hq _ (V_fst he), hq _ (V_snd he)] at h1
        have h2 : (ptOf (q e.1), ptOf (q e.2)) = ((.pt i₀ (q e.1).2, .pt i₀ (q e.2).2) : Vx × Vx) := by
          rw [← hall _ (V_fst he)]
          simp only [ptOf]
          rw [hall _ (V_fst he), hall _ (V_snd he)]
        rw [h2, count_X hT hi₀] at h1
        exact h1
      · rw [List.count_eq_zero.2 hd]; exact Nat.zero_le _
    · rw [List.length_map, hlen, (hk i₀ hi₀).1]; exact Nat.le_refl _

end Cells
end Sched.Mirror
