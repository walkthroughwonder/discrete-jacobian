/-
  Sched/Mirror.lean -- if copies of the left-hand side do not use the frame, the rule has no reversible scheduler.

  The cells carry all graphs with `|L|` edges on the vertices of `L`, among them `L` in cell 0 and `R` in cell 1.
  Exchanging the contents of these two cells gives a second graph.  Both graphs have the same successors, up to
  isomorphism only one, and they are not isomorphic, because the frame keeps the sign.
-/
import Sched.Twins
namespace Sched.Mirror
namespace Cells
variable {c : Cells} {T : Nat} {o : Nat → Bool × Bool} {W : List Tuple}

/-- the contents after the step: `R` in cells 0 and 1 -/
def after (c : Cells) (i : Nat) : Graph := if i = 0 ∨ i = 1 then c.P 1 else c.P i

theorem on_after {i : Nat} (hi : i < c.M) : On c.vs c.n (c.after i) := by
  unfold after; split
  · exact c.on 1 (by have := c.two; omega)
  · exact c.on i hi

/-- vertices of the graphs built here -/
def Good (c : Cells) (W : List Tuple) : Vx → Prop
  | .pt i x => (i, x) ∈ c.om
  | .hub t => t ∈ W
  | .lk t _ _ => t ∈ W

theorem good_of_vert (hW : ∀ t, t ∈ W ↔ ∃ π g, c.K π g ∧ t = c.om.map (hp π g)) {k : Nat → Graph} (hk : ∀ i, i < c.M → On c.vs c.n (k i))
    {v : Vx} (h : VV (c.X T o W k) v) : c.Good W v := by
  have hpos : ∀ {t : Tuple} {j s : Nat}, t ∈ W → j < c.om.length → c.Good W (pos T t j s) := by
    intro t j s ht hj
    unfold pos; split
    · exact ht
    · split
      · obtain ⟨π, g, hK, rfl⟩ := (hW t).1 ht
        have h1 : (c.om.map (hp π g)).getD j (0, 0) = hp π g (c.om[j]) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
        rw [h1]
        have h2 := c.mem_om.1 (List.getElem_mem hj)
        exact c.mem_om.2 ⟨hK.1.1 _ h2.1, hK.2.1.1 _ h2.2⟩
      · exact ht
  obtain ⟨e, he, hv⟩ := h
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, hi, d, hd, rfl⟩ := c.mem_Z.1 he
    have := (hk i hi).2 d hd
    rcases hv with rfl | rfl
    · exact c.mem_om.2 ⟨hi, this.1⟩
    · exact c.mem_om.2 ⟨hi, this.2⟩
  · obtain ⟨t, ht, j, hj, s, _, h⟩ := mem_frame.1 he
    rcases mem_seg h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> rcases hv with rfl | rfl <;>
      first | exact hpos (s := s) ht hj | exact hpos (s := s + 1) ht hj

theorem ext_inj (hW : ∀ t, t ∈ W ↔ ∃ π g, c.K π g ∧ t = c.om.map (hp π g)) {π g : Nat → Nat} (hK : c.K π g) {a b : Vx}
    (ha : c.Good W a) (hb : c.Good W b) (h : ext (hp π g) a = ext (hp π g) b) : a = b := by
  have hin : ∀ t ∈ W, ∀ p ∈ t, p ∈ c.om := by
    intro t ht p hp'
    obtain ⟨ρ, k, hk, rfl⟩ := (hW t).1 ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
    exact c.mem_om.2 ⟨hk.1.1 _ (c.mem_om.1 hq).1, hk.2.1.1 _ (c.mem_om.1 hq).2⟩
  have tup : ∀ {t t' : Tuple}, t ∈ W → t' ∈ W → t.map (hp π g) = t'.map (hp π g) → t = t' := fun ht ht' h =>
    map_inj_on (fun a ha b hb => c.hp_inj hK (hin _ ht a ha) (hin _ ht' b hb)) h
  cases a with
  | pt i x =>
    cases b with
    | pt i' x' =>
      have := c.hp_inj hK ha hb (ptOf_inj h)
      simp only [Prod.mk.injEq] at this; rw [this.1, this.2]
    | hub t' => simp [ext, ptOf] at h
    | lk t' j' s' => simp [ext, ptOf] at h
  | hub t =>
    cases b with
    | pt i' x' => simp [ext, ptOf] at h
    | hub t' => simp only [ext, Vx.hub.injEq] at h; rw [tup ha hb h]
    | lk t' j' s' => simp [ext] at h
  | lk t j s =>
    cases b with
    | pt i' x' => simp [ext, ptOf] at h
    | hub t' => simp [ext] at h
    | lk t' j' s' => simp only [ext, Vx.lk.injEq] at h; rw [tup ha hb h.1, h.2.1, h.2.2]

/-- **One successor.**  `τ` is the identity or the exchange of cells 0 and 1. -/
theorem one_successor (hT : 2 ≤ T) {L R : Graph} (hc : Conn L) (hne : L ≠ []) (hlen : L.length = c.n) (hvs : ∀ x, x ∈ c.vs ↔ V L x)
    (hVR : ∀ x, V R x → V L x) (safe : Safe L T o (c.n + 1) c.om.length W) (hP0 : c.P 0 = L) (hn : W.Nodup)
    (hW : ∀ t, t ∈ W ↔ ∃ π g, c.K π g ∧ t = c.om.map (hp π g)) {τ : Nat → Nat} (hτ : PermOn c.M τ) (hττ : ∀ i, τ (τ i) = i)
    (h1 : ∀ i, i < c.M → i ≠ τ 0 → c.after i = c.P (τ i)) (h2 : c.after (τ 0) = R) {H : Graph}
    (h : Step ⟨L, R⟩ (cg (c.X T o W fun i => c.P (τ i))) H) : Iso (cg (c.X T o W c.after)) H := by
  classical
  obtain ⟨C, m, h⟩ := h
  have hk : ∀ i, i < c.M → On c.vs c.n (c.P (τ i)) := fun i hi => c.on _ (hτ.1 i hi)
  obtain ⟨i₀, g, hi₀, hg, hm, hpL⟩ := step_cell hT hc hne hlen hvs safe hk h
  have h0 : 0 < c.M := by have := c.two; omega
  have hact : c.act g 0 = τ i₀ := c.act_eq hg h0 (hτ.1 i₀ hi₀) (by rw [hP0]; exact hpL)
  -- the element of `K` that carries the step in cell `τ 0` to this step
  have hK : c.K (fun i => τ (c.act g (τ i))) g := by
    refine ⟨hτ.comp ((c.act_perm hg).comp hτ), hg, ?_⟩
    rw [par_comp hτ ((c.act_perm hg).comp hτ), par_comp (c.act_perm hg) hτ]
    cases par c.M τ <;> cases par c.M (c.act g) <;> rfl
  let k' : Nat → Graph := fun i => if i = i₀ then R.map (ren g) else c.P (τ i)
  obtain ⟨D, hD, hD'⟩ := flatMap_update (f := fun i => cell i (c.P (τ i))) (f' := fun i => cell i (k' i)) (a₀ := i₀)
    (l := List.range c.M) List.nodup_range (List.mem_range.2 hi₀) (fun i _ hne => by simp only [k', hne, ite_false])
  have hcell : ∀ G : Graph, (∀ x, V G x → V L x) → cg (cell i₀ (G.map (ren g))) = G.map (ren m) := by
    intro G hG
    simp only [cg, cell, List.map_map]
    apply List.map_congr_left
    intro e he
    simp only [Function.comp, ren]
    rw [hm _ (hG _ (V_fst he)), hm _ (hG _ (V_snd he))]
  have swap : ∀ A B F : GV, (cg (A ++ B ++ F)).Perm (cg (A ++ F) ++ cg B) := by
    intro A B F
    rw [← cg_append]
    apply cg_perm
    rw [List.append_assoc, List.append_assoc]
    exact (List.Perm.refl _).append List.perm_append_comm
  -- the rest of the graph
  have hC : C.Perm (cg (D ++ frame T o (c.n + 1) c.om.length W)) := by
    have e1 : (cg (c.X T o W fun i => c.P (τ i))).Perm (cg (D ++ frame T o (c.n + 1) c.om.length W) ++ L.map (ren m)) := by
      refine (cg_perm (hD.append (List.Perm.refl _))).trans ((swap _ _ _).trans ?_)
      refine (List.Perm.refl _).append ?_
      rw [← hcell L (fun _ h => h)]
      exact cg_perm (cell_perm hpL.symm)
    exact (List.perm_append_right_iff _).1 (h.src.symm.trans e1)
  have hH : (cg (c.X T o W k')).Perm H := by
    refine (cg_perm (hD'.append (List.Perm.refl _))).trans ((swap _ _ _).trans ?_)
    refine List.Perm.trans ?_ h.tgt.symm
    refine hC.symm.append ?_
    simp only [k', ite_true]
    rw [hcell R hVR]
  refine (iso_of_move (f := ext (hp (fun i => τ (c.act g (τ i))) g)) ?_ ?_).trans (Iso.of_perm hH)
  · intro a b ha hb hab
    exact ext_inj hW hK (good_of_vert hW (fun i hi => on_after hi) ha) (good_of_vert hW (fun i hi => on_after hi) hb) hab
  · rw [X, List.map_append]
    refine List.Perm.append (c.Z_move hK.1 ?_) (frame_ext ?_ (c.tuples_perm hn hW hK))
    · intro i hi
      by_cases hi0 : i = τ 0
      · have : τ (c.act g (τ i)) = i₀ := by rw [hi0, hττ, hact, hττ]
        simp only [k', this, ite_true]
        rw [hi0, h2]
      · have hne : τ (c.act g (τ i)) ≠ i₀ := by
          intro he
          have h3 : τ (c.act g (τ (τ 0))) = i₀ := by rw [hττ, hact, hττ]
          exact hi0 (hK.1.2 i (τ 0) hi (hτ.1 0 h0) (he.trans h3.symm))
        simp only [k', hne, ite_false, hττ]
        rw [h1 i hi hi0]
        exact (c.act_spec hg (hτ.1 i hi)).2
    · intro t ht
      obtain ⟨π, k, _, rfl⟩ := (hW t).1 ht
      rw [List.length_map]

/-- **Two different graphs.** -/
theorem not_iso {d : Nat} (hd : 0 < d) (hdT : d + 1 < T) (hm : (o d).2 = true) (hm' : (o (d + 1)).2 = true) (hn : W.Nodup) (hW : ∀ t, t ∈ W ↔ ∃ π g, c.K π g ∧ t = c.om.map (hp π g)) :
    ¬ Iso (cg (c.X T o W c.P)) (cg (c.X T o W fun i => c.P (ex01 i))) := by
  intro hi
  obtain ⟨φ, hφ, hp'⟩ := move_of_iso hi
  have hom : c.om ∈ W := (hW _).2 ⟨_, _, K.id c, by
    rw [show hp (fun i => i) (fun x => x) = id from rfl, List.map_id]⟩
  have hex := ex_perm c.two
  obtain ⟨t', ht', h1⟩ := frame_rigid hn hd hdT hm hm' (c.pts_Z _) (c.pts_Z _) (c.loops_Z fun i hi => (c.on i hi).1)
    (c.loops_Z fun i hi => (c.on _ (hex.1 i hi)).1) hφ hp' hom
  obtain ⟨π, g, hK, rfl⟩ := (hW t').1 ht'
  have h2 : ∀ p ∈ c.om, φ (ptOf p) = ptOf (hp π g p) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    have := h1 j hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at this
    exact this
  have h3 : ∀ i, i < c.M → c.act g i = ex01 (π i) := by
    intro i hi
    have hi' := hex.1 _ (hK.1.1 i hi)
    refine c.act_eq hK.2.1 hi hi' ?_
    have ig : InjOn g (V (c.P i)) := fun x y hx hy h => hK.2.1.2 x (c.mem_vs (c.on i hi) x hx) y (c.mem_vs (c.on i hi) y hy) h
    apply perm_of_count_le
    · intro d
      by_cases hd : d ∈ (c.P i).map (ren g)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
        rw [count_map_ren ig e ⟨V_fst he, V_snd he⟩ _ (fun _ hv => hv)]
        have hvs := (c.on i hi).2 e he
        have hmem : ((.pt i e.1, .pt i e.2) : Vx × Vx) ∈ c.X T o W c.P := List.mem_append.2 (Or.inl (c.mem_Z.2 ⟨i, hi, e, he, rfl⟩))
        have h4 := count_move hφ hp' (a := .pt i e.1) (b := .pt i e.2) ⟨_, hmem, Or.inl rfl⟩ ⟨_, hmem, Or.inr rfl⟩
        have h5 := h2 (i, e.1) (c.mem_om.2 ⟨hi, hvs.1⟩)
        have h6 := h2 (i, e.2) (c.mem_om.2 ⟨hi, hvs.2⟩)
        simp only [ptOf, hp] at h5 h6
        rw [h5, h6, count_X (by omega) hi, count_X (by omega) (hK.1.1 i hi)] at h4
        exact Nat.le_of_eq h4.symm
      · rw [List.count_eq_zero.2 hd]; exact Nat.zero_le _
    · rw [List.length_map, (c.on i hi).1, (c.on _ hi').1]; exact Nat.le_refl _
  have h4 := hK.2.2
  rw [par_congr h3, par_comp hex hK.1, par_swap c.two] at h4
  cases h5 : par c.M π <;> rw [h5] at h4 <;> exact absurd h4 (by decide)

end Cells

/-- **The mirror.**  Let `L` be connected, let `R` have as many edges as `L`, no other vertices, and let it differ from `L`.
    If copies of `L` never use the frame, the rule has no reversible scheduler.  Two consecutive vertices of the links must be
    marked, at the distances `d` and `d + 1` from the hub. -/
theorem mirror {L R : Graph} (hc : Conn L) (hne : L ≠ []) (hlen : R.length = L.length) (hVR : ∀ x, V R x → V L x)
    (hLR : ¬ L.Perm R) {T : Nat} {o : Nat → Bool × Bool} {d : Nat} (hd : 0 < d) (hdT : d + 1 < T) (hm : (o d).2 = true)
    (hm' : (o (d + 1)).2 = true) (safe : ∀ B J W, W.Nodup → Safe L T o B J W) :
    ¬ ∃ s : Scheduler ⟨L, R⟩, s.Reversible := by
  rintro ⟨s, hs⟩
  obtain ⟨c, hvs, hcn, hP0, hP1⟩ := exists_cells (vs := verts L) (n := L.length) (verts_nodup L)
    ⟨rfl, fun e he => ⟨mem_verts.2 (V_fst he), mem_verts.2 (V_snd he)⟩⟩
    ⟨hlen, fun e he => ⟨mem_verts.2 (hVR _ (V_fst he)), mem_verts.2 (hVR _ (V_snd he))⟩⟩ hLR
  have hvs' : ∀ x, x ∈ c.vs ↔ V L x := fun x => by rw [hvs]; exact mem_verts
  obtain ⟨W, hn, hW⟩ := c.exists_tuples
  have two := c.two
  have a0 : c.after 0 = R := by simp [Cells.after, hP1]
  have a1 : c.after 1 = R := by simp [Cells.after, hP1]
  have a2 : ∀ i, i ≠ 0 → i ≠ 1 → c.after i = c.P i := fun i h0 h1 => by simp [Cells.after, h0, h1]
  -- both graphs are active
  have active : ∀ {k : Nat → Graph} {i : Nat}, i < c.M → k i = L → Active ⟨L, R⟩ (cg (c.X T o W k)) := by
    intro k i hi hk
    obtain ⟨D, hD, _⟩ := flatMap_update (f := fun i => cell i (k i)) (f' := fun i => cell i (k i)) (a₀ := i)
      (l := List.range c.M) List.nodup_range (List.mem_range.2 hi) (fun _ _ _ => rfl)
    refine ⟨_, cg (D ++ frame T o (c.n + 1) c.om.length W), fun x => code (.pt i x), ?_, ?_, ?_, List.Perm.refl _⟩
    · intro x y _ _ h
      have := code_inj h
      simp only [Vx.pt.injEq, true_and] at this; exact this
    · intro x hx; exact absurd (hVR x hx.1) hx.2
    · have e : cg (cell i (k i)) = L.map (ren fun x => code (.pt i x)) := by
        rw [hk]; simp only [cg, cell, List.map_map]; rfl
      rw [← e, ← cg_append]
      apply cg_perm
      refine (hD.append (List.Perm.refl _)).trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact (List.Perm.refl _).append List.perm_append_comm
  have s1 : ∀ H, Step ⟨L, R⟩ (cg (c.X T o W c.P)) H → Iso (cg (c.X T o W c.after)) H := by
    intro H h
    refine Cells.one_successor (by omega) (τ := fun i => i) hc hne hcn.symm hvs' hVR (safe _ _ _ hn) hP0 hn hW ⟨fun _ h => h, fun _ _ _ _ h => h⟩
      (fun _ => rfl) (fun i _ hi0 => ?_) a0 h
    by_cases h1 : i = 1
    · subst h1; rw [a1, hP1]
    · exact a2 i hi0 h1
  have s2 : ∀ H, Step ⟨L, R⟩ (cg (c.X T o W fun i => c.P (ex01 i))) H → Iso (cg (c.X T o W c.after)) H := by
    intro H h
    refine Cells.one_successor (by omega) (τ := ex01) hc hne hcn.symm hvs' hVR (safe _ _ _ hn) hP0 hn hW (ex_perm two) ex_ex (fun i _ hi0 => ?_) a1 h
    have hi1 : i ≠ 1 := hi0
    by_cases h0 : i = 0
    · subst h0; rw [a0]; exact hP1.symm
    · rw [a2 i h0 hi1]; simp [ex01, h0, hi1]
  have hA : [cg (c.X T o W c.P), cg (c.X T o W fun i => c.P (ex01 i))].Pairwise (fun G H => ¬ Iso G H) := by
    simp [Cells.not_iso hd hdT hm hm' hn hW]
  have hle := reversible_le s hs (N := [cg (c.X T o W c.after)]) hA (by
      intro G hG
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl
      · exact active (i := 0) (by omega) hP0
      · exact active (k := fun i => c.P (ex01 i)) (i := 1) (by omega) hP0) (by
      intro G hG H h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      rcases hG with rfl | rfl
      · exact (s1 H h).symm
      · exact (s2 H h).symm)
  simp at hle

end Sched.Mirror
