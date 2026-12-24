/-
  Sched/Forget.lean -- forgetting a vertex, for left-hand sides with loops and other edges.

  If every variable of `L` lies on an edge that is not a loop (for example if `L` is connected and has at
  least two vertices), then a rule that forgets a vertex has no reversible scheduler (`forgetting_mixed`).
  Loops mark the vertices.  Their numbers vary in boxes, because a step may remove loops.
-/
import Sched.Marked
namespace Sched

/-- the edges that are not loops, and the loops -/
def nl (G : Graph) : Graph := G.filter (fun e => (e.1 == e.2) == false)
def lo (G : Graph) : Graph := G.filter (fun e => (e.1 == e.2) == true)

theorem nl_perm {G H : Graph} (h : G.Perm H) : (nl G).Perm (nl H) := h.filter _
theorem lo_perm {G H : Graph} (h : G.Perm H) : (lo G).Perm (lo H) := h.filter _
theorem nl_append {G H : Graph} : nl (G ++ H) = nl G ++ nl H := List.filter_append _ _
theorem lo_append {G H : Graph} : lo (G ++ H) = lo G ++ lo H := List.filter_append _ _

theorem nl_kind {G : Graph} : ∀ e ∈ nl G, (e.1 == e.2) = false := fun e he => by simpa using (List.mem_filter.1 he).2
theorem lo_kind {G : Graph} : ∀ e ∈ lo G, (e.1 == e.2) = true := fun e he => by simpa using (List.mem_filter.1 he).2

theorem nl_id {G : Graph} (h : ∀ e ∈ G, (e.1 == e.2) = false) : nl G = G := by
  apply List.filter_eq_self.2; intro e he; rw [h e he]; rfl
theorem lo_id {G : Graph} (h : ∀ e ∈ G, (e.1 == e.2) = true) : lo G = G := by
  apply List.filter_eq_self.2; intro e he; rw [h e he]; rfl
theorem nl_nil {G : Graph} (h : ∀ e ∈ G, (e.1 == e.2) = true) : nl G = [] := by
  apply List.filter_eq_nil_iff.2; intro e he; rw [h e he]; simp
theorem lo_nil {G : Graph} (h : ∀ e ∈ G, (e.1 == e.2) = false) : lo G = [] := by
  apply List.filter_eq_nil_iff.2; intro e he; rw [h e he]; simp

theorem nl_map {f : Nat → Nat} : ∀ {G : Graph}, InjOn f (V G) → nl (G.map (ren f)) = (nl G).map (ren f)
  | [], _ => rfl
  | e :: G, h => by
    have ih := nl_map (G := G) (fun x y hx hy => h x y (V_cons.2 (Or.inr hx)) (V_cons.2 (Or.inr hy)))
    have he : ((ren f e).1 == (ren f e).2) = (e.1 == e.2) := by
      have h1 := kind_map (b := (e.1 == e.2)) (G := [e]) (f := f)
        (fun x y hx hy => h x y (V_cons.2 (Or.inl (by rcases V_cons.1 hx with h2 | h2; exact h2; exact absurd h2 (V_nil x))))
          (V_cons.2 (Or.inl (by rcases V_cons.1 hy with h2 | h2; exact h2; exact absurd h2 (V_nil y)))))
        (by intro d hd; rw [List.mem_singleton.1 hd])
      exact h1 (ren f e) (by simp)
    simp only [nl] at ih ⊢
    rw [List.map_cons, List.filter_cons, List.filter_cons, he, ih]
    split <;> simp

theorem lo_nl (G : Graph) : G.Perm (lo G ++ nl G) := by
  have h1 := List.filter_append_perm (fun e : Edge => (e.1 == e.2) == true) G
  have h2 : G.filter (fun e => !((e.1 == e.2) == true)) = nl G := by
    apply List.filter_congr; intro e _; cases (e.1 == e.2) <;> rfl
  rw [h2] at h1
  exact h1.symm

/-! ### boxes of loop numbers -/

/-- the positions of the loops at the vertices below `p` -/
def diag (p : Nat) : List Edge := (List.range p).map (fun i => (i, i))

theorem mem_diag {p : Nat} {e : Edge} : e ∈ diag p ↔ e.1 = e.2 ∧ e.1 < p := by
  simp only [diag, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨rfl, hi⟩
  · rintro ⟨h1, h2⟩; exact ⟨e.1, h2, Prod.ext rfl h1⟩

theorem diag_nodup (p : Nat) : (diag p).Nodup := List.nodup_range.map _ (fun _ _ hab h => hab (congrArg Prod.fst h))
theorem diag_length (p : Nat) : (diag p).length = p := by rw [diag, List.length_map, List.length_range]

/-- `μ (i,i)` loops at each vertex `i < p` -/
def loops (p : Nat) (μ : Edge → Nat) : Graph := gr (diag p) μ

theorem loops_kind {p : Nat} {μ : Edge → Nat} : ∀ e ∈ loops p μ, (e.1 == e.2) = true := by
  intro e he; have := (mem_diag.1 (mem_gr he)).1; simp [this]

theorem loops_lt {p : Nat} {μ : Edge → Nat} {v : Nat} (h : V (loops p μ) v) : v < p := by
  obtain ⟨e, he, hv⟩ := h
  have := mem_diag.1 (mem_gr he)
  rcases hv with rfl | rfl
  · exact this.2
  · rw [← this.1]; exact this.2

theorem loops_count {p : Nat} {μ : Edge → Nat} {i : Nat} (h : i < p) : (loops p μ).count (i, i) = μ (i, i) :=
  count_gr (diag_nodup p) (mem_diag.2 ⟨rfl, h⟩)

/-- A graph that consists of loops at vertices below `p` is given by the numbers of its loops. -/
theorem loops_of {p : Nat} {C : Graph} (h1 : ∀ e ∈ C, (e.1 == e.2) = true) (h2 : ∀ v, V C v → v < p) :
    C.Perm (loops p (fun e => C.count e)) := by
  apply List.perm_iff_count.2
  intro e
  show C.count e = (gr (diag p) (fun e => C.count e)).count e
  by_cases he : e ∈ diag p
  · exact (count_gr (μ := fun e => C.count e) (diag_nodup p) he).symm
  · have h3 : e ∉ C := fun hC => he (mem_diag.2 ⟨by simpa using h1 e hC, h2 _ (V_fst hC)⟩)
    rw [List.count_eq_zero_of_not_mem h3, List.count_eq_zero_of_not_mem (fun h4 => he (mem_gr h4))]

/-- Loop numbers in disjoint ranges identify the vertices. -/
theorem boxes_iso {p W : Nat} (hW : 0 < W) {f g : Edge → Nat} (hf : ∀ e, f e < W) (hg : ∀ e, g e < W) {φ : Nat → Nat}
    (hφ : InjOn φ (V (loops p (rigid W f)))) (hp : ((loops p (rigid W f)).map (ren φ)).Perm (loops p (rigid W g))) :
    (∀ v, v < p → φ v = v) ∧ ∀ e ∈ diag p, f e = g e := by
  have hV' : ∀ v, v < p → V (loops p (rigid W f)) v := by
    intro v hv
    have h1 := loops_count (μ := rigid W f) hv
    have h2 : 0 < rigid W f (v,v) := by
      simp only [rigid, ite_true]
      have : 0 < (v+1) * W := Nat.mul_pos (Nat.succ_pos v) hW
      omega
    exact V_fst (List.count_pos_iff.1 (by omega : 0 < (loops p (rigid W f)).count (v,v)))
  have fix : ∀ v, v < p → φ v = v := by
    intro v hv
    have hw : φ v < p := loops_lt ((V_perm hp).1 (V_map.2 ⟨v, hV' v hv, rfl⟩))
    have h1 : (loops p (rigid W g)).count (φ v, φ v) = (loops p (rigid W f)).count (v,v) := by
      rw [← hp.count_eq]
      exact count_map_ren hφ (v,v) ⟨hV' v hv, hV' v hv⟩ _ (fun _ h => h)
    rw [loops_count hw, loops_count hv] at h1
    simp only [rigid, ite_true] at h1
    have a1 := hf (v,v)
    have a2 := hg (φ v, φ v)
    rcases Nat.lt_trichotomy (φ v) v with h2 | h2 | h2
    · have h3 : (φ v + 1 + 1) * W ≤ (v + 1) * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.succ_mul] at h3; omega
    · exact h2
    · have h3 : (v + 1 + 1) * W ≤ (φ v + 1) * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.succ_mul] at h3; omega
  refine ⟨fix, fun e he => ?_⟩
  rw [map_ren_id (fun v hv => fix v (loops_lt hv))] at hp
  have h1 := hp.count_eq e
  rw [loops, loops, count_gr (diag_nodup p) he, count_gr (diag_nodup p) he] at h1
  simp only [rigid] at h1; omega

/-- For large `W` the enlarged box is at most twice as large. -/
theorem exists_wide (l p : Nat) : ∃ W, l ≤ W ∧ 0 < W ∧ (W + l) ^ p ≤ 2 * W ^ p := by
  apply Classical.byContradiction
  intro hno
  have h : ∀ W, l ≤ W → 0 < W → 2 * W ^ p < (W + l) ^ p := by
    intro W h1 h2
    apply Nat.lt_of_not_le
    intro h3; exact hno ⟨W, h1, h2, h3⟩
  have key : ∀ k, 2 ^ k ≤ (k * l + (l + 1)) ^ p := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul, Nat.zero_add]; exact Nat.pow_pos (Nat.succ_pos l)
    | succ k ih =>
      have h1 := h (k * l + (l + 1)) (by omega) (by omega)
      have h2 : (k + 1) * l + (l + 1) = k * l + (l + 1) + l := by rw [Nat.succ_mul]; omega
      rw [h2, Nat.pow_succ]; omega
  obtain ⟨k, hk⟩ := exp_beats_poly (2 * l + 1) p
  have h1 := key k
  have h2 : (k * l + (l + 1)) ^ p ≤ (k * (2 * l + 1) + 1) ^ p := by
    apply Nat.pow_le_pow_left
    cases k with
    | zero => rw [Nat.zero_mul, Nat.zero_add, Nat.one_pow] at hk; exact absurd hk (by simp)
    | succ k =>
      have a1 : (k + 1) * (2 * l + 1) = (k + 1) * l + (k + 1) * l + (k + 1) := by
        rw [Nat.mul_succ, Nat.two_mul, Nat.mul_add]
      have a2 : l ≤ (k + 1) * l := Nat.le_mul_of_pos_left l (Nat.succ_pos k)
      omega
  omega

/-! ### the theorem -/

theorem forget_arith' (v : Nat) (hv : 1 ≤ v) (q : Nat) (hq : 2 * (v ^ v * 2 ^ v) + v < q) :
    2 * (v ^ v * (v + q) ^ (v - 1)) < q ^ v := by
  have h1 : v + q ≤ 2 * q := by omega
  have h2 : (v + q) ^ (v - 1) ≤ 2 ^ (v - 1) * q ^ (v - 1) := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 _
  have h3 : 2 ^ (v - 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 0 < q ^ (v - 1) := Nat.pow_pos (by omega)
  have h4 : q ^ v = q * q ^ (v - 1) := by
    have : q ^ v = q ^ ((v - 1) + 1) := by rw [Nat.sub_add_cancel hv]
    rw [this, Nat.pow_succ, Nat.mul_comm]
  calc 2 * (v ^ v * (v + q) ^ (v - 1)) ≤ 2 * (v ^ v * (2 ^ v * q ^ (v - 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans h2 (Nat.mul_le_mul_right _ h3)))
    _ = (2 * (v ^ v * 2 ^ v)) * q ^ (v - 1) := by simp only [Nat.mul_assoc]
    _ < q * q ^ (v - 1) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    _ = q ^ v := h4.symm

/-- **Forgetting.** If every variable of the left-hand side lies on an edge that is not a loop, and the rule
    forgets a vertex, then it has no reversible scheduler. -/
theorem forgetting_mixed {r : Rule} (cov : ∀ x, V r.lhs x → V (nl r.lhs) x) {x₀ : Nat}
    (hx : V r.lhs x₀) (hf : ¬ V r.rhs x₀) : ¬ ∃ s : Scheduler r, s.Reversible := by
  classical
  rintro ⟨s, hs⟩
  let vs := verts r.lhs
  let v := vs.length
  let ℓ := r.lhs.length
  have hvs : vs.Nodup := verts_nodup _
  have hmem : ∀ x, x ∈ vs ↔ V r.lhs x := fun x => mem_verts
  have hnl : ∀ x, V (nl r.lhs) x → V r.lhs x := by
    rintro x ⟨e, he, hx⟩; exact ⟨e, (List.mem_filter.1 he).1, hx⟩
  have hv : 1 ≤ v := List.length_pos_of_mem ((hmem x₀).2 hx)
  let q := 2 * (v ^ v * 2 ^ v) + v + 1
  let p := v + q
  obtain ⟨W, hWl, hW, hWp⟩ := exists_wide ℓ p
  let X := injs vs p
  let Φ := funs (diag p) (W - 1)
  let G : (Edge → Nat) × (Nat → Nat) → Graph := fun z => loops p (rigid W z.1) ++ (nl r.lhs).map (ren z.2)
  let Y : List ((Edge → Nat) × (Nat → Nat)) := Φ.flatMap (fun f => X.map (fun σ => (f, σ)))
  have xI : ∀ σ ∈ X, InjOn σ (V r.lhs) := fun σ hσ a b h1 h2 => (injs_spec hvs hσ).2 a ((hmem a).2 h1) b ((hmem b).2 h2)
  have xI' : ∀ σ ∈ X, InjOn σ (V (nl r.lhs)) := fun σ hσ a b h1 h2 => xI σ hσ a b (hnl a h1) (hnl b h2)
  have xP : ∀ σ ∈ X, ∀ x, V r.lhs x → σ x < p := fun σ hσ x h => (injs_spec hvs hσ).1 x ((hmem x).2 h)
  have hY : ∀ z ∈ Y, z.1 ∈ Φ ∧ z.2 ∈ X := by
    intro z hz
    obtain ⟨f, hf, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hz
    exact ⟨hf, hσ⟩
  have φlt : ∀ f ∈ Φ, ∀ e, f e < W := fun f hf e => by have := funs_le hf e; omega
  have hYl : Y.length = W ^ p * X.length := by
    show (Φ.flatMap _).length = _
    rw [flatMap_length_eq (B := X.length) (fun f _ => List.length_map _), funs_length, diag_length, Nat.sub_add_cancel hW]
  obtain ⟨A, aP, aM, aC⟩ := exists_reps (Y.map G)
  -- the graphs are active
  have act : ∀ z ∈ Y, Active r (G z) := by
    intro z hz
    obtain ⟨hf, hσ⟩ := hY z hz
    obtain ⟨C, hC⟩ := exists_compl (r.lhs.map (ren z.2)) (G z) (by
      intro e
      by_cases he : e ∈ r.lhs.map (ren z.2)
      · cases hk : (e.1 == e.2) with
        | true =>
          have h1 : e.1 = e.2 := by simpa using hk
          have h2 : e.1 < p := by
            obtain ⟨y, hy, hye⟩ := V_map.1 (V_fst he); rw [← hye]; exact xP _ hσ y hy
          have h3 : (loops p (rigid W z.1)).count e = rigid W z.1 e := by
            have := loops_count (μ := rigid W z.1) h2
            rw [show ((e.1, e.1) : Edge) = e from Prod.ext rfl h1] at this; exact this
          have h4 : W ≤ rigid W z.1 e := by
            simp only [rigid, h1, ite_true]
            have : 1 * W ≤ (e.2 + 1) * W := Nat.mul_le_mul_right W (by omega)
            omega
          have h5 : (r.lhs.map (ren z.2)).count e ≤ (r.lhs.map (ren z.2)).length := List.count_le_length
          rw [List.length_map] at h5
          rw [List.count_append, h3]
          have h6 : r.lhs.length ≤ W := hWl
          omega
        | false =>
          have h1 : (r.lhs.map (ren z.2)).count e = ((nl r.lhs).map (ren z.2)).count e := by
            rw [← nl_map (xI _ hσ)]
            exact (List.count_filter (p := fun d : Edge => (d.1 == d.2) == false) (by show ((e.1 == e.2) == false) = true; rw [hk]; rfl)).symm
          rw [List.count_append, h1]; omega
      · rw [List.count_eq_zero_of_not_mem he]; exact Nat.zero_le _)
    obtain ⟨m, _, hst⟩ := step_of_match (xI _ hσ) hC
    exact ⟨_, _, _, hst⟩
  -- what a step does to such a graph
  have shape : ∀ z ∈ Y, ∀ {H C m}, StepAt r (G z) H C m → ((nl r.lhs).map (ren m)).Perm ((nl r.lhs).map (ren z.2)) ∧
      ∃ g ∈ funs (diag p) (W + ℓ - 1), C.Perm (loops p (fun e => (e.1 + 1) * W - ℓ + g e)) := by
    intro z hz H C m hst
    obtain ⟨hf, hσ⟩ := hY z hz
    have im : InjOn m (V r.lhs) := fun x y hx hy => hst.inj x y (Or.inl hx) (Or.inl hy)
    have k1 : nl (G z) = (nl r.lhs).map (ren z.2) := by
      show nl (_ ++ _) = _
      rw [nl_append, nl_nil loops_kind, List.nil_append, nl_id (kind_map (xI' _ hσ) nl_kind)]
    have k2 : lo (G z) = loops p (rigid W z.1) := by
      show lo (_ ++ _) = _
      rw [lo_append, lo_id loops_kind, lo_nil (kind_map (xI' _ hσ) nl_kind), List.append_nil]
    have h1 := nl_perm hst.src
    rw [k1, nl_append, nl_map im] at h1
    have h2 : nl C = [] := by
      have := h1.length_eq
      simp only [List.length_append, List.length_map] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [h2, List.nil_append] at h1
    have hCk : ∀ e ∈ C, (e.1 == e.2) = true := by
      intro e he
      have := List.filter_eq_nil_iff.1 h2 e he
      cases hk : (e.1 == e.2) with
      | true => rfl
      | false => rw [hk] at this; simp at this
    have h3 := lo_perm hst.src
    rw [k2, lo_append, lo_id hCk] at h3
    have hCV : ∀ u, V C u → u < p := by
      intro u hu
      exact loops_lt ((V_perm h3).2 (V_append.2 (Or.inl hu)))
    refine ⟨h1.symm, ?_⟩
    have hcnt : ∀ e ∈ diag p, (e.1 + 1) * W ≤ C.count e + ℓ ∧ C.count e < (e.1 + 1) * W + W := by
      intro e he
      obtain ⟨h4, h5⟩ := mem_diag.1 he
      have h6 := h3.count_eq e
      have h7 : (loops p (rigid W z.1)).count e = rigid W z.1 e := count_gr (diag_nodup p) he
      rw [h7, List.count_append] at h6
      have h8 : (lo (r.lhs.map (ren m))).count e ≤ ℓ := by
        refine Nat.le_trans List.count_le_length (Nat.le_trans (List.length_filter_le _ _) ?_)
        rw [List.length_map]; exact Nat.le_refl _
      have h9 := φlt _ hf e
      simp only [rigid, h4, ite_true] at h6
      rw [h4]
      constructor <;> omega
    obtain ⟨g, hg, h4⟩ := funs_cover (P := diag p) (M := W + ℓ - 1) (fun e => C.count e - ((e.1 + 1) * W - ℓ)) (by
      intro e he
      obtain ⟨h5, h6⟩ := hcnt e he
      have h7 : 1 * W ≤ (e.1 + 1) * W := Nat.mul_le_mul_right W (by omega)
      have h8 : ℓ ≤ W := hWl
      show C.count e - ((e.1 + 1) * W - ℓ) ≤ W + ℓ - 1
      omega)
    refine ⟨g, hg, (loops_of hCk hCV).trans (List.Perm.of_eq (gr_congr ?_))⟩
    intro e he
    obtain ⟨h5, _⟩ := hcnt e he
    have h7 : 1 * W ≤ (e.1 + 1) * W := Nat.mul_le_mul_right W (by omega)
    have h8 : ℓ ≤ W := hWl
    have h9 : g e = C.count e - ((e.1 + 1) * W - ℓ) := h4 e he
    show C.count e = (e.1 + 1) * W - ℓ + g e
    omega
  -- the results are determined by numbers of loops and by the match on the remaining variables
  let K := vs.filter (fun x => decide (V r.rhs x))
  have hK : K.length ≤ v - 1 := by
    have h1 := countP_split (fun _ => True) (fun x => V r.rhs x) vs
    simp only [true_and, decide_true, List.countP_true] at h1
    have h2 : 0 < vs.countP (fun x => decide (¬ V r.rhs x)) :=
      List.countP_pos_iff.2 ⟨x₀, (hmem x₀).2 hx, by simp [hf]⟩
    show (vs.filter _).length ≤ vs.length - 1
    rw [← List.countP_eq_length_filter]; omega
  let D : (Edge → Nat) → Graph := fun g => loops p (fun e => (e.1 + 1) * W - ℓ + g e)
  let Res : (Edge → Nat) → (Nat → Nat) → Graph → Prop := fun g k H =>
    ∃ z ∈ Y, ∃ C m, StepAt r (G z) H C m ∧ C.Perm (D g) ∧ Agree K m k
  let N : List Graph := (funs (diag p) (W + ℓ - 1)).flatMap (fun g => (maps K p).map (fun k =>
    if h : ∃ H, Res g k H then Classical.choose h else []))
  have hN : N.length = (W + ℓ) ^ p * p ^ K.length := by
    show (List.flatMap _ _).length = _
    rw [flatMap_length_eq (B := p ^ K.length) (fun g _ => by rw [List.length_map, maps_length]), funs_length, diag_length,
      Nat.sub_add_cancel (by omega)]
  have few : A.length ≤ (W + ℓ) ^ p * p ^ (v - 1) := by
    have h1 : A.length ≤ N.length := by
      apply reversible_le s hs aP
      · intro K' hK'
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (aM K' hK')
        exact act z hz
      · rintro K' hK' H ⟨C, m, hst⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (aM K' hK')
        obtain ⟨h2, g, hg, hC⟩ := shape z hz hst
        obtain ⟨_, hσ⟩ := hY z hz
        have hmp : ∀ x ∈ K, m x < p := by
          intro x hxK
          have hxL := (hmem x).1 (List.mem_filter.1 hxK).1
          obtain ⟨y, hy, hxy⟩ := V_map.1 ((V_perm h2).1 (V_map.2 ⟨x, cov x hxL, rfl⟩))
          rw [← hxy]; exact xP _ hσ y (hnl y hy)
        obtain ⟨k, hk, hag⟩ := maps_cover (vs := K) m hmp
        have hres : ∃ H, Res g k H := ⟨H, z, hz, C, m, hst, hC, fun x hx => (hag x hx).symm⟩
        refine ⟨Classical.choose hres, List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨k, hk, dite_eq_left hres⟩⟩, ?_⟩
        obtain ⟨z', _, C', m', hst', hC', hag'⟩ := Classical.choose_spec hres
        refine (Iso.of_perm (hst.tgt.trans (hC.append_right _))).trans (Iso.trans ?_ (Iso.of_perm (hst'.tgt.trans (hC'.append_right _)).symm))
        refine same_match hst.inj hst'.inj ?_ ?_ ?_
        · intro x hxR hxL
          have hxK : x ∈ K := List.mem_filter.2 ⟨(hmem x).2 hxL, decide_eq_true hxR⟩
          rw [hag' x hxK, hag x hxK]
        · intro x hx hV
          exact hst.new x hx ((V_perm hst.src).2 (V_append.2 (Or.inl ((V_perm hC).2 hV))))
        · intro x hx hV
          exact hst'.new x hx ((V_perm hst'.src).2 (V_append.2 (Or.inl ((V_perm hC').2 hV))))
    rw [hN] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by show 0 < v + q; omega) hK))
  -- each graph arises from few pairs
  have yD : Y.Pairwise (fun z z' => ¬ ((∀ e ∈ diag p, z.1 e = z'.1 e) ∧ Agree vs z.2 z'.2)) := by
    have key : ∀ l : List (Edge → Nat), l.Pairwise (fun f g => ∃ e ∈ diag p, f e ≠ g e) →
        (l.flatMap (fun f => X.map (fun σ => (f, σ)))).Pairwise
          (fun z z' : (Edge → Nat) × (Nat → Nat) => ¬ ((∀ e ∈ diag p, z.1 e = z'.1 e) ∧ Agree vs z.2 z'.2)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons f l ih =>
        intro hl
        obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
        rw [List.flatMap_cons]
        refine List.pairwise_append.2 ⟨(injs_distinct p hvs).map _ (fun σ σ' h h' => h h'.2), ih h2, ?_⟩
        intro z hz z' hz' h
        obtain ⟨σ, _, rfl⟩ := List.mem_map.1 hz
        obtain ⟨g, hg, hz''⟩ := List.mem_flatMap.1 hz'
        obtain ⟨σ', _, rfl⟩ := List.mem_map.1 hz''
        obtain ⟨e, he, hne⟩ := h1 g hg
        exact hne (h.1 e he)
    exact key Φ (funs_distinct (W - 1) (diag_nodup p))
  have fib : Y.length ≤ v ^ v * A.length := by
    apply fiber_bound (fun z K' => Iso (G z) K') (v ^ v) A Y
    · intro z hz; exact aC (G z) (List.mem_map.2 ⟨z, hz, rfl⟩)
    · intro a _ Z hZ hZa
      cases Z with
      | nil => simp
      | cons y₀ Z' =>
        have hy₀ : y₀ ∈ Y := hZ.subset List.mem_cons_self
        obtain ⟨f₀, σ₀⟩ := hY y₀ hy₀
        rw [← maps_length vs v]
        apply pigeonhole (fun z g => (∀ e ∈ diag p, z.1 e = y₀.1 e) ∧ ∀ x ∈ vs, z.2 x = y₀.2 (vs.getD (g x) 0))
          (fun z z' => (∀ e ∈ diag p, z.1 e = z'.1 e) ∧ Agree vs z.2 z'.2)
        · exact yD.sublist hZ
        · intro z hz
          obtain ⟨fz, σz⟩ := hY z (hZ.subset hz)
          obtain ⟨φ, hφ, hp⟩ := (hZa z hz).trans (hZa y₀ List.mem_cons_self).symm
          have iM : InjOn φ (V (loops p (rigid W z.1))) := fun x y hx hy => hφ x y (V_append.2 (Or.inl hx)) (V_append.2 (Or.inl hy))
          have iL : InjOn φ (V ((nl r.lhs).map (ren z.2))) := fun x y hx hy => hφ x y (V_append.2 (Or.inr hx)) (V_append.2 (Or.inr hy))
          have hp' : ((loops p (rigid W z.1)).map (ren φ) ++ ((nl r.lhs).map (ren z.2)).map (ren φ)).Perm
              (loops p (rigid W y₀.1) ++ (nl r.lhs).map (ren y₀.2)) := by rw [← List.map_append]; exact hp
          obtain ⟨h3, h4⟩ := perm_apart (b := false) (kind_map iM loops_kind) loops_kind
            (kind_map iL (kind_map (xI' _ σz) nl_kind)) (kind_map (xI' _ σ₀) nl_kind) hp'
          obtain ⟨h5, h6⟩ := boxes_iso hW (φlt _ fz) (φlt _ f₀) iM h3
          rw [map_ren_id (fun u hu => by obtain ⟨x, hx, rfl⟩ := V_map.1 hu; exact h5 _ (xP _ σz x (hnl x hx)))] at h4
          have h2 : ∀ x ∈ vs, ∃ i, i < v ∧ z.2 x = y₀.2 (vs.getD i 0) := by
            intro x hx
            obtain ⟨y, hy, hyx⟩ := V_map.1 ((V_perm h4).1 (V_map.2 ⟨x, cov x ((hmem x).1 hx), rfl⟩))
            have hy' := (hmem y).2 (hnl y hy)
            have hlt := List.idxOf_lt_length_of_mem hy'
            refine ⟨vs.idxOf y, hlt, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf hlt]; exact hyx.symm
          let g : Nat → Nat := fun x => if h : x ∈ vs then Classical.choose (h2 x h) else 0
          have hg : ∀ x (h : x ∈ vs), g x < v ∧ z.2 x = y₀.2 (vs.getD (g x) 0) := by
            intro x h
            have := Classical.choose_spec (h2 x h)
            simp only [g, h, dite_eq_left]; exact this
          obtain ⟨g', hg', hag⟩ := maps_cover (vs := vs) g (fun x hx => (hg x hx).1)
          exact ⟨g', hg', h6, fun x hx => by rw [hag x hx]; exact (hg x hx).2⟩
        · intro z _ z' _ g h1 h2
          exact ⟨fun e he => by rw [h1.1 e he, h2.1 e he], fun x hx => by rw [h1.2 x hx, h2.2 x hx]⟩
  -- comparison
  have many : W ^ p * q ^ v ≤ Y.length := by
    have h1 := injs_length vs p (by show v ≤ v + q; omega)
    have hpv : p - vs.length = q := by show v + q - v = q; omega
    rw [hpv] at h1
    rw [hYl]; exact Nat.mul_le_mul_left _ h1
  have h1 := forget_arith' v hv q (by show _ < 2 * (v ^ v * 2 ^ v) + v + 1; omega)
  have h2 : v ^ v * A.length ≤ v ^ v * (2 * W ^ p * p ^ (v - 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_trans few (Nat.mul_le_mul_right _ hWp))
  have h3 : v ^ v * (2 * W ^ p * p ^ (v - 1)) = W ^ p * (2 * (v ^ v * p ^ (v - 1))) := by
    have ac : ∀ a b c : Nat, a * (2 * b * c) = b * (2 * (a * c)) := by
      intro a b c; simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    exact ac _ _ _
  have h4 : W ^ p * (2 * (v ^ v * p ^ (v - 1))) < W ^ p * q ^ v := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos hW)
  omega

/-- A connected graph with an edge that is not a loop has no vertex without such an edge. -/
theorem conn_cover {L : Graph} (hc : Conn L) (h : ∃ e ∈ L, e.1 ≠ e.2) : ∀ x, V L x → V (nl L) x := by
  intro x hx
  apply Classical.byContradiction
  intro hno
  -- the set `{x}` is closed under the edges, so `x` is the only vertex
  have hcl : ∀ e ∈ L, (e.1 = x ↔ e.2 = x) := by
    intro e he
    by_cases h1 : e.1 = e.2
    · rw [h1]
    · have h2 : e ∈ nl L := List.mem_filter.2 ⟨he, by simp [h1]⟩
      exact ⟨fun h3 => absurd (h3 ▸ V_fst h2) hno, fun h3 => absurd (h3 ▸ V_snd h2) hno⟩
  obtain ⟨e, he, hne⟩ := h
  have h3 := hc (fun v => v = x) hcl ⟨x, hx, rfl⟩
  exact hne ((h3 _ (V_fst he)).trans (h3 _ (V_snd he)).symm)

/-- **A rule with a connected left-hand side that forgets a vertex has no reversible scheduler.** -/
theorem forgetting_connected {r : Rule} (hc : Conn r.lhs) {x₀ : Nat} (hx : V r.lhs x₀) (hf : ¬ V r.rhs x₀) :
    ¬ ∃ s : Scheduler r, s.Reversible := by
  by_cases h : ∃ e ∈ r.lhs, e.1 ≠ e.2
  · exact forgetting_mixed (conn_cover hc h) hx hf
  · refine forgetting_rule (Or.inr (fun e he => ?_)) hx hf
    exact Classical.byContradiction (fun hne => h ⟨e, he, hne⟩)

end Sched
