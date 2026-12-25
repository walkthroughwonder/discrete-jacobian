/-
  Sched/Escape.lean -- which changes of the setting get around the theorem of `Cancel.lean` ("a rule never merges two
  states exactly if it only adds a separate piece"), and which do not.

  1. `typed_induced`     Types do not help, and induced matches do not help, not even both together: if a typed graph
                         determines its predecessor under a rule, the rule only adds a separate piece.  The rule may
                         create and forget vertices.
  2. `whole_components`  A negative condition does help: if a rule may act only where the matched vertices have no
                         other edge, then a graph always determines its predecessor, whatever the rule.  This contains
                         the case of rules that replace the whole graph.
  3. `both_ways`, `reaches_all`, `merges`   The question of a Garden of Eden theorem for finite graphs and one step at a
                         time.  If a graph determines its predecessor under a rule and under the reversed rule, the rule
                         changes nothing.  But three rules, closed under reversal, reach every graph and merge some.
                         So "every state can be reached" and "no two states are merged" are not equivalent here.
-/
import Sched.Cancel
namespace Sched
namespace Escape

/-- `τ` gives every vertex a type, and the type graph `T` allows all edges. -/
def Typed (T : Edge → Prop) (τ : Nat → Nat) (G : Graph) : Prop := ∀ e ∈ G, T (ren τ e)

/-- A step of typed graphs at an induced match: the match keeps the types `ρ` of the variables, and the context has no
    edge between matched vertices. -/
def TypedInduced (r : Rule) (ρ τ : Nat → Nat) (G H : Graph) : Prop := ∃ C m, StepAt r G H C m ∧
  (∀ x, r.var x → τ (m x) = ρ x) ∧ ∀ x y, V r.lhs x → V r.lhs y → (m x, m y) ∉ C

/-! ### degrees -/

theorem degAt_cons (e : Edge) (G : Graph) (v : Nat) :
    degAt (e :: G) v = (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) + degAt G v := by
  simp only [degAt, List.countP_cons, beq_iff_eq]; omega

theorem degAt_le (G : Graph) (v : Nat) : degAt G v ≤ 2 * G.length := by
  have h1 := List.countP_le_length (p := fun e : Edge => e.1 == v) (l := G)
  have h2 := List.countP_le_length (p := fun e : Edge => e.2 == v) (l := G)
  simp only [degAt]; omega

/-! ### marks by leaves: `B * (x+1)` leaves at `x`, attached by a copy of an edge that the rule has at `x` -/

/-- the `i`-th leaf at `x` -/
def lf (t x i : Nat) : Nat := 2 * t + (x + t * i)

/-- the edge from `x` to the leaf `l`, in the direction of an edge of `L` at `x` -/
def pend (L : Graph) (x l : Nat) : Edge := match L.find? (fun e => e.1 == x) with
  | some _ => (x, l)
  | none => (l, x)

/-- the other end of that edge -/
def partner (L : Graph) (x : Nat) : Nat := match L.find? (fun e => e.1 == x) with
  | some e => e.2
  | none => match L.find? (fun e => e.2 == x) with
    | some e => e.1
    | none => 0

theorem pend_cases (L : Graph) (x l : Nat) : pend L x l = (x, l) ∨ pend L x l = (l, x) := by
  unfold pend; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pend_typed {T : Edge → Prop} {ρ σ : Nat → Nat} {L : Graph} {x l : Nat} (hL : Typed T ρ L) (hx : V L x)
    (h1 : σ x = ρ x) (h2 : σ l = ρ (partner L x)) : T (ren σ (pend L x l)) := by
  unfold pend partner at *
  cases h : L.find? (fun e => e.1 == x) with
  | some e =>
    rw [h] at h2
    have he := List.mem_of_find?_eq_some h
    have hp : e.1 = x := by simpa using List.find?_some h
    have := hL e he
    show T (σ x, σ l)
    rw [h1, h2, ← hp]; exact this
  | none =>
    rw [h] at h2
    have hno := List.find?_eq_none.1 h
    cases h' : L.find? (fun e => e.2 == x) with
    | some e =>
      rw [h'] at h2
      have he := List.mem_of_find?_eq_some h'
      have hp : e.2 = x := by simpa using List.find?_some h'
      have := hL e he
      show T (σ l, σ x)
      rw [h1, h2, ← hp]; exact this
    | none =>
      exfalso
      have hno' := List.find?_eq_none.1 h'
      obtain ⟨e, he, hv | hv⟩ := hx
      · exact hno e he (by simpa using hv)
      · exact hno' e he (by simpa using hv)

def row (L : Graph) (t x n : Nat) : Graph := (List.range n).map fun i => pend L x (lf t x i)
def leaves (L : Graph) (t B : Nat) (xs : List Nat) : Graph := xs.flatMap fun x => row L t x (B * (x + 1))

theorem degAt_pend (L : Graph) (x l v : Nat) :
    degAt [pend L x l] v = (if x = v then 1 else 0) + (if l = v then 1 else 0) := by
  have h0 : degAt ([] : Graph) v = 0 := rfl
  rcases pend_cases L x l with h | h <;> rw [h, degAt_cons, h0] <;> simp only <;> omega

theorem V_row {L : Graph} {t x n v : Nat} (h : V (row L t x n) v) : v = x ∨ ∃ i, i < n ∧ v = lf t x i := by
  obtain ⟨e, he, hv⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have hi := List.mem_range.1 hi
  rcases pend_cases L x (lf t x i) with h | h <;> rw [h] at hv <;> rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨i, hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩
  · exact Or.inl rfl

theorem V_leaves {L : Graph} {t B v : Nat} {xs : List Nat} (h : V (leaves L t B xs) v) :
    v ∈ xs ∨ ∃ y ∈ xs, ∃ i, v = lf t y i := by
  obtain ⟨e, he, hv⟩ := h
  obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 he
  rcases V_row ⟨e, hr, hv⟩ with rfl | ⟨i, _, hi⟩
  · exact Or.inl hx
  · exact Or.inr ⟨x, hx, i, hi⟩

theorem lf_inj {t x y i j : Nat} (hx : x < t) (hy : y < t) (h : lf t x i = lf t y j) : x = y ∧ i = j := by
  have h1 : x + t * i = y + t * j := by simp only [lf] at h; omega
  have h2 : x = y := by
    have := congrArg (· % t) h1
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
  subst h2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) (by omega)⟩

theorem row_succ (L : Graph) (t x n : Nat) : row L t x (n + 1) = row L t x n ++ [pend L x (lf t x n)] := by
  simp only [row, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem degAt_row_self (L : Graph) {t x : Nat} (hx : x < t) : ∀ n, degAt (row L t x n) x = n
  | 0 => rfl
  | n + 1 => by
    rw [row_succ, degAt_append, degAt_row_self L hx n, degAt_pend, ite_eq_left rfl,
      ite_eq_right (by simp only [lf]; omega)]

theorem degAt_row_other (L : Graph) {t x v : Nat} (hx : x < t) (hv : v ≠ x) : ∀ n, degAt (row L t x n) v ≤ 1
  | 0 => Nat.zero_le _
  | n + 1 => by
    rw [row_succ, degAt_append, degAt_pend, ite_eq_right (fun h => hv h.symm)]
    by_cases h : lf t x n = v
    · have : degAt (row L t x n) v = 0 := by
        apply degAt_eq_zero
        intro hV
        rcases V_row hV with h' | ⟨i, hi, h'⟩
        · exact hv h'
        · have := (lf_inj hx hx (h.trans h')).2; omega
      rw [this, ite_eq_left h]; omega
    · rw [ite_eq_right h]; exact degAt_row_other L hx hv n

theorem degAt_leaves (L : Graph) {t : Nat} (B v : Nat) : ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < t) →
    (v ∈ xs → degAt (leaves L t B xs) v = B * (v + 1)) ∧ (v ∉ xs → degAt (leaves L t B xs) v ≤ 1)
  | [], _, _ => ⟨fun h => absurd h List.not_mem_nil, fun _ => Nat.zero_le _⟩
  | x :: xs, hn, hb => by
    rw [List.nodup_cons] at hn
    have hx := hb x List.mem_cons_self
    have hb' := fun y hy => hb y (List.mem_cons_of_mem _ hy)
    have ih := degAt_leaves L B v hn.2 hb'
    have hsplit : degAt (leaves L t B (x :: xs)) v = degAt (row L t x (B * (x + 1))) v + degAt (leaves L t B xs) v := by
      simp only [leaves, List.flatMap_cons, degAt_append]
    -- a vertex cannot be a leaf in two rows
    have zero : ∀ i, v = lf t x i → degAt (leaves L t B xs) v = 0 := by
      intro i hi
      apply degAt_eq_zero
      intro hV
      rcases V_leaves hV with h | ⟨y, hy, j, hj⟩
      · have := hb' v h; simp only [lf] at hi; omega
      · have := (lf_inj hx (hb' y hy) (hi.symm.trans hj)).1
        exact hn.1 (this ▸ hy)
    constructor
    · intro hv
      rcases List.mem_cons.1 hv with rfl | hv
      · have h0 : degAt (leaves L t B xs) v = 0 := by
          apply degAt_eq_zero
          intro hV
          rcases V_leaves hV with h | ⟨y, _, j, hj⟩
          · exact hn.1 h
          · simp only [lf] at hj; omega
        rw [hsplit, degAt_row_self L hx, h0]; rfl
      · have hvt := hb' v hv
        have h0 : degAt (row L t x (B * (x + 1))) v = 0 := by
          apply degAt_eq_zero
          intro hV
          rcases V_row hV with h | ⟨i, _, h⟩
          · exact hn.1 (h ▸ hv)
          · simp only [lf] at h; omega
        rw [hsplit, h0, ih.1 hv]; omega
    · intro hv
      have hvx : v ≠ x := fun h => hv (h ▸ List.mem_cons_self)
      have hvs : v ∉ xs := fun h => hv (List.mem_cons_of_mem _ h)
      rw [hsplit]
      by_cases hV : V (row L t x (B * (x + 1))) v
      · rcases V_row hV with h | ⟨i, _, h⟩
        · exact absurd h hvx
        · rw [zero i h]; exact degAt_row_other L hx hvx _
      · rw [degAt_eq_zero hV]; have := ih.2 hvs; omega

/-- If both sides have the same edges between old variables, and old variables have the same degree on both sides, then
    the rule only adds a separate piece. -/
theorem onlyAdds_of_counts {r : Rule} (hedge : ∀ e : Edge, V r.lhs e.1 → V r.lhs e.2 → r.rhs.count e = r.lhs.count e)
    (hdeg : ∀ x, V r.lhs x → degAt r.rhs x = degAt r.lhs x) : OnlyAdds r := by
  let p : Edge → Bool := fun e => (verts r.lhs).contains e.1 && (verts r.lhs).contains e.2
  have hpt : ∀ e, p e = true ↔ V r.lhs e.1 ∧ V r.lhs e.2 := by
    intro e; simp only [p, Bool.and_eq_true, List.contains_iff_mem, mem_verts]
  have hsplit : (r.rhs.filter p ++ r.rhs.filter (fun e => !p e)).Perm r.rhs := List.filter_append_perm p r.rhs
  have hO : (r.rhs.filter p).Perm r.lhs := by
    rw [List.perm_iff_count]
    intro e
    by_cases hpe : p e = true
    · rw [List.count_filter hpe]
      exact hedge e ((hpt e).1 hpe).1 ((hpt e).1 hpe).2
    · have h1 : (r.rhs.filter p).count e = 0 := by
        rw [List.count_eq_zero]; intro hm; exact hpe (List.mem_filter.1 hm).2
      have h2 : r.lhs.count e = 0 := by
        rw [List.count_eq_zero]; intro hm; exact hpe ((hpt e).2 ⟨V_fst hm, V_snd hm⟩)
      rw [h1, h2]
  refine ⟨r.rhs.filter (fun e => !p e), hsplit.symm.trans (hO.append_right _), ?_⟩
  intro x hx hold
  have h1 := hdeg x hold
  rw [← degAt_perm hsplit x, degAt_append, degAt_perm hO x] at h1
  have h2 := degAt_pos hx
  omega

/-- **Types and induced matches do not help.**  Let a rule be typed over any type graph.  If every typed graph determines
    its predecessor under steps at induced matches that keep the types, then the rule only adds a separate piece.
    (It is enough that the two predecessors are isomorphic as graphs without types.) -/
theorem typed_induced {r : Rule} {T : Edge → Prop} {ρ : Nat → Nat} (tL : Typed T ρ r.lhs) (tR : Typed T ρ r.rhs)
    (hinj : ∀ τ G G' H, Typed T τ G → Typed T τ G' → Typed T τ H →
      TypedInduced r ρ τ G H → TypedInduced r ρ τ G' H → Iso G G') : OnlyAdds r := by
  let t := top (r.lhs ++ r.rhs)
  have ht : ∀ x, r.var x → x < t := fun x hx => lt_top (V_append.2 hx)
  have hL : ∀ x, V r.lhs x → x < t := fun x hx => ht x (Or.inl hx)
  have hR : ∀ x, V r.rhs x → x < t := fun x hx => ht x (Or.inr hx)
  let B := 2 * (r.lhs.length + r.rhs.length) + 2
  let xs := verts r.lhs
  have hxs : ∀ x ∈ xs, x < t := fun x hx => hL x (mem_verts.1 hx)
  let M := leaves r.lhs t B xs
  let sh : Nat → Nat := fun x => t + x
  -- the vertices of the marks: old variables and leaves
  have hM : ∀ v, V M v → V r.lhs v ∨ 2 * t ≤ v := by
    intro v hv
    rcases V_leaves hv with h | ⟨y, _, i, h⟩
    · exact Or.inl (mem_verts.1 h)
    · right; simp only [lf] at h; omega
  have hMe : ∀ e : Edge, e ∈ M → ¬ (e.1 < 2 * t ∧ e.2 < 2 * t) := by
    intro e he hh
    obtain ⟨x, _, hr⟩ := List.mem_flatMap.1 he
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
    rcases pend_cases r.lhs x (lf t x i) with h | h <;> rw [h] at hh <;> simp only [lf] at hh <;> omega
  have hsh : ∀ (G : Graph) (v : Nat), V (G.map (ren sh)) v → t ≤ v := by
    intro G v hv; obtain ⟨u, _, rfl⟩ := V_map.1 hv; simp only [sh]; omega
  let G1 := (M ++ r.rhs.map (ren sh)) ++ r.lhs
  let G2 := (M ++ r.rhs) ++ r.lhs.map (ren sh)
  let H := (M ++ r.rhs.map (ren sh)) ++ r.rhs
  have hid : ∀ G : Graph, G.map (ren id) = G := fun G => map_ren_id (f := id) (fun _ _ => rfl)
  -- the types
  let τ : Nat → Nat := fun v => if v < t then ρ v else if v < 2 * t then ρ (v - t) else ρ (partner r.lhs ((v - 2 * t) % t))
  have τ1 : ∀ x, x < t → τ x = ρ x := fun x hx => ite_eq_left hx
  have τ2 : ∀ x, x < t → τ (sh x) = ρ x := by
    intro x hx
    show (if t + x < t then _ else if t + x < 2 * t then ρ (t + x - t) else _) = _
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have τ3 : ∀ x i, x < t → τ (lf t x i) = ρ (partner r.lhs x) := by
    intro x i hx
    show (if lf t x i < t then _ else if lf t x i < 2 * t then _ else ρ (partner r.lhs ((lf t x i - 2 * t) % t))) = _
    have e1 : ¬ lf t x i < t := by simp only [lf]; omega
    have e2 : ¬ lf t x i < 2 * t := by simp only [lf]; omega
    have e3 : (lf t x i - 2 * t) % t = x := by
      simp only [lf]
      rw [Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    rw [ite_eq_right e1, ite_eq_right e2, e3]
  have yM : Typed T τ M := by
    intro e he
    obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 he
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
    exact pend_typed tL (mem_verts.1 hx) (τ1 x (hxs x hx)) (τ3 x i (hxs x hx))
  have y1 : ∀ G : Graph, (∀ v, V G v → v < t) → Typed T ρ G → Typed T τ G := by
    intro G hG h e he
    have := h e he
    show T (τ e.1, τ e.2)
    rw [τ1 _ (hG _ (V_fst he)), τ1 _ (hG _ (V_snd he))]; exact this
  have y2 : ∀ G : Graph, (∀ v, V G v → v < t) → Typed T ρ G → Typed T τ (G.map (ren sh)) := by
    intro G hG h e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    have := h d hd
    show T (τ (sh d.1), τ (sh d.2))
    rw [τ2 _ (hG _ (V_fst hd)), τ2 _ (hG _ (V_snd hd))]; exact this
  have app : ∀ {A C : Graph}, Typed T τ A → Typed T τ C → Typed T τ (A ++ C) := by
    intro A C hA hC e he
    rcases List.mem_append.1 he with h | h
    · exact hA e h
    · exact hC e h
  have yG1 : Typed T τ G1 := app (app yM (y2 _ hR tR)) (y1 _ hL tL)
  have yG2 : Typed T τ G2 := app (app yM (y1 _ hR tR)) (y2 _ hL tL)
  have yH : Typed T τ H := app (app yM (y2 _ hR tR)) (y1 _ hR tR)
  -- the two steps
  have s1 : TypedInduced r ρ τ G1 H := by
    refine ⟨M ++ r.rhs.map (ren sh), id, ⟨fun _ _ _ _ h => h, ?_, by rw [hid], by rw [hid]⟩, fun x hx => τ1 x (ht x hx), ?_⟩
    · intro x hx hv
      have hxt := ht x (Or.inr hx.1)
      rcases V_append.1 hv with hv | hv
      · rcases V_append.1 hv with hv | hv
        · rcases hM _ hv with h | h
          · exact hx.2 h
          · simp only [id] at h; omega
        · have := hsh _ _ hv; simp only [id] at this; omega
      · exact hx.2 hv
    · intro x y hx hy he
      have hxt := hL x hx
      have hyt := hL y hy
      rcases List.mem_append.1 he with h | h
      · exact hMe _ h (by simp only [id]; omega)
      · have := hsh _ _ (V_fst h); simp only [id] at this; omega
  have s2 : TypedInduced r ρ τ G2 H := by
    refine ⟨M ++ r.rhs, sh, ⟨?_, ?_, List.Perm.refl _, ?_⟩, fun x hx => τ2 x (ht x hx), ?_⟩
    · intro x y _ _ h; simp only [sh] at h; omega
    · intro x hx hv
      have hxt := ht x (Or.inr hx.1)
      rcases V_append.1 hv with hv | hv
      · rcases V_append.1 hv with hv | hv
        · rcases hM _ hv with h | h
          · have := hL _ h; simp only [sh] at this; omega
          · simp only [sh] at h; omega
        · have := hR _ hv; simp only [sh] at this; omega
      · obtain ⟨y, hy, hxy⟩ := V_map.1 hv
        have : y = x := by simp only [sh] at hxy; omega
        exact hx.2 (this ▸ hy)
    · simp only [H, List.append_assoc]
      exact List.Perm.append_left M List.perm_append_comm
    · intro x y hx hy he
      have hxt := hL x hx
      have hyt := hL y hy
      rcases List.mem_append.1 he with h | h
      · exact hMe _ h (by simp only [sh]; omega)
      · have := hR _ (V_fst h); simp only [sh] at this; omega
  obtain ⟨f, hf, hp⟩ := hinj τ G1 G2 H yG1 yG2 yH s1 s2
  -- `f` fixes every old variable, because it keeps the degrees
  have hx1 : ∀ x, V r.lhs x → V G1 x := fun x hx => V_append.2 (Or.inr hx)
  have hdf : ∀ x, V r.lhs x → degAt G2 (f x) = degAt G1 x := by
    intro x hx; rw [← degAt_perm hp, degAt_map hf (hx1 x hx) (fun _ h => h)]
  have far : ∀ (G : Graph) (x : Nat), x < t → degAt (G.map (ren sh)) x = 0 := by
    intro G x hx; apply degAt_eq_zero; intro hv; have := hsh _ _ hv; omega
  have dM := fun v => degAt_leaves r.lhs B v (verts_nodup r.lhs) hxs
  have d1 : ∀ x, V r.lhs x → degAt G1 x = B * (x + 1) + degAt r.lhs x := by
    intro x hx
    simp only [G1, degAt_append, far _ x (hL x hx)]
    have := (dM x).1 (mem_verts.2 hx)
    simp only [M, xs]; omega
  have d2 : ∀ x, V r.lhs x → degAt G2 x = B * (x + 1) + degAt r.rhs x := by
    intro x hx
    simp only [G2, degAt_append, far _ x (hL x hx)]
    have := (dM x).1 (mem_verts.2 hx)
    simp only [M, xs]; omega
  have hfix : ∀ x, V r.lhs x → f x = x := by
    intro x hx
    have h := hdf x hx
    rw [d1 x hx] at h
    have a1 := degAt_le r.lhs x
    by_cases hw : V r.lhs (f x)
    · rw [d2 _ hw] at h
      have a2 := degAt_le r.rhs (f x)
      have e1 : B * (x + 1) < B * (f x + 1 + 1) := by rw [Nat.mul_add B (f x + 1) 1]; simp only [B] at *; omega
      have e2 : B * (f x + 1) < B * (x + 1 + 1) := by rw [Nat.mul_add B (x + 1) 1]; simp only [B] at *; omega
      have e1' := Nat.lt_of_mul_lt_mul_left e1
      have e2' := Nat.lt_of_mul_lt_mul_left e2
      omega
    · have a0 := (dM (f x)).2 (fun h => hw (mem_verts.1 h))
      have a2 := degAt_le r.rhs (f x)
      have a3 := degAt_le (r.lhs.map (ren sh)) (f x)
      rw [List.length_map] at a3
      have a4 : degAt G2 (f x) ≤ 1 + 2 * r.rhs.length + 2 * r.lhs.length := by
        simp only [G2, degAt_append]; simp only [M, xs]; omega
      have : B ≤ B * (x + 1) := by rw [Nat.mul_add]; omega
      simp only [B] at *; omega
  refine onlyAdds_of_counts ?_ ?_
  · intro e h1 h2
    have h : G2.count (ren f e) = G1.count e := by
      rw [← hp.count_eq, count_map_ren hf e ⟨hx1 _ h1, hx1 _ h2⟩ G1 (fun _ h => h)]
    have he : ren f e = e := by simp only [ren, hfix _ h1, hfix _ h2]
    have b1 := hL _ h1
    have b2 := hL _ h2
    have z : ∀ G : Graph, (G.map (ren sh)).count e = 0 := by
      intro G; apply count_eq_zero_of_not_V; left; intro hv; have := hsh _ _ hv; omega
    have zM : M.count e = 0 := by
      rw [List.count_eq_zero]; intro hm; exact hMe e hm (by omega)
    rw [he] at h
    simp only [G1, G2, List.count_append, z, zM] at h
    omega
  · intro x hx
    have h := hdf x hx
    rw [hfix x hx, d1 x hx, d2 x hx] at h
    omega

/-- In particular a rule that keeps its vertices and changes something merges two typed graphs at induced matches. -/
theorem typed_induced_failure {r : Rule} {T : Edge → Prop} {ρ : Nat → Nat} (tL : Typed T ρ r.lhs) (tR : Typed T ρ r.rhs)
    (same : ∀ x, V r.lhs x ↔ V r.rhs x) (change : ¬ r.rhs.Perm r.lhs) :
    ¬ ∀ τ G G' H, Typed T τ G → Typed T τ G' → Typed T τ H →
      TypedInduced r ρ τ G H → TypedInduced r ρ τ G' H → Iso G G' := by
  intro h
  obtain ⟨N, hN, hold⟩ := typed_induced tL tR h
  cases N with
  | nil => rw [List.append_nil] at hN; exact change hN
  | cons e N =>
    have he : V (e :: N) e.1 := ⟨e, List.mem_cons_self, Or.inl rfl⟩
    exact hold e.1 he ((same e.1).2 ((V_perm hN).2 (V_append.2 (Or.inr he))))

/-! ### a negative condition that helps -/

/-- Isomorphisms of separate pieces can be put together. -/
theorem iso_union {A A' D D' : Graph} (h : Iso A A') (g : Iso D D') (d : ∀ v, V D v → ¬ V A v)
    (d' : ∀ v, V D' v → ¬ V A' v) : Iso (A ++ D) (A' ++ D') := by
  obtain ⟨f, hf, hp⟩ := h
  obtain ⟨k, hk, hq⟩ := g
  let φ : Nat → Nat := fun v => if (verts A).contains v then f v else k v
  have φA : ∀ v, V A v → φ v = f v := fun v hv => ite_eq_left (contains_verts.2 hv)
  have φD : ∀ v, V D v → φ v = k v := fun v hv => ite_eq_right (fun hc => d v hv (contains_verts.1 hc))
  have iA : ∀ v, V A v → V A' (f v) := fun v hv => (V_perm hp).1 (V_map.2 ⟨v, hv, rfl⟩)
  have iD : ∀ v, V D v → V D' (k v) := fun v hv => (V_perm hq).1 (V_map.2 ⟨v, hv, rfl⟩)
  refine ⟨φ, ?_, ?_⟩
  · intro u v hu hv huv
    rcases V_append.1 hu with hu | hu <;> rcases V_append.1 hv with hv | hv
    · rw [φA u hu, φA v hv] at huv; exact hf u v hu hv huv
    · rw [φA u hu, φD v hv] at huv; exact absurd (huv ▸ iA u hu) (d' _ (iD v hv))
    · rw [φD u hu, φA v hv] at huv; exact absurd (huv ▸ iA v hv) (d' _ (iD u hu))
    · rw [φD u hu, φD v hv] at huv; exact hk u v hu hv huv
  · rw [List.map_append, map_ren_congr φA, map_ren_congr φD]
    exact hp.append hq

/-- A step where the matched vertices have no other edge. -/
def Whole (r : Rule) (G H : Graph) : Prop := ∃ C m, StepAt r G H C m ∧ ∀ x, V r.lhs x → ¬ V C (m x)

/-- **Rules that act on whole components never merge two states**, whatever they do there. -/
theorem whole_components {r : Rule} {G G' H H' : Graph} (h : Whole r G H) (h' : Whole r G' H') (hi : Iso H H') :
    Iso G G' := by
  have apart : ∀ {G H C : Graph} {m : Nat → Nat}, StepAt r G H C m → (∀ x, V r.lhs x → ¬ V C (m x)) →
      ∀ v, V (r.rhs.map (ren m)) v → ¬ V C v := by
    intro G H C m hs hw v hv hC
    obtain ⟨x, hx, rfl⟩ := V_map.1 hv
    by_cases hl : V r.lhs x
    · exact hw x hl hC
    · exact hs.new x ⟨hx, hl⟩ ((V_perm hs.src).2 (V_append.2 (Or.inl hC)))
  obtain ⟨C, m, hs, hw⟩ := h
  obtain ⟨C', m', hs', hw'⟩ := h'
  have copies : ∀ (Z : Graph), (∀ x, V Z x → r.var x) → Iso (Z.map (ren m)) (Z.map (ren m')) := by
    intro Z hZ
    exact (Iso.symm ⟨m, fun x y hx hy => hs.inj x y (hZ x hx) (hZ y hy), List.Perm.refl _⟩).trans
      ⟨m', fun x y hx hy => hs'.inj x y (hZ x hx) (hZ y hy), List.Perm.refl _⟩
  have hC : Iso C C' := cancel ((Iso.of_perm hs.tgt.symm).trans (hi.trans (Iso.of_perm hs'.tgt)))
    (copies r.rhs (fun _ h => Or.inr h)).symm (apart hs hw) (apart hs' hw')
  have low : ∀ {C : Graph} {m : Nat → Nat}, (∀ x, V r.lhs x → ¬ V C (m x)) → ∀ v, V (r.lhs.map (ren m)) v → ¬ V C v := by
    intro C m hw v hv; obtain ⟨x, hx, rfl⟩ := V_map.1 hv; exact hw x hx
  exact (Iso.of_perm hs.src).trans ((iso_union hC (copies r.lhs (fun _ h => Or.inl h)) (low hw) (low hw')).trans
    (Iso.of_perm hs'.src.symm))

/-! ### reaching every graph and merging none -/

/-- At most one predecessor class for every target. -/
def UniquePast (r : Rule) : Prop := ∀ G G' H H', Step r G H → Step r G' H' → Iso H H' → Iso G G'

/-- If neither a rule nor the reversed rule merges two graphs, the rule changes nothing. -/
theorem both_ways {r : Rule} (h : UniquePast r) (h' : UniquePast ⟨r.rhs, r.lhs⟩) : r.rhs.Perm r.lhs := by
  obtain ⟨N, hN, _⟩ := onlyAdds_of_injective h
  obtain ⟨N', hN', _⟩ := onlyAdds_of_injective h'
  have h1 := hN.length_eq
  have h2 := hN'.length_eq
  simp only [List.length_append] at h1 h2
  have : N = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [this, List.append_nil] at hN; exact hN

def turn : Rule := ⟨[(0, 1)], [(1, 0)]⟩
def double : Rule := ⟨[(0, 0)], [(0, 0), (0, 0)]⟩
def halve : Rule := ⟨[(0, 0), (0, 0)], [(0, 0)]⟩

/-- One step with one of the three rules.  The first is its own reverse, the other two are the reverse of each other. -/
def Any (G H : Graph) : Prop := Step turn G H ∨ Step double G H ∨ Step halve G H

/-- Every graph that has an edge can be reached. -/
theorem reaches_all {H : Graph} (h : H ≠ []) : ∃ G, Any G H := by
  obtain ⟨⟨a, b⟩, he⟩ := List.exists_mem_of_ne_nil H h
  have hp : H.Perm (H.erase (a, b) ++ [(a, b)]) := (List.perm_cons_erase he).trans (List.perm_append_singleton _ _).symm
  by_cases hab : a = b
  · subst hab
    refine ⟨H.erase (a, a) ++ [(a, a), (a, a)], Or.inr (Or.inr ⟨_, fun _ => a, ?_, ?_, List.Perm.refl _, hp⟩)⟩
    · have z : ∀ x, halve.var x → x = 0 := by
        rintro x (⟨e, he, hx⟩ | ⟨e, he, hx⟩) <;> simp [halve] at he <;> subst he <;> rcases hx with rfl | rfl <;> rfl
      intro x y hx hy _; rw [z x hx, z y hy]
    · rintro x ⟨⟨e, he, hx⟩, hn⟩
      simp [halve] at he; subst he
      exact absurd ⟨(0, 0), by simp [halve], hx⟩ hn
  · refine ⟨H.erase (a, b) ++ [(b, a)], Or.inl ⟨_, fun x => if x = 0 then b else a, ?_, ?_, List.Perm.refl _, hp⟩⟩
    · have z : ∀ x, turn.var x → x = 0 ∨ x = 1 := by
        rintro x (⟨e, he, hx⟩ | ⟨e, he, hx⟩) <;> simp [turn] at he <;> subst he <;> rcases hx with rfl | rfl <;> simp
      intro x y hx hy hxy
      rcases z x hx with rfl | rfl <;> rcases z y hy with rfl | rfl <;> simp at hxy
      · rfl
      · exact absurd hxy.symm hab
      · exact absurd hxy hab
      · rfl
    · rintro x ⟨⟨e, he, hx⟩, hn⟩
      simp [turn] at he; subst he
      exact absurd ⟨(0, 1), by simp [turn], hx.symm⟩ hn

/-- The two stars with two edges are different graphs and become the same graph when an edge is turned. -/
theorem merges : ∃ G G' H, Any G H ∧ Any G' H ∧ ¬ Iso G G' := by
  have z : ∀ x, turn.var x → x = 0 ∨ x = 1 := by
    rintro x (⟨e, he, hx⟩ | ⟨e, he, hx⟩) <;> simp [turn] at he <;> subst he <;> rcases hx with rfl | rfl <;> simp
  have nofresh : ∀ x, ¬ turn.fresh x := by
    rintro x ⟨⟨e, he, hx⟩, hn⟩
    simp [turn] at he; subst he
    exact absurd ⟨(0, 1), by simp [turn], hx.symm⟩ hn
  refine ⟨[(0, 1), (0, 2)], [(1, 0), (2, 0)], [(1, 0), (0, 2)], Or.inl ⟨[(0, 2)], id, fun _ _ _ _ h => h,
    fun x hx => absurd hx (nofresh x), by decide, by decide⟩, Or.inl ⟨[(1, 0)], fun x => if x = 0 then 2 else 0, ?_,
    fun x hx => absurd hx (nofresh x), by decide, by decide⟩, ?_⟩
  · intro x y hx hy hxy
    rcases z x hx with rfl | rfl <;> rcases z y hy with rfl | rfl <;> simp at hxy <;> rfl
  · rintro ⟨f, hf, hp⟩
    have h1 := hp.subset (List.mem_map.2 ⟨(0, 1), by simp, rfl⟩)
    have h2 := hp.subset (List.mem_map.2 ⟨(0, 2), by simp, rfl⟩)
    simp [ren] at h1 h2
    have h3 : f 1 = f 2 := by omega
    have := hf 1 2 ⟨(0, 1), by simp, Or.inr rfl⟩ ⟨(0, 2), by simp, Or.inr rfl⟩ h3
    omega

end Escape
end Sched
