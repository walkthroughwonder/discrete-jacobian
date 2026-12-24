/-
  Sched/Leaf.lean -- rules `L ⟹ L + (x → c)` that attach a new sink-leaf at an old vertex:
  feed the vertex that already carries the largest number of sink-leaves.
  Also: reversing all edges (`Rule.op`) turns reversible schedulers into reversible schedulers.
-/
import Sched.AddOld
namespace Sched

/-- number of sink-leaves at `v`: edges `v → w` where `w` has no other edge end -/
def leaves (G : Graph) (v : Nat) : Nat := G.countP (fun d => d.1 == v && degAt G d.2 == 1)

theorem degAt_singleton (v w u : Nat) : degAt [(v, w)] u = (if v = u then 1 else 0) + (if w = u then 1 else 0) := by
  simp only [degAt, List.countP_cons, List.countP_nil, beq_iff_eq]; omega

theorem leaves_map {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') {v : Nat}
    (hv : V H v) : leaves H' (φ v) = leaves H v := by
  unfold leaves
  rw [← hp.countP_eq, List.countP_map]
  apply List.countP_congr
  intro d hd
  have h1 : degAt H' (φ d.2) = degAt H d.2 := by
    rw [← degAt_perm hp, degAt_map hφ (V_snd hd) (fun _ h => h)]
  have h2 : (φ d.1 = φ v) ↔ d.1 = v := ⟨fun h => hφ _ _ (V_fst hd) hv h, fun h => by rw [h]⟩
  simp only [Function.comp, ren, h1, Bool.and_eq_true, beq_iff_eq, h2]

theorem leaves_perm {G H : Graph} (h : G.Perm H) (v : Nat) : leaves G v = leaves H v := by
  unfold leaves
  rw [h.countP_eq]
  apply List.countP_congr
  intro d _
  rw [degAt_perm h]

theorem leaves_le {G H : Graph} {v w t : Nat} (hp : H.Perm (G ++ [(v, w)])) (ht : t ≠ v) : leaves H t ≤ leaves G t := by
  unfold leaves
  rw [hp.countP_eq, List.countP_append]
  have h0 : [(v, w)].countP (fun d => d.1 == t && degAt H d.2 == 1) = 0 := by
    rw [List.countP_eq_zero]; intro d hd
    simp only [List.mem_singleton] at hd; subst hd
    simp [ht.symm]
  rw [h0, Nat.add_zero]
  apply List.countP_mono_left
  intro d hd h
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  rw [degAt_perm hp, degAt_append] at h1
  have := degAt_pos (V_snd hd)
  omega

theorem leaves_succ {G H : Graph} {v w : Nat} (hp : H.Perm (G ++ [(v, w)])) (hv : V G v) (hw : ¬ V G w) :
    leaves G v + 1 ≤ leaves H v := by
  have hvw : v ≠ w := fun h => hw (h ▸ hv)
  unfold leaves
  rw [hp.countP_eq, List.countP_append]
  have h1 : [(v, w)].countP (fun d => d.1 == v && degAt H d.2 == 1) = 1 := by
    have : degAt H w = 1 := by
      rw [degAt_perm hp, degAt_append, degAt_eq_zero hw, degAt_singleton]; simp [hvw]
    simp [this]
  rw [h1]
  have h2 : G.countP (fun d => d.1 == v && degAt G d.2 == 1) ≤ G.countP (fun d => d.1 == v && degAt H d.2 == 1) := by
    apply List.countP_mono_left
    intro d hd h
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    refine ⟨h.1, ?_⟩
    have hne : w ≠ d.2 := fun hh => hw (hh ▸ V_snd hd)
    have hne' : v ≠ d.2 := by
      intro hh
      have hdeg := h.2
      have a1 : 0 < G.countP (fun e => e.1 == d.2) := List.countP_pos_iff.2 ⟨d, hd, by simp [h.1, hh]⟩
      have a2 : 0 < G.countP (fun e => e.2 == d.2) := List.countP_pos_iff.2 ⟨d, hd, by simp⟩
      simp only [degAt] at hdeg; omega
    rw [degAt_perm hp, degAt_append, degAt_singleton]; simp [hne, hne', h.2]
  omega

/-! ### the loads after a step -/

/-- the sink-leaves of `t` other than `v` -/
def leavesBut (G : Graph) (t v : Nat) : Nat := G.countP (fun d => d.1 == t && degAt G d.2 == 1 && d.2 != v)

theorem out_in {G : Graph} {v a b : Nat} (h1 : (v, a) ∈ G) (h2 : (b, v) ∈ G) : 2 ≤ degAt G v := by
  have a1 : 0 < G.countP (fun e => e.1 == v) := List.countP_pos_iff.2 ⟨_, h1, by simp⟩
  have a2 : 0 < G.countP (fun e => e.2 == v) := List.countP_pos_iff.2 ⟨_, h2, by simp⟩
  simp only [degAt]; omega

/-- A new leaf at `v` is counted at `v`, and `v` itself is no longer a leaf. -/
theorem leaves_add {G H : Graph} {v w : Nat} (hp : H.Perm (G ++ [(v, w)])) (hv : V G v) (hw : ¬ V G w) (t : Nat) :
    leaves H t = leavesBut G t v + (if v = t then 1 else 0) := by
  have hvw : v ≠ w := fun h => hw (h ▸ hv)
  unfold leaves leavesBut
  rw [hp.countP_eq, List.countP_append]
  congr 1
  · apply List.countP_congr
    intro d hd
    have h1 : w ≠ d.2 := fun hh => hw (hh ▸ V_snd hd)
    have h2 := degAt_pos (V_snd hd)
    have h3 : degAt H d.2 = degAt G d.2 + (if v = d.2 then 1 else 0) := by
      rw [degAt_perm hp, degAt_append, degAt_singleton]; simp [h1]
    by_cases h4 : v = d.2
    · simp only [h3, h4, ite_true, Bool.and_eq_true, beq_iff_eq, bne_self_eq_false, Bool.false_eq_true, and_false, iff_false]; omega
    · simp only [h3, h4, ite_false, Nat.add_zero, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
      exact ⟨fun hh => ⟨hh, fun h5 => h4 h5.symm⟩, fun hh => hh.1⟩
  · have : degAt H w = 1 := by
      rw [degAt_perm hp, degAt_append, degAt_eq_zero hw, degAt_singleton]; simp [hvw]
    simp [this, List.countP_cons]

theorem leavesBut_eq {G : Graph} {t v : Nat} (h : ∀ d ∈ G, d.1 = t → d.2 = v → degAt G v ≠ 1) : leavesBut G t v = leaves G t := by
  unfold leaves leavesBut
  apply List.countP_congr
  intro d hd
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  exact ⟨fun hh => hh.1, fun hh => ⟨hh, fun h5 => h d hd hh.1 h5 (h5 ▸ hh.2)⟩⟩

theorem leavesBut_self (G : Graph) (v : Nat) : leavesBut G v v = leaves G v :=
  leavesBut_eq (fun d hd h1 h2 => by
    have hd' : (v, v) ∈ G := by rw [show d = (v, v) from Prod.ext h1 h2] at hd; exact hd
    have := out_in hd' hd'; omega)

/-- A vertex that has a sink-leaf is not a sink-leaf itself. -/
theorem leavesBut_of_pos {G : Graph} {t v : Nat} (h : 0 < leaves G v) : leavesBut G t v = leaves G t := by
  obtain ⟨d0, h0, h1⟩ := List.countP_pos_iff.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  refine leavesBut_eq (fun d hd h2 h3 => ?_)
  have a1 : (v, d0.2) ∈ G := by rw [show (v, d0.2) = d0 from Prod.ext h1.1.symm rfl]; exact h0
  have a2 : (t, v) ∈ G := by rw [show (t, v) = d from Prod.ext h2.symm h3.symm]; exact hd
  have := out_in a1 a2; omega

theorem leavesBut_bounds (G : Graph) (t v : Nat) : leavesBut G t v ≤ leaves G t ∧ leaves G t ≤ leavesBut G t v + 1 := by
  constructor
  · unfold leaves leavesBut
    apply List.countP_mono_left
    intro d _ h
    simp only [Bool.and_eq_true] at h ⊢; exact h.1
  · by_cases h : degAt G v = 1
    · have key : ∀ l : Graph, l.countP (fun d => d.1 == t && degAt G d.2 == 1) ≤
          l.countP (fun d => d.1 == t && degAt G d.2 == 1 && d.2 != v) + l.countP (fun e => e.2 == v) := by
        intro l
        induction l with
        | nil => simp
        | cons d l ih =>
          simp only [List.countP_cons]
          by_cases h1 : d.2 = v
          · simp only [h1, beq_self_eq_true, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
            split <;> omega
          · have h2 : (d.2 == v) = false := by simp [h1]
            have h3 : (d.2 != v) = true := by simp [h1]
            simp only [h2, h3, Bool.and_true, Bool.false_eq_true, ite_false]; omega
      have h1 := key G
      have h2 : G.countP (fun e => e.2 == v) ≤ 1 := by simp only [degAt] at h; omega
      unfold leaves leavesBut; omega
    · rw [leavesBut_eq (fun _ _ _ _ => h)]; omega

/-! ### the theorems -/

/-- sites and loads of a rule that attaches a new sink-leaf `c` at an old vertex `x`; the site is the vertex `v = m x`, written as the
    pair `(v,v)` -/
def leafFeeding {r : Rule} {x c : Nat} (he : r.rhs.Perm (r.lhs ++ [(x, c)])) (hx : V r.lhs x) (hc : ¬ V r.lhs c)
    (hni : NonInterfering r (fun m => (m x, m x)) (fun G z => leaves G z.1)) : Feeding r :=
  have hcf : r.fresh c := ⟨(V_perm he).2 (V_append.2 (Or.inr ⟨(x, c), by simp, Or.inr rfl⟩)), hc⟩
  have split : ∀ {G H C : Graph} {m : Nat → Nat}, StepAt r G H C m →
      H.Perm (G ++ [(m x, m c)]) ∧ V G (m x) ∧ ¬ V G (m c) :=
    fun h => ⟨rhs_split he h, h.fits.vertex hx, h.new c hcf⟩
  { S := fun G z => ∃ m, Fits r G m ∧ (m x, m x) = z
    load := fun G z => leaves G z.1
    F := fun G z H => ∃ C m, StepAt r G H C m ∧ (m x, m x) = z
    step := fun ⟨C, m, h, _⟩ => ⟨C, m, h⟩
    of_step := fun ⟨C, m, h⟩ => ⟨_, C, m, h, rfl⟩
    site := fun ⟨_, m, h, hz⟩ => ⟨m, h.fits, hz⟩
    ex := by
      rintro G z ⟨m, ⟨h1, C, hC⟩, rfl⟩
      obtain ⟨m', h2, hs⟩ := step_of_match h1 hC
      exact ⟨_, C, m', hs, by simp only [h2 _ hx]⟩
    len := by
      rintro G H ⟨C, m, h⟩
      have := (split h).1.length_eq; simpa using this
    bound := List.countP_le_length
    persist := by
      rintro G H z y ⟨C, m, h, _⟩ ⟨m', h', hy⟩
      exact ⟨m', h'.mono (split h).1, hy⟩
    created := by
      rintro G H z y ⟨C, m, h, _⟩ ⟨m', h', rfl⟩ hl
      exact hni _ _ _ _ _ h h' hl
    own := by
      rintro G H z ⟨C, m, h, rfl⟩
      obtain ⟨p, hv, hw⟩ := split h
      show leaves H (m x) = leaves G (m x) + 1
      rw [leaves_add p hv hw, leavesBut_self]; simp
    other := by
      rintro G H z y ⟨C, m, h, rfl⟩ ⟨m', _, rfl⟩ hne
      obtain ⟨p, hv, hw⟩ := split h
      have hne' : ¬ m x = m' x := fun hh => hne (by rw [hh])
      show leaves H (m' x) ≤ leaves G (m' x) ∧ leaves G (m' x) ≤ leaves H (m' x) + 1
      rw [leaves_add p hv hw]
      have := leavesBut_bounds G (m' x) (m x)
      simp only [hne', ite_false]; omega
    keep := by
      rintro G H z y ⟨C, m, h, rfl⟩ ⟨m', _, rfl⟩ hne hl
      obtain ⟨p, hv, hw⟩ := split h
      have hne' : ¬ m x = m' x := fun hh => hne (by rw [hh])
      show leaves H (m' x) = leaves G (m' x)
      rw [leaves_add p hv hw, leavesBut_of_pos hl]; simp [hne']
    comm := by
      rintro G H G' H' y z ⟨C, m, h, rfl⟩ ⟨C', m', h', rfl⟩ ⟨C'', m'', h'', h3⟩ hne hl
      obtain ⟨p, hv, hw⟩ := split h
      obtain ⟨p', hv', hw'⟩ := split h'
      obtain ⟨p'', hv'', hw''⟩ := split h''
      have h3' : m'' x = m x := congrArg Prod.fst h3
      rw [h3'] at p'' hv''
      -- the leaves of `t` after both steps
      have key : ∀ t, leavesBut G' t (m x) = leavesBut G t (m x) + (if m' x = t then 1 else 0) := by
        intro t
        have hc' : m' c ≠ m x := fun hh => hw' (hh ▸ hv)
        have hd : degAt G' (m' c) = 1 := by
          have : m' x ≠ m' c := fun hh => hw' (hh ▸ hv')
          rw [degAt_perm p', degAt_append, degAt_eq_zero hw', degAt_singleton]; simp [this]
        unfold leavesBut
        rw [p'.countP_eq, List.countP_append]
        congr 1
        · apply List.countP_congr
          intro d hdG
          have h1 : m' c ≠ d.2 := fun hh => hw' (hh ▸ V_snd hdG)
          have h2 : degAt G' d.2 = degAt G d.2 + (if m' x = d.2 then 1 else 0) := by
            rw [degAt_perm p', degAt_append, degAt_singleton]; simp [h1]
          by_cases h4 : m' x = d.2
          · -- `d.2` has a sink-leaf in `G`, so it is no leaf
            obtain ⟨d0, h5, h6⟩ := List.countP_pos_iff.1 hl
            simp only [Bool.and_eq_true, beq_iff_eq] at h6
            have a1 : (m' x, d0.2) ∈ G := by rw [show (m' x, d0.2) = d0 from Prod.ext h6.1.symm rfl]; exact h5
            have a2 : (d.1, m' x) ∈ G := by rw [h4]; exact hdG
            have h7 := out_in a1 a2
            rw [h4] at h7
            have h8 : ¬ degAt G' d.2 = 1 := by omega
            have h9 : ¬ degAt G d.2 = 1 := by omega
            simp [h8, h9]
          · rw [h2]; simp [h4]
        · simp [hd, hc', List.countP_cons]
      have e1 : ∀ t, leaves H' t = leavesBut G t (m x) + (if m' x = t then 1 else 0) + (if m x = t then 1 else 0) := by
        intro t; rw [leaves_add p'' hv'' hw'', key]
      have e2 : ∀ t, leaves H t = leavesBut G t (m x) + (if m x = t then 1 else 0) := leaves_add p hv hw
      refine ⟨?_, ?_⟩
      · show leaves H' (m' x) = leaves H (m' x) + 1
        rw [e1, e2]; simp; omega
      · rintro v ⟨m3, _, rfl⟩ hv3
        have : ¬ m' x = m3 x := fun hh => hv3 (by rw [hh])
        show leaves H' (m3 x) = leaves H (m3 x)
        rw [e1, e2]; simp [this]
    iso := by
      rintro G G' φ z hφ hp ⟨m, h, rfl⟩
      exact ⟨⟨_, h.rename hφ hp, rfl⟩, leaves_map hφ hp (h.vertex hx)⟩
    ends := by rintro G z ⟨m, h, rfl⟩; exact ⟨h.vertex hx, h.vertex hx⟩
    undo := by
      rintro G G' H H' z z' φ ⟨C, m, h, rfl⟩ ⟨C', m', h', rfl⟩ hφ hp hs
      have hsite : φ (m x) = m' x := congrArg Prod.fst hs
      have pH := (split h).1
      have pH' := (split h').1
      have hsub : ∀ v, V G v → V H v := fun v hv => (V_perm pH).2 (V_append.2 (Or.inl hv))
      refine (iso_map (fun x y hx hy => hφ x y (hsub x hx) (hsub y hy))).trans ?_
      have h6 : H'.Perm (G.map (ren φ) ++ [(m' x, φ (m c))]) := by
        have := (hp.symm.trans (pH.map (ren φ)))
        rw [List.map_append, List.map_singleton] at this
        simpa only [ren, hsite] using this
      refine leaf_swap h6 pH' ?_ (split h').2.2
      intro hv
      obtain ⟨u, hu, huc⟩ := V_map.1 hv
      have hcH : V H (m c) := (V_perm pH).2 (V_append.2 (Or.inr ⟨(m x, m c), by simp, Or.inr rfl⟩))
      exact (split h).2.2 ((hφ _ _ (hsub u hu) hcH huc) ▸ hu) }

/-- Feed the largest: the step adds a leaf at a vertex that has the largest number of leaves. -/
def FeedLeaf (r : Rule) (x : Nat) (G H : Graph) : Prop :=
  ∃ C m, StepAt r G H C m ∧ ∀ m', Fits r G m' → leaves G (m' x) ≤ leaves G (m x)

/-- **Feed the largest, new leaf at an old vertex.** -/
theorem feed_leaf {r : Rule} {x c : Nat} (he : r.rhs.Perm (r.lhs ++ [(x, c)])) (hx : V r.lhs x) (hc : ¬ V r.lhs c)
    (hni : NonInterfering r (fun m => (m x, m x)) (fun G z => leaves G z.1)) : ReversibleUnder r (FeedLeaf r x) := by
  have h : FeedLeaf r x = (leafFeeding he hx hc hni).Largest := by
    funext G H; apply propext; constructor
    · rintro ⟨C, m, h, hm⟩; exact ⟨_, ⟨C, m, h, rfl⟩, by rintro y ⟨m', h', rfl⟩; exact hm m' h'⟩
    · rintro ⟨_, ⟨C, m, h, rfl⟩, hm⟩; exact ⟨C, m, h, fun m' h' => hm _ ⟨m', h', rfl⟩⟩
  rw [h]; exact Feeding.feed _

theorem add_leaf {r : Rule} {x c : Nat} (he : r.rhs.Perm (r.lhs ++ [(x, c)])) (hx : V r.lhs x) (hc : ¬ V r.lhs c)
    (hni : NonInterfering r (fun m => (m x, m x)) (fun G z => leaves G z.1)) : ∃ s : Scheduler r, s.Reversible :=
  (feed_leaf he hx hc hni).exists

/-- **Fair schedulers, new leaf at an old vertex.** -/
theorem fair_leaf {r : Rule} {x c : Nat} (he : r.rhs.Perm (r.lhs ++ [(x, c)])) (hx : V r.lhs x) (hc : ¬ V r.lhs c)
    (hni : NonInterfering r (fun m => (m x, m x)) (fun G z => leaves G z.1)) :
    ∃ s : Scheduler r, s.Reversible ∧ s.Fair (fun m => (m x, m x)) := by
  obtain ⟨s, h1, h2⟩ := (leafFeeding he hx hc hni).fair
  exact ⟨s, h1, fun G hG n m hm => h2 G hG n _ ⟨m, hm, rfl⟩⟩

/-! ### reversing all edges -/

def swap (e : Edge) : Edge := (e.2, e.1)
def opG (G : Graph) : Graph := G.map swap
def Rule.op (r : Rule) : Rule := ⟨opG r.lhs, opG r.rhs⟩

theorem opG_opG (G : Graph) : opG (opG G) = G := by
  simp only [opG, List.map_map]
  have : swap ∘ swap = id := by funext e; rfl
  rw [this, List.map_id]

theorem op_op (r : Rule) : r.op.op = r := by simp only [Rule.op, opG_opG]

theorem V_opG {G : Graph} {v : Nat} : V (opG G) v ↔ V G v := by
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    exact ⟨d, hd, hv.symm⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨swap e, List.mem_map.2 ⟨e, he, rfl⟩, hv.symm⟩

theorem opG_ren (f : Nat → Nat) (G : Graph) : opG (G.map (ren f)) = (opG G).map (ren f) := by
  simp only [opG, List.map_map]; rfl

theorem opG_append (G H : Graph) : opG (G ++ H) = opG G ++ opG H := List.map_append

theorem Iso.opG {G H : Graph} : Iso G H → Iso (opG G) (opG H) := by
  rintro ⟨f, hf, hp⟩
  refine ⟨f, fun x y hx hy => hf x y (V_opG.1 hx) (V_opG.1 hy), ?_⟩
  rw [← opG_ren]; exact hp.map swap

theorem map_swap_split (C : Graph) (L : Graph) (m : Nat → Nat) :
    (C ++ L.map (ren m)).map swap = opG C ++ (opG L).map (ren m) := by rw [← opG_ren]; exact List.map_append

theorem StepAt.op {r : Rule} {G H C : Graph} {m : Nat → Nat} (h : StepAt r G H C m) : StepAt r.op (opG G) (opG H) (opG C) m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact h.inj x y (hx.imp V_opG.1 V_opG.1) (hy.imp V_opG.1 V_opG.1)
  · intro x hx hv
    exact h.new x ⟨V_opG.1 hx.1, fun hh => hx.2 (V_opG.2 hh)⟩ (V_opG.1 hv)
  · have := h.src.map swap; rw [map_swap_split] at this; exact this
  · have := h.tgt.map swap; rw [map_swap_split] at this; exact this

theorem Step.op {r : Rule} {G H : Graph} : Step r G H → Step r.op (opG G) (opG H) := fun ⟨C, m, h⟩ => ⟨opG C, m, h.op⟩

theorem Fits.op {r : Rule} {G : Graph} {m : Nat → Nat} (h : Fits r G m) : Fits r.op (opG G) m := by
  obtain ⟨h1, C, hC⟩ := h
  refine ⟨fun x y hx hy => h1 x y (V_opG.1 hx) (V_opG.1 hy), opG C, ?_⟩
  have := hC.map swap; rw [map_swap_split] at this; exact this

theorem Step.of_op {r : Rule} {G H : Graph} (h : Step r.op G H) : Step r (opG G) (opG H) := by
  have := h.op; rwa [op_op] at this

/-- the scheduler for the reversed rule -/
def Scheduler.op {r : Rule} (s : Scheduler r) : Scheduler r.op where
  next G := opG (s.next (opG G))
  step G hG := by
    have act : Active r (opG G) := by obtain ⟨H, hH⟩ := hG; exact ⟨opG H, hH.of_op⟩
    have := (s.step _ act).op
    rwa [opG_opG] at this
  iso _ _ hi := (s.iso _ _ hi.opG).opG

theorem Scheduler.op_reversible {r : Rule} {s : Scheduler r} (hs : s.Reversible) : s.op.Reversible := by
  intro G G' hG hG' hi
  have act : ∀ G, Active r.op G → Active r (opG G) := fun G ⟨H, hH⟩ => ⟨opG H, hH.of_op⟩
  have h1 : Iso (s.next (opG G)) (s.next (opG G')) := by
    have := Iso.opG hi
    simp only [Scheduler.op, opG_opG] at this
    exact this
  have := (hs _ _ (act G hG) (act G' hG') h1).opG
  simpa only [opG_opG] using this

theorem reversible_op {r : Rule} (h : ∃ s : Scheduler r, s.Reversible) : ∃ s : Scheduler r.op, s.Reversible := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s.op, Scheduler.op_reversible hs⟩

theorem Active.op {r : Rule} {G : Graph} : Active r G → Active r.op (opG G) := fun ⟨H, h⟩ => ⟨opG H, h.op⟩

/-- Reversing all edges carries a strategy to a strategy. -/
theorem ReversibleUnder.op {r : Rule} {σ : Graph → Graph → Prop} (h : ReversibleUnder r σ) :
    ReversibleUnder r.op (fun G H => σ (opG G) (opG H)) := by
  obtain ⟨⟨s, hs⟩, h2⟩ := h
  constructor
  · refine ⟨s.op, fun G hG => ?_⟩
    have hG' : Active r (opG G) := by have := hG.op; rwa [op_op] at this
    obtain ⟨G', H', h1, h2, h3⟩ := hs (opG G) hG'
    refine ⟨opG G', opG H', ?_, by simpa only [opG_opG] using h2, h3.opG⟩
    have := h1.opG; rwa [opG_opG] at this
  · intro t ht
    -- `t` is a scheduler for the reversed rule; reverse it
    let t' : Scheduler r := ⟨fun G => opG (t.next (opG G)),
      fun G hG => by
        have := (t.step _ hG.op).op
        rwa [opG_opG, op_op] at this,
      fun _ _ hi => (t.iso _ _ hi.opG).opG⟩
    have hf : t'.Follows σ := by
      intro G hG
      obtain ⟨G', H', h1, h2, h3⟩ := ht (opG G) hG.op
      refine ⟨opG G', opG H', ?_, h2, h3.opG⟩
      have := h1.opG; rwa [opG_opG] at this
    have hr := h2 t' hf
    intro G G' hG hG' hi
    have a1 : Active r (opG G) := by have := hG.op; rwa [op_op] at this
    have a2 : Active r (opG G') := by have := hG'.op; rwa [op_op] at this
    have hi' : Iso (t'.next (opG G)) (t'.next (opG G')) := by
      show Iso (opG (t.next (opG (opG G)))) (opG (t.next (opG (opG G'))))
      simp only [opG_opG]; exact Iso.opG hi
    have := (hr _ _ a1 a2 hi').opG
    simpa only [opG_opG] using this

theorem Scheduler.op_run {r : Rule} (s : Scheduler r) (G : Graph) : ∀ n, s.op.run n G = opG (s.run n (opG G))
  | 0 => (opG_opG G).symm
  | n + 1 => by
    show opG (s.next (opG (s.op.run n G))) = opG (s.next (s.run n (opG G)))
    rw [s.op_run G n, opG_opG]

/-- Reversing all edges carries a fair reversible scheduler to a fair reversible scheduler. -/
theorem fair_op {r : Rule} {site : (Nat → Nat) → Edge} (h : ∃ s : Scheduler r, s.Reversible ∧ s.Fair site) :
    ∃ s : Scheduler r.op, s.Reversible ∧ s.Fair site := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s.op, Scheduler.op_reversible h1, fun G ⟨H, hH⟩ n m hm => ?_⟩
  rw [s.op_run] at hm
  have hm' := hm.op
  rw [op_op, opG_opG] at hm'
  obtain ⟨k, hk, C, m', hs, he⟩ := h2 (opG G) ⟨opG H, hH.of_op⟩ n m hm'
  exact ⟨k, hk, opG C, m', by rw [s.op_run, s.op_run]; exact hs.op, he⟩

/-- **Fair schedulers, new leaf whose edge leads to the old vertex.** -/
theorem fair_leaf_op {r : Rule} {x c : Nat} (he : r.rhs.Perm (r.lhs ++ [(x, c)])) (hx : V r.lhs x) (hc : ¬ V r.lhs c)
    (hni : NonInterfering r (fun m => (m x, m x)) (fun G z => leaves G z.1)) :
    ∃ s : Scheduler r.op, s.Reversible ∧ s.Fair (fun m => (m x, m x)) := fair_op (fair_leaf he hx hc hni)

/-- Feed the largest, new leaf whose edge leads to the old vertex: the vertex must have the largest number of source-leaves. -/
theorem feed_leaf_op {r : Rule} {x c : Nat} (he : r.rhs.Perm (r.lhs ++ [(x, c)]))
    (hx : V r.lhs x) (hc : ¬ V r.lhs c)
    (hni : NonInterfering r (fun m => (m x, m x)) (fun G z => leaves G z.1)) : ReversibleUnder r.op (fun G H => FeedLeaf r x (opG G) (opG H)) := (feed_leaf he hx hc hni).op

end Sched
