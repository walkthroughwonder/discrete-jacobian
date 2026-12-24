/-
  Sched/FlipTail.lean -- `a→b ⟹ a→c, b→a` with `c` new: turn an edge around and hang a sink-leaf
  on its old tail.  The scheduler:
   (1) if there is a sink-leaf: among the vertices that carry one, take one with the most source-leaves
       and turn a sink-leaf edge there; the result is the old graph with one more source-leaf at it;
   (P) otherwise, if some vertex has edges out but none in, turn an edge out of such a vertex;
   (N) otherwise turn an edge whose head has the largest out-degree among all heads.
-/
import Sched.Cut
namespace Sched

/-! ### source-leaves -/

theorem degAt_opG (G : Graph) (v : Nat) : degAt (opG G) v = degAt G v := by
  simp only [degAt, opG, List.countP_map]
  have h1 : ((fun e : Edge => e.1 == v) ∘ swap) = (fun e => e.2 == v) := by funext e; rfl
  have h2 : ((fun e : Edge => e.2 == v) ∘ swap) = (fun e => e.1 == v) := by funext e; rfl
  rw [h1, h2]; omega

def leavesIn (G : Graph) (v : Nat) : Nat := leaves (opG G) v

theorem leaves_pos {G : Graph} {v : Nat} : 0 < leaves G v ↔ ∃ w, (v,w) ∈ G ∧ degAt G w = 1 := by
  unfold leaves
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨e, he, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨e.2, by rw [← h.1]; exact he, h.2⟩
  · rintro ⟨w, he, h⟩
    exact ⟨(v,w), he, by simp [h]⟩

theorem leavesIn_pos {G : Graph} {v : Nat} : 0 < leavesIn G v ↔ ∃ w, (w,v) ∈ G ∧ degAt G w = 1 := by
  unfold leavesIn
  rw [leaves_pos]
  constructor
  · rintro ⟨w, he, h⟩
    obtain ⟨d, hd, hdd⟩ := List.mem_map.1 he
    refine ⟨w, ?_, by rwa [degAt_opG] at h⟩
    have : d = (w, v) := by
      have h1 := congrArg Prod.fst hdd; have h2 := congrArg Prod.snd hdd
      exact Prod.ext h2 h1
    exact this ▸ hd
  · rintro ⟨w, he, h⟩
    exact ⟨w, List.mem_map.2 ⟨(w,v), he, rfl⟩, by rwa [degAt_opG]⟩

theorem leavesIn_map {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') {v : Nat}
    (hv : V H v) : leavesIn H' (φ v) = leavesIn H v :=
  leaves_map (fun x y hx hy => hφ x y (V_opG.1 hx) (V_opG.1 hy)) (by rw [← opG_ren]; exact hp.map swap) (V_opG.2 hv)

theorem edge_loop_deg {G : Graph} {v : Nat} (h : (v,v) ∈ G) : 2 ≤ degAt G v := by
  have a1 : 0 < G.countP (fun e => e.1 == v) := List.countP_pos_iff.2 ⟨_, h, by simp⟩
  have a2 : 0 < G.countP (fun e => e.2 == v) := List.countP_pos_iff.2 ⟨_, h, by simp⟩
  simp only [degAt]; omega

theorem in_leaf_swap {G1 G2 H : Graph} {v w1 w2 : Nat} (h1 : H.Perm (G1 ++ [(w1, v)])) (h2 : H.Perm (G2 ++ [(w2, v)]))
    (n1 : ¬ V G1 w1) (n2 : ¬ V G2 w2) : Iso G1 G2 := by
  have := leaf_swap (G1 := opG G1) (G2 := opG G2) (H := opG H) (v := v) (w1 := w1) (w2 := w2)
    (by have := h1.map swap; rwa [List.map_append] at this) (by have := h2.map swap; rwa [List.map_append] at this)
    (fun h => n1 (V_opG.1 h)) (fun h => n2 (V_opG.1 h))
  have h3 := this.opG
  simpa only [opG_opG] using h3

/-! ### the rule -/

def flipTail : Rule := ⟨[(0,1)], [(0,2),(1,0)]⟩

theorem flipTail_elim {G H : Graph} (h : Step flipTail G H) : ∃ C a b c, a ≠ b ∧ ¬ V G c ∧
    G.Perm (C ++ [(a,b)]) ∧ H.Perm (C ++ [(a,c),(b,a)]) := by
  obtain ⟨C, m, h⟩ := h
  have v0 : flipTail.var 0 := Or.inl ⟨(0,1), by simp [flipTail], Or.inl rfl⟩
  have v1 : flipTail.var 1 := Or.inl ⟨(0,1), by simp [flipTail], Or.inr rfl⟩
  have w2 : V flipTail.rhs 2 := ⟨(0,2), by simp [flipTail], Or.inr rfl⟩
  have n2 : ¬ V flipTail.lhs 2 := by rintro ⟨e, he, hv⟩; simp [flipTail] at he; subst he; simp at hv
  exact ⟨C, m 0, m 1, m 2, fun hh => absurd (h.inj _ _ v0 v1 hh) (by omega), h.new 2 ⟨w2, n2⟩, h.src, h.tgt⟩

theorem flipTail_intro {G H C : Graph} {a b c : Nat} (hab : a ≠ b) (hc : ¬ V G c)
    (hs : G.Perm (C ++ [(a,b)])) (ht : H.Perm (C ++ [(a,c),(b,a)])) : Step flipTail G H := by
  have ha : V G a := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inl rfl⟩))
  have hb : V G b := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inr rfl⟩))
  have h1 : a ≠ c := fun h => hc (h ▸ ha)
  have h3 : b ≠ c := fun h => hc (h ▸ hb)
  refine step_intro (C := C) (mk4 a b c 0) [0,1] [2] (by decide) (by decide) (by decide) ?_ ?_ hs ht
  · intro x hx y hy hxy
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp [mk4] at hxy ⊢ <;> omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hc

def outd (G : Graph) (v : Nat) : Nat := G.countP (fun e => e.1 == v)
def inNL (G : Graph) (v : Nat) : Nat := G.countP (fun e => e.2 == v && e.1 != v)

theorem outd_perm {G H : Graph} (h : G.Perm H) (v : Nat) : outd G v = outd H v := h.countP_eq _
theorem inNL_perm {G H : Graph} (h : G.Perm H) (v : Nat) : inNL G v = inNL H v := h.countP_eq _

theorem outd_map {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') {v : Nat}
    (hv : V H v) : outd H' (φ v) = outd H v := by
  unfold outd; rw [← hp.countP_eq, countP_map_ren_fst hφ hv H (fun _ h => h)]

theorem inNL_map {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') {v : Nat}
    (hv : V H v) : inNL H' (φ v) = inNL H v := by
  unfold inNL
  rw [← hp.countP_eq, List.countP_map]
  apply List.countP_congr
  intro d hd
  have h1 : (φ d.1 = φ v) ↔ d.1 = v := ⟨fun h => hφ _ _ (V_fst hd) hv h, fun h => by rw [h]⟩
  have h2 : (φ d.2 = φ v) ↔ d.2 = v := ⟨fun h => hφ _ _ (V_snd hd) hv h, fun h => by rw [h]⟩
  simp only [Function.comp, ren, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, h1, h2]

/-- `v` is the head of a non-loop edge. -/
def Head (G : Graph) (v : Nat) : Prop := ∃ u, u ≠ v ∧ (u,v) ∈ G
/-- `v` has a non-loop edge out and no non-loop edge in. -/
def PureSource (G : Graph) (v : Nat) : Prop := (∃ w, w ≠ v ∧ (v,w) ∈ G) ∧ ¬ Head G v
def HasSink (G : Graph) : Prop := ∃ v, 0 < leaves G v

/-- the moves of case (1): one more source-leaf at a vertex with sink-leaves that has the most source-leaves -/
def Move1 (G H : Graph) : Prop := ∃ G1 a b, Iso G1 G ∧ H.Perm (G1 ++ [(b,a)]) ∧ V G1 a ∧ ¬ V G1 b ∧ 0 < leaves G1 a ∧
  ∀ v, 0 < leaves G1 v → leavesIn G1 v ≤ leavesIn G1 a

def Move2 (G H : Graph) : Prop := ∃ C a b c, a ≠ b ∧ ¬ V G c ∧ G.Perm (C ++ [(a,b)]) ∧ H.Perm (C ++ [(a,c),(b,a)]) ∧
  ((∃ u, PureSource G u) → PureSource G a) ∧ ((¬ ∃ u, PureSource G u) → ∀ v, Head G v → outd G v ≤ outd G b)

/-- Acting at a sink-leaf `b` of `a` adds a source-leaf at `a`. -/
theorem move1_of_leaf {G H C : Graph} {a b c : Nat} (hab : a ≠ b) (hc : ¬ V G c)
    (hs : G.Perm (C ++ [(a,b)])) (ht : H.Perm (C ++ [(a,c),(b,a)])) (hdb : degAt G b = 1)
    (hmax : ∀ v, 0 < leaves G v → leavesIn G v ≤ leavesIn G a) : Move1 G H := by
  have hb : (a,b) ∈ G := hs.mem_iff.2 (by simp)
  have aG : V G a := V_fst hb
  have bG : V G b := V_snd hb
  have nac : a ≠ c := fun h => hc (h ▸ aG)
  have nbc : b ≠ c := fun h => hc (h ▸ bG)
  have ha : 0 < leaves G a := leaves_pos.2 ⟨b, hb, hdb⟩
  have hbC : ¬ V C b := by
    intro hv
    have h1 := degAt_perm hs b
    rw [degAt_append, degAt_singleton] at h1
    have h2 := degAt_pos hv
    simp at h1; omega
  have hcC : ¬ V C c := fun h => hc ((V_perm hs).2 (V_append.2 (Or.inl h)))
  let G1 := C ++ [(a, c)]
  have hθi : InjOn (sub c b) (V G1) := by
    have nb : ∀ z, V G1 z → z ≠ b := by
      intro z hz hzb; subst hzb
      rcases V_append.1 hz with hz | ⟨e, he, hz⟩
      · exact hbC hz
      · simp only [List.mem_singleton] at he; subst he
        rcases hz with hz | hz
        · exact hab hz
        · exact nbc hz.symm
    intro x y hx hy hxy
    unfold sub at hxy
    by_cases h1 : x = c <;> by_cases h2 : y = c <;> simp only [h1, h2, ite_true, ite_false] at hxy
    · exact h1.trans h2.symm
    · exact absurd hxy.symm (nb y hy)
    · exact absurd hxy (nb x hx)
    · exact hxy
  have hθp : (G1.map (ren (sub c b))).Perm G := by
    have : G1.map (ren (sub c b)) = C ++ [(a,b)] := by
      simp only [G1, List.map_append]
      rw [map_ren_id (G := C) (f := sub c b) (fun x hx => by
        have : x ≠ c := fun hh => hcC (hh ▸ hx)
        simp only [sub, this, ite_false])]
      simp [ren, sub, nac]
    rw [this]; exact hs.symm
  have hθa : sub c b a = a := by simp only [sub, nac, ite_false]
  have haG1 : V G1 a := V_append.2 (Or.inr ⟨(a, c), by simp, Or.inl rfl⟩)
  have hVl : ∀ {K : Graph} {v : Nat}, 0 < leaves K v → V K v := by
    intro K v hv; obtain ⟨w, hw, _⟩ := leaves_pos.1 hv; exact V_fst hw
  refine ⟨G1, a, b, ⟨_, hθi, hθp⟩, ?_, haG1, ?_, ?_, ?_⟩
  · simp only [G1, List.append_assoc]; exact ht
  · intro h
    rcases V_append.1 h with h | ⟨e, he, h⟩
    · exact hbC h
    · simp only [List.mem_singleton] at he; subst he
      rcases h with h | h
      · exact hab h
      · exact nbc h.symm
  · have := leaves_map hθi hθp haG1
    rw [hθa] at this; omega
  · intro v hv
    have h1 := leaves_map hθi hθp (hVl hv)
    have h2 := leavesIn_map hθi hθp (hVl hv)
    have h3 := leavesIn_map hθi hθp haG1
    rw [hθa] at h3
    have := hmax (sub c b v) (by omega)
    omega

/-- **The scheduler for the rule that turns an edge and adds a leaf at its old tail** (Table 1 of the paper):
    if there is a sink-leaf, act at a vertex `a` that has a sink-leaf `b` and, among all such vertices, the most
    source-leaves; otherwise, if some vertex has edges out but none in, act at such a vertex `a`; otherwise act at an
    edge `ab` whose head `b` has the largest out-degree.  (Edges are non-loop edges, the out-degree counts loops.) -/
def TailMove (G H : Graph) : Prop := ∃ C a b c, a ≠ b ∧ ¬ V G c ∧ G.Perm (C ++ [(a,b)]) ∧ H.Perm (C ++ [(a,c),(b,a)]) ∧
  (HasSink G → degAt G b = 1 ∧ ∀ v, 0 < leaves G v → leavesIn G v ≤ leavesIn G a) ∧
  (¬ HasSink G → (∃ u, PureSource G u) → PureSource G a) ∧
  (¬ HasSink G → (¬ ∃ u, PureSource G u) → ∀ v, Head G v → outd G v ≤ outd G b)

/-- what the comparison of results uses -/
def TailRel (G H : Graph) : Prop := Step flipTail G H ∧ (HasSink G → Move1 G H) ∧ (¬ HasSink G → Move2 G H)

theorem TailMove.rel {G H : Graph} : TailMove G H → TailRel G H := by
  rintro ⟨C, a, b, c, hab, hc, hs, ht, h1, h2, h3⟩
  exact ⟨flipTail_intro hab hc hs ht, fun h => move1_of_leaf hab hc hs ht (h1 h).1 (h1 h).2,
    fun h => ⟨C, a, b, c, hab, hc, hs, ht, h2 h, h3 h⟩⟩

theorem flipTail_total {G : Graph} (hG : Active flipTail G) : ∃ H, TailMove G H := by
  obtain ⟨H0, h0⟩ := hG
  obtain ⟨C0, a0, b0, c0, hab0, hc0, hs0, _⟩ := flipTail_elim h0
  have hc : ¬ V G (top G) := fun h => by have := lt_top h; omega
  have split : ∀ {x y : Nat}, (x,y) ∈ G → G.Perm (G.erase (x,y) ++ [(x,y)]) := fun h =>
    (List.perm_cons_erase h).trans (List.perm_append_comm (l₁ := [_]))
  by_cases hS : HasSink G
  · obtain ⟨n, ⟨a, ha, hn⟩, hmax⟩ := exists_max (P := fun n => ∃ v, 0 < leaves G v ∧ leavesIn G v = n)
      (by obtain ⟨v, hv⟩ := hS; exact ⟨_, v, hv, rfl⟩) (opG G).length (by rintro n ⟨v, _, rfl⟩; exact List.countP_le_length)
    obtain ⟨b, hb, hdb⟩ := leaves_pos.1 ha
    have hab : a ≠ b := by
      intro h; subst h; have := edge_loop_deg hb; omega
    exact ⟨_, _, a, b, _, hab, hc, split hb, List.Perm.refl _,
      fun _ => ⟨hdb, fun v hv => by have := hmax _ ⟨v, hv, rfl⟩; omega⟩, fun h => absurd hS h, fun h => absurd hS h⟩
  · have m0 : (a0,b0) ∈ G := hs0.mem_iff.2 (by simp)
    by_cases hP : ∃ u, PureSource G u
    · obtain ⟨a, ha⟩ := hP
      obtain ⟨b, hba, hb⟩ := ha.1
      exact ⟨_, _, a, b, _, fun h => hba h.symm, hc, split hb, List.Perm.refl _, fun h => absurd h hS, fun _ _ => ha,
        fun _ h => absurd ⟨a, ha⟩ h⟩
    · obtain ⟨n, ⟨b, ⟨a, hab, hb⟩, hn⟩, hmax⟩ := exists_max (P := fun n => ∃ v, Head G v ∧ outd G v = n)
        ⟨_, b0, ⟨a0, hab0, m0⟩, rfl⟩ G.length (by rintro n ⟨v, _, rfl⟩; exact List.countP_le_length)
      exact ⟨_, _, a, b, _, hab, hc, split hb, List.Perm.refl _, fun h => absurd h hS, fun _ h => absurd h hP,
        fun _ _ v hv => by have := hmax _ ⟨v, hv, rfl⟩; omega⟩

/-- In cases (P) and (N) the new vertex is the only sink-leaf of the result, and its neighbour carries
    no source-leaf. -/
theorem move2_facts {G H C : Graph} {a b c : Nat} (hS : ¬ HasSink G) (hab : a ≠ b) (hc : ¬ V G c)
    (hs : G.Perm (C ++ [(a,b)])) (ht : H.Perm (C ++ [(a,c),(b,a)]))
    (hP : (∃ u, PureSource G u) → PureSource G a) :
    (∀ x y, (x,y) ∈ H → degAt H y = 1 → x = a ∧ y = c) ∧ leavesIn H a = 0 ∧ (a,c) ∈ H ∧ degAt H c = 1 := by
  have aG : V G a := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inl rfl⟩))
  have bG : V G b := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inr rfl⟩))
  have nac : a ≠ c := fun h => hc (h ▸ aG)
  have nbc : b ≠ c := fun h => hc (h ▸ bG)
  have cC : ∀ v, V C v → V G v := fun v hv => (V_perm hs).2 (V_append.2 (Or.inl hv))
  have dH : ∀ y, y ≠ c → degAt H y = degAt G y + (if a = y then 1 else 0) := by
    intro y hy
    have hy' : ¬ c = y := fun h => hy h.symm
    rw [degAt_perm ht, degAt_perm hs, degAt_append, degAt_append, degAt_two, degAt_singleton]
    simp only [hy', ite_false]; omega
  have dc : degAt H c = 1 := by
    rw [degAt_perm ht, degAt_append, degAt_eq_zero (fun h => hc (cC _ h)), degAt_two]; simp [nac, nbc]
  have mem : ∀ e, e ∈ H → e ∈ C ∨ e = (a,c) ∨ e = (b,a) := by intro e he; simpa using ht.mem_iff.1 he
  have noleaf : ∀ x y, (x,y) ∈ G → degAt G y ≠ 1 := fun x y h h1 => hS ⟨x, leaves_pos.2 ⟨y, h, h1⟩⟩
  refine ⟨?_, ?_, ht.mem_iff.2 (by simp), dc⟩
  · intro x y hxy hy
    rcases mem _ hxy with h | h | h
    · exfalso
      have hG : (x,y) ∈ G := hs.mem_iff.2 (List.mem_append.2 (Or.inl h))
      have hyc : y ≠ c := fun hh => hc (hh ▸ V_snd hG)
      rw [dH y hyc] at hy
      have := degAt_pos (V_snd hG)
      exact noleaf x y hG (by simp only at this; omega)
    · exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exfalso
      have h2 : y = a := congrArg Prod.snd h
      subst h2
      rw [dH y nac] at hy
      have := degAt_pos aG
      simp at hy; omega
  · by_cases h0 : leavesIn H a = 0
    · exact h0
    · exfalso
      obtain ⟨x, hx, hd⟩ := leavesIn_pos.1 (Nat.pos_of_ne_zero h0)
      have hxa : x ≠ a := by intro h; subst h; have := edge_loop_deg hx; omega
      rcases mem _ hx with h | h | h
      · have hG : (x,a) ∈ G := hs.mem_iff.2 (List.mem_append.2 (Or.inl h))
        have hxc : x ≠ c := fun hh => hc (hh ▸ V_fst hG)
        have hax : ¬ a = x := fun hh => hxa hh.symm
        rw [dH x hxc] at hd
        simp only [hax, ite_false] at hd
        -- `x` has degree one, so it is a pure source, and then so is `a`: impossible, `x → a`
        have hPx : PureSource G x := by
          refine ⟨⟨a, hax, hG⟩, ?_⟩
          rintro ⟨u, hu, hux⟩
          have a1 : 0 < G.countP (fun e => e.1 == x) := List.countP_pos_iff.2 ⟨_, hG, by simp⟩
          have a2 : 0 < G.countP (fun e => e.2 == x) := List.countP_pos_iff.2 ⟨_, hux, by simp⟩
          simp only [degAt] at hd; omega
        exact (hP ⟨x, hPx⟩).2 ⟨x, hxa, hG⟩
      · exact nac (congrArg Prod.snd h)
      · have hxb : x = b := congrArg Prod.fst h
        subst hxb
        rw [dH x nbc] at hd
        have hax : ¬ a = x := hab
        simp only [hax, ite_false] at hd
        exact noleaf a x (hs.mem_iff.2 (by simp)) (by omega)

theorem flipTail_inj : ∀ G G' H H', TailRel G H → TailRel G' H' → Iso H H' → Iso G G' := by
  -- case (1) against cases (P), (N)
  have mixed : ∀ {G G' H H' : Graph}, Move1 G H → ¬ HasSink G' → Move2 G' H' → Iso H H' → False := by
    rintro G G' H H' ⟨G1, a, b, _, hp, haV, hbV, hl, _⟩ hS' ⟨C', a', b', c', hab', hc', hs', ht', hP', _⟩ ⟨φ, hφ, hpφ⟩
    obtain ⟨f1, f2, _, _⟩ := move2_facts hS' hab' hc' hs' ht' hP'
    have haH : V H a := (V_perm hp).2 (V_append.2 (Or.inl haV))
    obtain ⟨w, hw, hdw⟩ := leaves_pos.1 hl
    have hwH : (a,w) ∈ H := hp.mem_iff.2 (List.mem_append.2 (Or.inl hw))
    have hwa : w ≠ a := by intro h; subst h; have := edge_loop_deg hw; omega
    have hwb : ¬ b = w := fun h => hbV (h ▸ V_snd hw)
    have dw : degAt H w = 1 := by
      rw [degAt_perm hp, degAt_append, hdw, degAt_singleton]
      have : ¬ a = w := fun h => hwa h.symm
      simp [hwb, this]
    have h1 := f1 _ _ (hpφ.mem_iff.1 (List.mem_map.2 ⟨(a,w), hwH, rfl⟩)) ((deg_iso hφ hpφ (V_snd hwH)).2.trans dw)
    have h2 := leavesIn_map hφ hpφ haH
    rw [h1.1, f2] at h2
    have hba : b ≠ a := fun h => hbV (h ▸ haV)
    have : 0 < leavesIn H a := leavesIn_pos.2 ⟨b, hp.mem_iff.2 (by simp), by
      rw [degAt_perm hp, degAt_append, degAt_eq_zero hbV, degAt_singleton]; simp [hba.symm]⟩
    omega
  rintro G G' H H' ⟨_, h1, h2⟩ ⟨_, h1', h2'⟩ hi
  by_cases g : HasSink G <;> by_cases g' : HasSink G'
  · -- (1) and (1): the vertex with the new source-leaf is the unique maximum
    have uniq : ∀ {G1 H G1' H' : Graph} {a b a' b' : Nat} {φ : Nat → Nat}, H.Perm (G1 ++ [(b,a)]) → V G1 a → ¬ V G1 b →
        0 < leaves G1 a → H'.Perm (G1' ++ [(b',a')]) → V G1' a' → ¬ V G1' b' →
        (∀ v, 0 < leaves G1' v → leavesIn G1' v ≤ leavesIn G1' a') →
        InjOn φ (V H) → (H.map (ren φ)).Perm H' → φ a ≠ a' → leavesIn H a < leavesIn H' a' := by
      intro G1 H G1' H' a b a' b' φ hp ha hb hl hp' ha' hb' hmax' hφ hpφ hne
      have haH : V H a := (V_perm hp).2 (V_append.2 (Or.inl ha))
      have e1 := leavesIn_map hφ hpφ haH
      have op' : (opG H').Perm (opG G1' ++ [(a',b')]) := by have := hp'.map swap; rwa [List.map_append] at this
      have e2 : leavesIn H' (φ a) ≤ leavesIn G1' (φ a) := leaves_le op' hne
      have e3 : leavesIn G1' a' + 1 ≤ leavesIn H' a' := leaves_succ op' (V_opG.2 ha') (fun h => hb' (V_opG.1 h))
      -- `φ a` still carries a sink-leaf in `G1'`
      obtain ⟨w, hw, hdw⟩ := leaves_pos.1 hl
      have hwH : (a,w) ∈ H := hp.mem_iff.2 (List.mem_append.2 (Or.inl hw))
      have hwa : ¬ a = w := by intro h; subst h; have := edge_loop_deg hw; omega
      have hwb : ¬ b = w := fun h => hb (h ▸ V_snd hw)
      have dw : degAt H w = 1 := by
        rw [degAt_perm hp, degAt_append, hdw, degAt_singleton]; simp [hwb, hwa]
      have i1 : (φ a, φ w) ∈ H' := hpφ.mem_iff.1 (List.mem_map.2 ⟨(a,w), hwH, rfl⟩)
      have i2 : degAt H' (φ w) = 1 := (deg_iso hφ hpφ (V_snd hwH)).2.trans dw
      have i3 : (φ a, φ w) ∈ G1' := by
        rcases List.mem_append.1 (hp'.mem_iff.1 i1) with h | h
        · exact h
        · have h3 : φ w = a' := congrArg Prod.snd (List.mem_singleton.1 h)
          rw [h3, degAt_perm hp', degAt_append, degAt_singleton] at i2
          have := degAt_pos ha'
          simp at i2; omega
      have i4 : degAt G1' (φ w) = 1 := by
        rw [degAt_perm hp', degAt_append] at i2
        have := degAt_pos (V_snd i3); simp only at this; omega
      have := hmax' _ (leaves_pos.2 ⟨_, i3, i4⟩)
      omega
    obtain ⟨G1, a, b, hi1, hp, ha, hb, hl, hmax⟩ := h1 g
    obtain ⟨G1', a', b', hi1', hp', ha', hb', hl', hmax'⟩ := h1' g'
    obtain ⟨φ, hφ, hpφ⟩ := hi
    have hsite : φ a = a' := by
      by_cases hsa : φ a = a'
      · exact hsa
      · exfalso
        have u1 := uniq hp ha hb hl hp' ha' hb' hmax' hφ hpφ hsa
        obtain ⟨ψ, hψ⟩ := exists_leftInv hφ
        have hVH' : ∀ v, V H' v → ∃ u, V H u ∧ φ u = v := fun v hv => V_map.1 ((V_perm hpφ).2 hv)
        have hψinj : InjOn ψ (V H') := by
          intro x y hx hy hxy
          obtain ⟨u, hu, rfl⟩ := hVH' x hx
          obtain ⟨v, hv, rfl⟩ := hVH' y hy
          rw [hψ u hu, hψ v hv] at hxy; rw [hxy]
        have hpψ : (H'.map (ren ψ)).Perm H := by
          have h3 := (hpφ.symm).map (ren ψ)
          rw [map_ren_ren, map_ren_id (f := fun x => ψ (φ x)) (fun v hv => hψ v hv)] at h3
          exact h3
        have hne : ψ a' ≠ a := by
          intro hh; apply hsa
          obtain ⟨u, hu, hu'⟩ := hVH' a' ((V_perm hp').2 (V_append.2 (Or.inl ha')))
          rw [← hh, ← hu', hψ u hu]
        have u2 := uniq hp' ha' hb' hl' hp ha hb hmax hψinj hpψ hne
        omega
    have hsub : ∀ v, V G1 v → V H v := fun v hv => (V_perm hp).2 (V_append.2 (Or.inl hv))
    have h6 : H'.Perm (G1.map (ren φ) ++ [(φ b, a')]) := by
      have := hpφ.symm.trans (hp.map (ren φ))
      rw [List.map_append, List.map_singleton] at this
      simpa only [ren, hsite] using this
    have hbn : ¬ V (G1.map (ren φ)) (φ b) := by
      intro hv
      obtain ⟨u, hu, hub⟩ := V_map.1 hv
      have hbH : V H b := (V_perm hp).2 (V_append.2 (Or.inr ⟨(b,a), by simp, Or.inl rfl⟩))
      exact hb ((hφ _ _ (hsub u hu) hbH hub) ▸ hu)
    have := in_leaf_swap h6 hp' hbn hb'
    exact hi1.symm.trans ((iso_map (fun x y hx hy => hφ x y (hsub x hx) (hsub y hy))).trans (this.trans hi1'))
  · exact (mixed (h1 g) g' (h2' g') hi).elim
  · exact (mixed (h1' g') g (h2 g) hi.symm).elim
  · -- (P), (N) against (P), (N)
    obtain ⟨C, a, b, c, hab, hc, hs, ht, hP, hN⟩ := h2 g
    obtain ⟨C', a', b', c', hab', hc', hs', ht', hP', hN'⟩ := h2' g'
    obtain ⟨f1, _, f3, f4⟩ := move2_facts g hab hc hs ht hP
    obtain ⟨f1', _, f3', f4'⟩ := move2_facts g' hab' hc' hs' ht' hP'
    obtain ⟨φ, hφ, hp⟩ := hi
    have hsite := f1' _ _ (hp.mem_iff.1 (List.mem_map.2 ⟨(a,c), f3, rfl⟩)) ((deg_iso hφ hp (V_snd f3)).2.trans f4)
    have mba : (b,a) ∈ H := ht.mem_iff.2 (by simp)
    have mba' : (b',a') ∈ H' := ht'.mem_iff.2 (by simp)
    have aG : V G a := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inl rfl⟩))
    have aG' : V G' a' := (V_perm hs').2 (V_append.2 (Or.inr ⟨(a',b'), by simp, Or.inl rfl⟩))
    -- the head `b` is recognised among the vertices with an edge to `a`
    have key : ∀ {G H C : Graph} {a b c : Nat}, a ≠ b → ¬ V G c → G.Perm (C ++ [(a,b)]) → H.Perm (C ++ [(a,c),(b,a)]) →
        ((∃ u, PureSource G u) → PureSource G a) → ((¬ ∃ u, PureSource G u) → ∀ v, Head G v → outd G v ≤ outd G b) →
        (inNL H a = 1 ∨ 1 < inNL H a ∧ ∀ v, v ≠ a → v ≠ b → (v,a) ∈ H → outd H v < outd H b) ∧
        (inNL H a = 1 → ∀ v, v ≠ a → (v,a) ∈ H → v = b) := by
      intro G H C a b c hab hc hs ht hP hN
      have aG : V G a := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inl rfl⟩))
      have nac : a ≠ c := fun h => hc (h ▸ aG)
      have hin : inNL H a = inNL C a + 1 := by
        rw [inNL_perm ht]; unfold inNL
        have h2 : ¬ b = a := fun h => hab h.symm
        rw [List.countP_append]; simp [h2]
      have mem : ∀ e, e ∈ H → e ∈ C ∨ e = (a,c) ∨ e = (b,a) := by intro e he; simpa using ht.mem_iff.1 he
      constructor
      · by_cases hPS : ∃ u, PureSource G u
        · left
          have hpa := hP hPS
          have : inNL C a = 0 := by
            unfold inNL; rw [List.countP_eq_zero]; intro e he h
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
            have he' : (e.1, a) ∈ G := by
              have : e ∈ G := hs.mem_iff.2 (List.mem_append.2 (Or.inl he))
              rw [← h.1]; exact this
            exact hpa.2 ⟨e.1, h.2, he'⟩
          omega
        · right
          have hh : Head G a := by
            by_cases hh : Head G a
            · exact hh
            · exact absurd ⟨a, ⟨b, fun h => hab h.symm, hs.mem_iff.2 (by simp)⟩, hh⟩ hPS
          constructor
          · obtain ⟨u, hu, hua⟩ := hh
            have : 0 < inNL C a := by
              unfold inNL; rw [List.countP_pos_iff]
              rcases List.mem_append.1 (hs.mem_iff.1 hua) with h | h
              · exact ⟨_, h, by simp [hu]⟩
              · exact absurd (congrArg Prod.snd (List.mem_singleton.1 h)) hab
            omega
          · intro v hva hvb hv
            have hvC : (v,a) ∈ C := by
              rcases mem _ hv with h | h | h
              · exact h
              · exact absurd (congrArg Prod.fst h) hva
              · exact absurd (congrArg Prod.fst h) hvb
            have hvG : (v,a) ∈ G := hs.mem_iff.2 (List.mem_append.2 (Or.inl hvC))
            have hvh : Head G v := by
              by_cases hh : Head G v
              · exact hh
              · exact absurd ⟨v, ⟨a, fun h => hva h.symm, hvG⟩, hh⟩ hPS
            have h1 := hN hPS v hvh
            have hav : ¬ a = v := fun h => hva h.symm
            have hbv : ¬ b = v := fun h => hvb h.symm
            have e1 : outd H v = outd G v := by
              rw [outd_perm ht, outd_perm hs]; unfold outd
              rw [List.countP_append, List.countP_append]; simp [hav, hbv]
            have e2 : outd H b = outd G b + 1 := by
              rw [outd_perm ht, outd_perm hs]; unfold outd
              rw [List.countP_append, List.countP_append]; simp [hab]
            omega
      · intro h1 v hva hv
        have h0 : inNL C a = 0 := by omega
        rcases mem _ hv with h | h | h
        · exfalso
          have : 0 < inNL C a := by unfold inNL; rw [List.countP_pos_iff]; exact ⟨_, h, by simp [hva]⟩
          omega
        · exact absurd (congrArg Prod.fst h) hva
        · exact congrArg Prod.fst h
    have k := key hab hc hs ht hP hN
    have k' := key hab' hc' hs' ht' hP' hN'
    have hba : b ≠ a := fun h => hab h.symm
    have eq1 : inNL H' a' = inNL H a := by
      have h4 := inNL_map hφ hp (V_snd mba : V H a)
      rwa [show φ a = a' from hsite.1] at h4
    have i1 : (φ b, a') ∈ H' := by
      have := hp.mem_iff.1 (List.mem_map.2 ⟨(b,a), mba, rfl⟩); simpa only [ren, hsite.1] using this
    have hφb : φ b ≠ a' := fun h => hba (hφ _ _ (V_fst mba) (V_snd mba) (h.trans hsite.1.symm))
    have hbb : φ b = b' := by
      rcases k'.1 with h1 | ⟨h1, h2⟩
      · exact k'.2 h1 _ hφb i1
      · by_cases hbb : φ b = b'
        · exact hbb
        · exfalso
          have l1 : outd H b < outd H' b' := by
            have h4 := h2 _ hφb hbb i1
            rwa [outd_map hφ hp (V_fst mba : V H b)] at h4
          -- and the other way round
          obtain ⟨u, hu, hu'⟩ := V_map.1 ((V_perm hp).2 (V_fst mba'))
          have hu'' : φ u = b' := hu'
          have hua : u ≠ a := fun h => (fun hh => hab' (hh.symm.trans hu'')) (show φ u = a' from h ▸ hsite.1)
          have hub : u ≠ b := fun h => hbb (h ▸ hu'')
          have i2 : (u,a) ∈ H := by
            have h3 : (b',a') ∈ H.map (ren φ) := hp.mem_iff.2 mba'
            obtain ⟨e, he, hee⟩ := List.mem_map.1 h3
            have e1 : e.1 = u := hφ _ _ (V_fst he) hu ((congrArg Prod.fst hee).trans hu''.symm)
            have e2 : e.2 = a := hφ _ _ (V_snd he) (V_snd mba) ((congrArg Prod.snd hee).trans hsite.1.symm)
            rw [← e1, ← e2]; exact he
          rcases k.1 with h3 | ⟨_, h3⟩
          · omega
          · have l2 : outd H' b' < outd H b := by
              have h4 := h3 u hua hub i2
              rwa [← outd_map hφ hp hu, hu''] at h4
            omega
    have hC : (C.map (ren φ)).Perm C' := by
      have h1 := (hp.symm.trans (ht.map (ren φ))).symm.trans ht'
      rw [List.map_append] at h1
      simp only [List.map_cons, List.map_nil, ren, hsite.1, hsite.2, hbb] at h1
      exact (List.perm_append_right_iff _).1 h1
    have sub : ∀ v, V G v → V H v := by
      intro v hv
      rcases V_append.1 ((V_perm hs).1 hv) with h | ⟨e, he, h⟩
      · exact (V_perm ht).2 (V_append.2 (Or.inl h))
      · simp only [List.mem_singleton] at he; subst he
        rcases h with h | h
        · exact h ▸ (V_snd mba : V H a)
        · exact h ▸ (V_fst mba : V H b)
    refine ⟨φ, fun x y hx hy => hφ x y (sub x hx) (sub y hy), ?_⟩
    have h2 := hs.map (ren φ)
    rw [List.map_append] at h2
    simp only [List.map_cons, List.map_nil, ren, hsite.1, hbb] at h2
    exact h2.trans ((hC.append_right _).trans hs'.symm)

theorem flipTail_table : ReversibleUnder flipTail TailMove :=
  reversibleUnder _ (fun _ _ h => h.rel.1) (fun _ hG => flipTail_total hG) (fun _ _ _ _ h h' => flipTail_inj _ _ _ _ h.rel h'.rel)

theorem flipTail_reversible : ∃ s : Scheduler flipTail, s.Reversible := flipTail_table.exists

end Sched
