/-
  Sched/Run.lean -- runs of "through" vertices (one edge in, one edge out, nothing else), and the rule
  `a→a ⟹ b→a, b→b` with `b` new, together with its mirror image.
-/
import Sched.FlipTail
namespace Sched

/-! ### through vertices -/

def Through (G : Graph) (x : Nat) : Prop :=
  degAt G x = 2 ∧ (∃ u, u ≠ x ∧ (u,x) ∈ G) ∧ (∃ y, y ≠ x ∧ (x,y) ∈ G)

theorem unique_of_countP_one {α : Type} [DecidableEq α] {p : α → Bool} {l : List α} (h : l.countP p = 1) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (pa : p a = true) (pb : p b = true) : a = b := by
  by_cases hab : a = b
  · exact hab
  · exfalso
    have h1 := (List.perm_cons_erase ha).countP_eq p
    rw [List.countP_cons, h] at h1
    have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (fun h => hab h.symm)).2 hb
    have : 0 < (l.erase a).countP p := List.countP_pos_iff.2 ⟨b, hb', pb⟩
    simp only [pa, ite_true] at h1; omega

theorem through_counts {G : Graph} {x : Nat} (h : Through G x) :
    G.countP (fun e => e.1 == x) = 1 ∧ G.countP (fun e => e.2 == x) = 1 := by
  obtain ⟨hd, ⟨u, _, hu⟩, ⟨y, _, hy⟩⟩ := h
  have a1 : 0 < G.countP (fun e => e.1 == x) := List.countP_pos_iff.2 ⟨_, hy, by simp⟩
  have a2 : 0 < G.countP (fun e => e.2 == x) := List.countP_pos_iff.2 ⟨_, hu, by simp⟩
  simp only [degAt] at hd; omega

theorem through_out {G : Graph} {x y y' : Nat} (h : Through G x) (h1 : (x,y) ∈ G) (h2 : (x,y') ∈ G) : y = y' :=
  congrArg Prod.snd (unique_of_countP_one (through_counts h).1 h1 h2 (by simp) (by simp))

theorem through_in {G : Graph} {x u u' : Nat} (h : Through G x) (h1 : (u,x) ∈ G) (h2 : (u',x) ∈ G) : u = u' :=
  congrArg Prod.fst (unique_of_countP_one (through_counts h).2 h1 h2 (by simp) (by simp))

theorem through_noloop {G : Graph} {x : Nat} (h : Through G x) : (x,x) ∉ G := by
  intro hx
  obtain ⟨y, hy, hxy⟩ := h.2.2
  exact hy (through_out h hxy hx)

theorem through_map {G H : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H) {x : Nat}
    (h : Through G x) : Through H (φ x) := by
  obtain ⟨hd, ⟨u, hu, hux⟩, ⟨y, hy, hxy⟩⟩ := h
  refine ⟨(deg_iso hφ hp (V_fst hxy)).2.trans hd, ⟨φ u, ?_, hp.mem_iff.1 (List.mem_map.2 ⟨_, hux, rfl⟩)⟩,
    ⟨φ y, ?_, hp.mem_iff.1 (List.mem_map.2 ⟨_, hxy, rfl⟩)⟩⟩
  · exact fun h => hu (hφ _ _ (V_fst hux) (V_snd hux) h)
  · exact fun h => hy (hφ _ _ (V_snd hxy) (V_fst hxy) h)

/-! ### runs -/

/-- `Run G k x`: following the edges from `x`, the first `k` vertices are through vertices. -/
inductive Run (G : Graph) : Nat → Nat → Prop
  | zero (x : Nat) : Run G 0 x
  | succ {k x y : Nat} : Through G x → (x,y) ∈ G → Run G k y → Run G (k+1) x

theorem run_map {G H : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H) {k x : Nat}
    (h : Run G k x) : Run H k (φ x) := by
  induction h with
  | zero x => exact Run.zero _
  | succ ht he _ ih => exact Run.succ (through_map hφ hp ht) (hp.mem_iff.1 (List.mem_map.2 ⟨_, he, rfl⟩)) ih

/-- Through vertices that stay through vertices, with the same edge out, keep their runs. -/
theorem run_mono {G H : Graph} (hT : ∀ v, Through G v → Through H v ∧ ∀ y, (v,y) ∈ G → (v,y) ∈ H) {k x : Nat}
    (h : Run G k x) : Run H k x := by
  induction h with
  | zero x => exact Run.zero _
  | succ ht he _ ih => exact Run.succ (hT _ ht).1 ((hT _ ht).2 _ he) ih

/-- Runs that avoid the new through vertex `z` were there before. -/
theorem run_back {G H : Graph} {z : Nat} (hz : ∀ v, (v,z) ∈ H → ¬ Through H v)
    (hT : ∀ v, v ≠ z → Through H v → Through G v ∧ ∀ y, (v,y) ∈ H → (v,y) ∈ G) {k x : Nat}
    (h : Run H k x) : x ≠ z → Run G k x := by
  induction h with
  | zero x => exact fun _ => Run.zero _
  | succ ht he _ ih =>
    intro hx
    obtain ⟨h1, h2⟩ := hT _ hx ht
    exact Run.succ h1 (h2 _ he) (ih (fun hy => hz _ (hy ▸ he) ht))

theorem run_path {G : Graph} {k x : Nat} (h : Run G k x) :
    ∃ p : Nat → Nat, p 0 = x ∧ ∀ i, i < k → Through G (p i) ∧ (p i, p (i+1)) ∈ G := by
  induction h with
  | zero x => exact ⟨fun _ => x, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @succ k x y ht he _ ih =>
    obtain ⟨p, hp0, hp⟩ := ih
    refine ⟨fun i => match i with | 0 => x | i+1 => p i, rfl, ?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨ht, by simpa only [hp0] using he⟩
    | succ i => exact hp i (by omega)

/-- A run that starts behind a vertex which is not a through vertex is no longer than the number of vertices. -/
theorem run_bounded {G : Graph} {k u x : Nat} (hux : (u,x) ∈ G) (hu : ¬ Through G u) (h : Run G k x) :
    k ≤ (verts G).length := by
  obtain ⟨p, hp0, hp⟩ := run_path h
  have hne : ∀ i j, i < j → j < k → p i ≠ p j := by
    intro i
    induction i with
    | zero =>
      intro j hj hjk heq
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h1 := hp (j+1) hjk
      have h2 := hp j (by omega)
      have h3 : (u, p (j+1)) ∈ G := by rw [← heq, hp0]; exact hux
      exact hu (through_in h1.1 h3 h2.2 ▸ h2.1)
    | succ i ih =>
      intro j hj hjk heq
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h1 := hp (j+1) hjk
      have h2 := hp j (by omega)
      have h3 := hp i (by omega)
      have h4 : (p i, p (j+1)) ∈ G := by rw [← heq]; exact h3.2
      exact ih j (by omega) (by omega) (through_in h1.1 h4 h2.2)
  have hlen := pigeonhole (fun a b : Nat => a = b) (fun a b : Nat => a = b) (verts G) ((List.range k).map p)
    (by
      rw [List.pairwise_map]
      exact (List.pairwise_lt_range).imp_of_mem (fun {a b} _ hb hab => hne a b hab (List.mem_range.1 hb)))
    (by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact ⟨_, mem_verts.2 (V_fst (hp j (List.mem_range.1 hj)).2), rfl⟩)
    (fun a _ b _ n h1 h2 => h1.trans h2.symm)
  rwa [List.length_map, List.length_range] at hlen

/-! ### the unique site with the longest run -/

/-- `s` is the only site whose run (starting at the vertex `x` that belongs to it) has the maximal length. -/
def Champion (Site : Graph → Nat → Nat → Prop) (H : Graph) (s : Nat) : Prop := ∃ k x, Site H s x ∧ Run H k x ∧
  (∀ s' x' j, Site H s' x' → Run H j x' → j ≤ k) ∧ (∀ s' x', Site H s' x' → Run H k x' → s' = s)

theorem champion_iso {Site : Graph → Nat → Nat → Prop}
    (hSite : ∀ {G H : Graph} {φ : Nat → Nat} {s x : Nat}, InjOn φ (V G) → (G.map (ren φ)).Perm H → Site G s x → Site H (φ s) (φ x))
    {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') {s s' : Nat}
    (h : Champion Site H s) (h' : Champion Site H' s') : φ s = s' := by
  obtain ⟨k, x, h1, h2, h3, _⟩ := h
  obtain ⟨k', x', h1', h2', h3', h4'⟩ := h'
  obtain ⟨ψ, hψ, hpψ, _, _⟩ := iso_inverse hφ hp
  have a1 := h3' _ _ _ (hSite hφ hp h1) (run_map hφ hp h2)
  have a2 := h3 _ _ _ (hSite hψ hpψ h1') (run_map hψ hpψ h2')
  have : k = k' := by omega
  subst this
  exact h4' _ _ (hSite hφ hp h1) (run_map hφ hp h2)

/-! ### a loop becomes a looped source: `a→a ⟹ b→a, b→b` -/

def budRule : Rule := ⟨[(0,0)], [(1,0),(1,1)]⟩

/-- `v` has one loop, one edge out (to `y`) and nothing else. -/
def Bud (G : Graph) (v y : Nat) : Prop := degAt G v = 3 ∧ (v,v) ∈ G ∧ y ≠ v ∧ (v,y) ∈ G

theorem bud_map {G H : Graph} {φ : Nat → Nat} {v y : Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H)
    (h : Bud G v y) : Bud H (φ v) (φ y) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨(deg_iso hφ hp (V_fst h2)).2.trans h1, hp.mem_iff.1 (List.mem_map.2 ⟨_, h2, rfl⟩),
    fun h => h3 (hφ _ _ (V_snd h4) (V_fst h4) h), hp.mem_iff.1 (List.mem_map.2 ⟨_, h4, rfl⟩)⟩

theorem bud_not_through {G : Graph} {v y : Nat} (h : Bud G v y) : ¬ Through G v := by
  intro ht; have := h.1; have := ht.1; omega

/-- A bud has only one non-loop edge. -/
theorem bud_out {G : Graph} {v y y' : Nat} (h : Bud G v y) (hy : y' ≠ v) (h2 : (v,y') ∈ G) : y = y' := by
  obtain ⟨hd, hl, hne, hvy⟩ := h
  by_cases heq : y = y'
  · exact heq
  · exfalso
    have p1 := List.perm_cons_erase hl
    have m1 : (v,y) ∈ G.erase (v,v) := (List.mem_erase_of_ne (fun h => hne (congrArg Prod.snd h))).2 hvy
    have p2 := List.perm_cons_erase m1
    have m2 : (v,y') ∈ (G.erase (v,v)).erase (v,y) :=
      (List.mem_erase_of_ne (fun h => heq (congrArg Prod.snd h).symm)).2
        ((List.mem_erase_of_ne (fun h => hy (congrArg Prod.snd h))).2 h2)
    have e : degAt G v = degAt [(v,v)] v + (degAt [(v,y)] v + degAt ((G.erase (v,v)).erase (v,y)) v) := by
      rw [degAt_perm (p1.trans (p2.cons _))]
      rw [show (v,v) :: (v,y) :: (G.erase (v,v)).erase (v,y) = [(v,v)] ++ ([(v,y)] ++ (G.erase (v,v)).erase (v,y)) from rfl,
        degAt_append, degAt_append]
    have := degAt_pos (V_fst m2)
    rw [degAt_singleton, degAt_singleton] at e
    simp only [ite_true] at e this
    omega

theorem budRule_elim {G H : Graph} (h : Step budRule G H) : ∃ C a b, ¬ V G b ∧
    G.Perm (C ++ [(a,a)]) ∧ H.Perm (C ++ [(b,a),(b,b)]) := by
  obtain ⟨C, m, h⟩ := h
  have w1 : V budRule.rhs 1 := ⟨(1,0), by simp [budRule], Or.inl rfl⟩
  have n1 : ¬ V budRule.lhs 1 := by rintro ⟨e, he, hv⟩; simp [budRule] at he; subst he; simp at hv
  exact ⟨C, m 0, m 1, h.new 1 ⟨w1, n1⟩, h.src, h.tgt⟩

theorem budRule_intro {G H C : Graph} {a b : Nat} (hb : ¬ V G b)
    (hs : G.Perm (C ++ [(a,a)])) (ht : H.Perm (C ++ [(b,a),(b,b)])) : Step budRule G H := by
  have ha : V G a := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,a), by simp, Or.inl rfl⟩))
  have h1 : a ≠ b := fun h => hb (h ▸ ha)
  refine step_intro (C := C) (mk4 a b 0 0) [0] [1] (by decide) (by decide) (by decide) ?_ ?_ hs ht
  · intro x hx y hy hxy
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [mk4] at hxy ⊢ <;> omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hb

def HasBud (G : Graph) : Prop := ∃ v y, Bud G v y

/-- **The scheduler for the bud rule** (Table 1 of the paper): at the loop of a bud with the longest run, if there is a
    bud; otherwise at any loop. -/
def BudMove (G H : Graph) : Prop := ∃ C a b, ¬ V G b ∧ G.Perm (C ++ [(a,a)]) ∧ H.Perm (C ++ [(b,a),(b,b)]) ∧
  (HasBud G → ∃ y k, Bud G a y ∧ Run G k y ∧ ∀ v y' j, Bud G v y' → Run G j y' → j ≤ k)

theorem budRule_total {G : Graph} (hG : Active budRule G) : ∃ H, BudMove G H := by
  obtain ⟨H0, h0⟩ := hG
  obtain ⟨C0, a0, b0, hb0, hs0, ht0⟩ := budRule_elim h0
  by_cases hB : HasBud G
  · obtain ⟨v0, y0, hv0⟩ := hB
    obtain ⟨k, ⟨v, y, hv, hr⟩, hmax⟩ := exists_max (P := fun k => ∃ v y, Bud G v y ∧ Run G k y)
      ⟨0, v0, y0, hv0, Run.zero _⟩ (verts G).length
      (by rintro n ⟨v, y, hv, hr⟩; exact run_bounded hv.2.2.2 (bud_not_through hv) hr)
    have hc : ¬ V G (top G) := fun h => by have := lt_top h; omega
    exact ⟨_, G.erase (v,v), v, top G, hc, (List.perm_cons_erase hv.2.1).trans (List.perm_append_comm (l₁ := [_])),
      List.Perm.refl _, fun _ => ⟨y, k, hv, hr, fun v' y' j h1 h2 => hmax j ⟨v', y', h1, h2⟩⟩⟩
  · exact ⟨H0, C0, a0, b0, hb0, hs0, ht0, fun h => absurd h hB⟩

/-- After a permitted move the new vertex is the unique bud with the longest run. -/
theorem budMove_champion {G H C : Graph} {a b : Nat} (hb : ¬ V G b) (hs : G.Perm (C ++ [(a,a)]))
    (ht : H.Perm (C ++ [(b,a),(b,b)]))
    (hm : HasBud G → ∃ y k, Bud G a y ∧ Run G k y ∧ ∀ v y' j, Bud G v y' → Run G j y' → j ≤ k) :
    Champion Bud H b ∧ Bud H b a := by
  have aG : V G a := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,a), by simp, Or.inl rfl⟩))
  have nab : a ≠ b := fun h => hb (h ▸ aG)
  have nba : b ≠ a := fun h => nab h.symm
  have cC : ∀ v, V C v → V G v := fun v hv => (V_perm hs).2 (V_append.2 (Or.inl hv))
  have bC : ¬ V C b := fun h => hb (cC b h)
  have mem : ∀ e, e ∈ H → e ∈ C ∨ e = (b,a) ∨ e = (b,b) := by intro e he; simpa using ht.mem_iff.1 he
  have dG : ∀ v, degAt G v = degAt C v + (if a = v then 2 else 0) := by
    intro v; rw [degAt_perm hs, degAt_append, degAt_singleton]; split <;> omega
  have dH : ∀ v, degAt H v = degAt C v + ((if b = v then 3 else 0) + (if a = v then 1 else 0)) := by
    intro v; rw [degAt_perm ht, degAt_append, degAt_two]; simp only; split <;> split <;> omega
  have mba : (b,a) ∈ H := ht.mem_iff.2 (by simp)
  have hbud : Bud H b a := by
    refine ⟨?_, ht.mem_iff.2 (by simp), nab, mba⟩
    rw [dH, degAt_eq_zero bC]; simp [nab]
  have bNT : ¬ Through H b := bud_not_through hbud
  -- the edges into `a`: only from `b`, once `a` is a through vertex
  have inC : ∀ v w, v ≠ b → (v,w) ∈ H → (v,w) ∈ C := by
    intro v w hv h
    rcases mem _ h with h | h | h
    · exact h
    · exact absurd (congrArg Prod.fst h) hv
    · exact absurd (congrArg Prod.fst h) hv
  have CG : ∀ e, e ∈ C → e ∈ G := fun e he => hs.mem_iff.2 (List.mem_append.2 (Or.inl he))
  have CH : ∀ e, e ∈ C → e ∈ H := fun e he => ht.mem_iff.2 (List.mem_append.2 (Or.inl he))
  -- through vertices other than `a` are the same in `G` and `H`
  have backT : ∀ v, v ≠ a → Through H v → Through G v ∧ ∀ y, (v,y) ∈ H → (v,y) ∈ G := by
    rintro v hva ⟨hd, ⟨u, hu, huv⟩, ⟨y, hy, hvy⟩⟩
    have hvb : v ≠ b := fun h => bNT (h ▸ ⟨hd, ⟨u, hu, huv⟩, ⟨y, hy, hvy⟩⟩)
    have hav : ¬ a = v := fun h => hva h.symm
    have hbv : ¬ b = v := fun h => hvb h.symm
    refine ⟨⟨?_, ⟨u, hu, ?_⟩, ⟨y, hy, CG _ (inC _ _ hvb hvy)⟩⟩, fun y hy => CG _ (inC _ _ hvb hy)⟩
    · rw [dH] at hd; rw [dG]; simp only [hav, hbv, ite_false] at hd ⊢; omega
    · rcases mem _ huv with h | h | h
      · exact CG _ h
      · exact absurd (congrArg Prod.snd h) hva
      · exact absurd (congrArg Prod.snd h) hvb
  -- a bud of `H` other than `b` is a bud of `G`
  have backB : ∀ v y, v ≠ b → Bud H v y → Bud G v y := by
    rintro v y hvb ⟨hd, hl, hy, hvy⟩
    have hbv : ¬ b = v := fun h => hvb h.symm
    have hlC := inC _ _ hvb hl
    have hvyC := inC _ _ hvb hvy
    have hva : v ≠ a := by
      intro h; subst h
      -- `a` would have a loop, an edge out and the edge from `b`
      have p1 := List.perm_cons_erase hlC
      have m1 : (v,y) ∈ C.erase (v,v) := (List.mem_erase_of_ne (fun h => hy (congrArg Prod.snd h))).2 hvyC
      have e1 : degAt C v = degAt [(v,v)] v + degAt (C.erase (v,v)) v := by
        rw [degAt_perm p1, show (v,v) :: C.erase (v,v) = [(v,v)] ++ C.erase (v,v) from rfl, degAt_append]
      have := degAt_pos (V_fst m1)
      rw [degAt_singleton] at e1
      rw [dH] at hd
      simp only [ite_true, hbv, ite_false] at e1 hd this
      omega
    have hav : ¬ a = v := fun h => hva h.symm
    refine ⟨?_, CG _ hlC, hy, CG _ hvyC⟩
    rw [dH] at hd; rw [dG]; simp only [hav, hbv, ite_false] at hd ⊢; omega
  by_cases hB : HasBud G
  · obtain ⟨y, k, hay, hr, hmax⟩ := hm hB
    obtain ⟨hd, hl, hya, hayG⟩ := hay
    have hayC : (a,y) ∈ C := by
      rcases List.mem_append.1 (hs.mem_iff.1 hayG) with h | h
      · exact h
      · exact absurd (congrArg Prod.snd (List.mem_singleton.1 h)) hya
    have aT : Through H a := by
      refine ⟨?_, ⟨b, nba, mba⟩, ⟨y, hya, CH _ hayC⟩⟩
      rw [dG] at hd; rw [dH]; simp only [ite_true, nba, ite_false] at hd ⊢; omega
    -- all through vertices of `G` survive
    have fwd : ∀ v, Through G v → Through H v ∧ ∀ y, (v,y) ∈ G → (v,y) ∈ H := by
      rintro v ⟨hd', ⟨u, hu, huv⟩, ⟨w, hw, hvw⟩⟩
      have hva : v ≠ a := by intro h; subst h; omega
      have hvb : v ≠ b := fun h => hb (h ▸ V_fst hvw)
      have hav : ¬ a = v := fun h => hva h.symm
      have hbv : ¬ b = v := fun h => hvb h.symm
      have GH : ∀ e, e ∈ G → e ≠ (a,a) → e ∈ H := by
        intro e he hne
        rcases List.mem_append.1 (hs.mem_iff.1 he) with h | h
        · exact CH _ h
        · exact absurd (List.mem_singleton.1 h) hne
      refine ⟨⟨?_, ⟨u, hu, GH _ huv (fun h => hva (congrArg Prod.snd h))⟩, ⟨w, hw, GH _ hvw (fun h => hva (congrArg Prod.fst h))⟩⟩,
        fun y hy => GH _ hy (fun h => hva (congrArg Prod.fst h))⟩
      rw [dG] at hd'; rw [dH]; simp only [hav, hbv, ite_false] at hd' ⊢; omega
    have hrH : Run H (k+1) a := Run.succ aT (CH _ hayC) (run_mono fwd hr)
    have hz : ∀ v, (v,a) ∈ H → ¬ Through H v := by
      intro v hv; rw [← through_in aT mba hv]; exact bNT
    have others : ∀ v y' j, v ≠ b → Bud H v y' → Run H j y' → j ≤ k := by
      intro v y' j hvb hv hj
      have hv' := backB v y' hvb hv
      have : y' ≠ a := by
        intro h
        have := through_in aT mba (h ▸ hv.2.2.2)
        exact hvb this.symm
      exact hmax v y' j hv' (run_back hz backT hj this)
    refine ⟨⟨k+1, a, hbud, hrH, ?_, ?_⟩, hbud⟩
    · intro v y' j hv hj
      by_cases hvb : v = b
      · subst hvb
        have := bud_out hbud hv.2.2.1 hv.2.2.2
        subst this
        -- the run of `a` cannot be longer
        cases hj with
        | zero => omega
        | succ ht he hj' =>
          have := through_out ht he (CH _ hayC)
          subst this
          have := hmax a _ _ ⟨hd, hl, hya, hayG⟩ (run_back hz backT hj' hya)
          omega
      · have := others v y' j hvb hv hj; omega
    · intro v y' hv hj
      by_cases hvb : v = b
      · exact hvb
      · have := others v y' _ hvb hv hj; omega
  · have only : ∀ v y, Bud H v y → v = b := by
      intro v y hv
      by_cases hvb : v = b
      · exact hvb
      · exact absurd ⟨v, y, backB v y hvb hv⟩ hB
    refine ⟨⟨0, a, hbud, Run.zero _, ?_, fun v y hv _ => only v y hv⟩, hbud⟩
    intro v y j hv hj
    have h1 := only v y hv; subst h1
    have h2 := bud_out hbud hv.2.2.1 hv.2.2.2; subst h2
    cases hj with
    | zero => exact Nat.le_refl _
    | @succ k' _ w ht he _ =>
      exfalso
      -- then `a` was a bud in `G`
      apply hB
      have haw : a ≠ w := fun h => through_noloop ht (by rw [← h] at he; exact he)
      have heC := inC _ _ nab he
      refine ⟨a, w, ?_, hs.mem_iff.2 (by simp), fun h => haw h.symm, CG _ heC⟩
      have := ht.1
      rw [dH] at this; rw [dG]; simp only [ite_true, nba, ite_false] at this ⊢; omega

theorem budRule_table : ReversibleUnder budRule BudMove := by
  refine reversibleUnder BudMove (fun G H ⟨C, a, b, h1, h2, h3, _⟩ => budRule_intro h1 h2 h3) (fun G hG => budRule_total hG) ?_
  rintro G G' H H' ⟨C, a, b, hb, hs, ht, hm⟩ ⟨C', a', b', hb', hs', ht', hm'⟩ ⟨φ, hφ, hp⟩
  obtain ⟨c1, bud1⟩ := budMove_champion hb hs ht hm
  obtain ⟨c1', bud1'⟩ := budMove_champion hb' hs' ht' hm'
  have eb : φ b = b' := champion_iso (fun h1 h2 h3 => bud_map h1 h2 h3) hφ hp c1 c1'
  have bud2 := bud_map hφ hp bud1
  rw [eb] at bud2
  have ea : φ a = a' := (bud_out bud1' bud2.2.2.1 bud2.2.2.2).symm
  have hC : (C.map (ren φ)).Perm C' := by
    have h1 := (hp.symm.trans (ht.map (ren φ))).symm.trans ht'
    rw [List.map_append] at h1
    simp only [List.map_cons, List.map_nil, ren, ea, eb] at h1
    exact (List.perm_append_right_iff _).1 h1
  have sub : ∀ v, V G v → V H v := by
    intro v hv
    rcases V_append.1 ((V_perm hs).1 hv) with h | ⟨e, he, h⟩
    · exact (V_perm ht).2 (V_append.2 (Or.inl h))
    · simp only [List.mem_singleton] at he; subst he
      have : V H a := V_snd bud1.2.2.2
      rcases h with h | h <;> exact h ▸ this
  refine ⟨φ, fun x y hx hy => hφ x y (sub x hx) (sub y hy), ?_⟩
  have h2 := hs.map (ren φ)
  rw [List.map_append] at h2
  simp only [List.map_cons, List.map_nil, ren, ea] at h2
  exact h2.trans ((hC.append_right _).trans hs'.symm)

theorem budRule_reversible : ∃ s : Scheduler budRule, s.Reversible := budRule_table.exists

end Sched
