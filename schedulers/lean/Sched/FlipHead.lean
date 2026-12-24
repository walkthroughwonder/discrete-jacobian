/-
  Sched/FlipHead.lean -- `a→b ⟹ b→a, b→c` with `c` new: turn an edge around and hang a sink-leaf
  on its old head.  The scheduler:
   (1) if there is a sink-leaf: turn a sink-leaf edge, at the end of the longest tail
       `v ← w₁ ← ... ← wₖ → leaf`, which makes this tail one longer;
   (P) otherwise, if some vertex has edges in but none out, turn an edge into such a vertex;
   (N) otherwise turn an edge whose tail has the largest in-degree among all tails.
-/
import Sched.Run
namespace Sched

def flipHead : Rule := ⟨[(0,1)], [(1,0),(1,2)]⟩

theorem flipHead_elim {G H : Graph} (h : Step flipHead G H) : ∃ C a b c, a ≠ b ∧ ¬ V G c ∧
    G.Perm (C ++ [(a,b)]) ∧ H.Perm (C ++ [(b,a),(b,c)]) := by
  obtain ⟨C, m, h⟩ := h
  have v0 : flipHead.var 0 := Or.inl ⟨(0,1), by simp [flipHead], Or.inl rfl⟩
  have v1 : flipHead.var 1 := Or.inl ⟨(0,1), by simp [flipHead], Or.inr rfl⟩
  have w2 : V flipHead.rhs 2 := ⟨(1,2), by simp [flipHead], Or.inr rfl⟩
  have n2 : ¬ V flipHead.lhs 2 := by rintro ⟨e, he, hv⟩; simp [flipHead] at he; subst he; simp at hv
  exact ⟨C, m 0, m 1, m 2, fun hh => absurd (h.inj _ _ v0 v1 hh) (by omega), h.new 2 ⟨w2, n2⟩, h.src, h.tgt⟩

theorem flipHead_intro {G H C : Graph} {a b c : Nat} (hab : a ≠ b) (hc : ¬ V G c)
    (hs : G.Perm (C ++ [(a,b)])) (ht : H.Perm (C ++ [(b,a),(b,c)])) : Step flipHead G H := by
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

/-- `w` has two edges, both out: one to a sink-leaf `c`, the other to `y`. -/
def ForkAt (G : Graph) (w y c : Nat) : Prop :=
  degAt G w = 2 ∧ (w,y) ∈ G ∧ (w,c) ∈ G ∧ y ≠ c ∧ y ≠ w ∧ c ≠ w ∧ degAt G c = 1
def Fork (G : Graph) (w y : Nat) : Prop := ∃ c, ForkAt G w y c

theorem fork_map {G H : Graph} {φ : Nat → Nat} {w y : Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H)
    (h : Fork G w y) : Fork H (φ w) (φ y) := by
  obtain ⟨c, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have Vw : V G w := V_fst h2
  have Vy : V G y := V_snd h2
  have Vc : V G c := V_snd h3
  exact ⟨φ c, (deg_iso hφ hp Vw).2.trans h1, hp.mem_iff.1 (List.mem_map.2 ⟨_, h2, rfl⟩), hp.mem_iff.1 (List.mem_map.2 ⟨_, h3, rfl⟩),
    fun h => h4 (hφ _ _ Vy Vc h), fun h => h5 (hφ _ _ Vy Vw h), fun h => h6 (hφ _ _ Vc Vw h), (deg_iso hφ hp Vc).2.trans h7⟩

/-- A fork has no edge in, and its two edges are the only ones out. -/
theorem fork_facts {G : Graph} {w y c : Nat} (h : ForkAt G w y c) :
    (∀ u, (u,w) ∉ G) ∧ ∀ v, (w,v) ∈ G → v = y ∨ v = c := by
  obtain ⟨hd, hy, hc, hyc, hyw, hcw, _⟩ := h
  have p1 := List.perm_cons_erase hy
  have m1 : (w,c) ∈ G.erase (w,y) := (List.mem_erase_of_ne (fun h => hyc (congrArg Prod.snd h).symm)).2 hc
  have p2 := List.perm_cons_erase m1
  have e : degAt G w = degAt [(w,y)] w + (degAt [(w,c)] w + degAt ((G.erase (w,y)).erase (w,c)) w) := by
    rw [degAt_perm (p1.trans (p2.cons _))]
    rw [show (w,y) :: (w,c) :: (G.erase (w,y)).erase (w,c) = [(w,y)] ++ ([(w,c)] ++ (G.erase (w,y)).erase (w,c)) from rfl,
      degAt_append, degAt_append]
  rw [degAt_singleton, degAt_singleton] at e
  simp only [ite_true, hyw, hcw, ite_false] at e
  have h0 : ¬ V ((G.erase (w,y)).erase (w,c)) w := fun h => by have := degAt_pos h; omega
  constructor
  · intro u hu
    apply h0
    have h1 : (u,w) ≠ (w,y) := fun h => hyw (congrArg Prod.snd h).symm
    have h2 : (u,w) ≠ (w,c) := fun h => hcw (congrArg Prod.snd h).symm
    exact V_snd ((List.mem_erase_of_ne h2).2 ((List.mem_erase_of_ne h1).2 hu))
  · intro v hv
    by_cases h1 : v = y
    · exact Or.inl h1
    · by_cases h2 : v = c
      · exact Or.inr h2
      · exfalso; apply h0
        exact V_fst ((List.mem_erase_of_ne (fun h => h2 (congrArg Prod.snd h))).2
          ((List.mem_erase_of_ne (fun h => h1 (congrArg Prod.snd h))).2 hv))

theorem fork_not_through {G : Graph} {w y : Nat} (h : Fork G w y) : ¬ Through G w := by
  obtain ⟨c, h⟩ := h
  rintro ⟨_, ⟨u, _, hu⟩, _⟩
  exact (fork_facts h).1 u hu

def HasFork (G : Graph) : Prop := ∃ w y, Fork G w y
def ind (G : Graph) (v : Nat) : Nat := G.countP (fun e => e.2 == v)
def TailV (G : Graph) (v : Nat) : Prop := ∃ w, w ≠ v ∧ (v,w) ∈ G
def PureSink (G : Graph) (v : Nat) : Prop := Head G v ∧ ¬ TailV G v

theorem ind_map {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') {v : Nat}
    (hv : V H v) : ind H' (φ v) = ind H v := by
  unfold ind; rw [← hp.countP_eq, countP_map_ren_snd hφ hv H (fun _ h => h)]

def HeadData (G H C : Graph) (a b c : Nat) : Prop := a ≠ b ∧ ¬ V G c ∧ G.Perm (C ++ [(a,b)]) ∧ H.Perm (C ++ [(b,a),(b,c)])

/-- moves of case (1) -/
def HMove1 (G H : Graph) : Prop := ∃ C a b c, HeadData G H C a b c ∧ degAt G b = 1 ∧
  (HasFork G → ∃ y k, ForkAt G a y b ∧ Run G k y ∧ ∀ w y' j, Fork G w y' → Run G j y' → j ≤ k)
/-- moves of cases (P) and (N) -/
def HMove2 (G H : Graph) : Prop := ∃ C a b c, HeadData G H C a b c ∧
  ((∃ u, PureSink G u) → PureSink G b) ∧ ((¬ ∃ u, PureSink G u) → TailV G a ∧ ∀ v, TailV G v → ind G v ≤ ind G a)

/-- **The scheduler for the rule that turns an edge and adds a leaf at its old head** (Table 1 of the paper):
    if there is a fork, act at a fork `a` with the longest run, `b` being its sink-leaf; otherwise, if there is a
    sink-leaf, act at a sink-leaf `b`; otherwise, if some vertex has edges in but none out, act at such a vertex `b`;
    otherwise act at an edge `ab` whose tail `a` has the largest in-degree.  A fork has a sink-leaf, so the first two
    lines are the case `HasSink`.  (Edges are non-loop edges, the in-degree counts loops.) -/
def HeadMove (G H : Graph) : Prop := ∃ C a b c, HeadData G H C a b c ∧
  (HasFork G → ∃ y k, ForkAt G a y b ∧ Run G k y ∧ ∀ w y' j, Fork G w y' → Run G j y' → j ≤ k) ∧
  (¬ HasFork G → HasSink G → degAt G b = 1) ∧
  (¬ HasSink G → (∃ u, PureSink G u) → PureSink G b) ∧
  (¬ HasSink G → (¬ ∃ u, PureSink G u) → ∀ v, TailV G v → ind G v ≤ ind G a)

/-- what the comparison of results uses -/
def HeadRel (G H : Graph) : Prop := Step flipHead G H ∧ (HasSink G → HMove1 G H) ∧ (¬ HasSink G → HMove2 G H)

theorem hasSink_of_fork {G : Graph} : HasFork G → HasSink G := fun ⟨w, _, c, h⟩ => ⟨w, leaves_pos.2 ⟨c, h.2.2.1, h.2.2.2.2.2.2⟩⟩

theorem HeadMove.rel {G H : Graph} : HeadMove G H → HeadRel G H := by
  rintro ⟨C, a, b, c, hd, h1, h2, h3, h4⟩
  have m0 : (a,b) ∈ G := hd.2.2.1.mem_iff.2 (by simp)
  refine ⟨flipHead_intro hd.1 hd.2.1 hd.2.2.1 hd.2.2.2, fun hS => ⟨C, a, b, c, hd, ?_, h1⟩, fun hS => ⟨C, a, b, c, hd, h3 hS, fun hP =>
    ⟨⟨b, fun h => hd.1 h.symm, m0⟩, h4 hS hP⟩⟩⟩
  by_cases hF : HasFork G
  · obtain ⟨y, k, hf, _⟩ := h1 hF
    exact hf.2.2.2.2.2.2
  · exact h2 hF hS

theorem flipHead_total {G : Graph} (hG : Active flipHead G) : ∃ H, HeadMove G H := by
  obtain ⟨H0, h0⟩ := hG
  obtain ⟨C0, a0, b0, c0, hab0, hc0, hs0, _⟩ := flipHead_elim h0
  have hc : ¬ V G (top G) := fun h => by have := lt_top h; omega
  have split : ∀ {x y : Nat}, (x,y) ∈ G → G.Perm (G.erase (x,y) ++ [(x,y)]) := fun h =>
    (List.perm_cons_erase h).trans (List.perm_append_comm (l₁ := [_]))
  have m0 : (a0,b0) ∈ G := hs0.mem_iff.2 (by simp)
  by_cases hF : HasFork G
  · have hS := hasSink_of_fork hF
    obtain ⟨w0, y0, hw0⟩ := hF
    obtain ⟨k, ⟨w, y, ⟨b, hw⟩, hr⟩, hmax⟩ := exists_max (P := fun k => ∃ w y, Fork G w y ∧ Run G k y)
      ⟨0, w0, y0, hw0, Run.zero _⟩ (verts G).length
      (by rintro n ⟨w, y, hw, hr⟩; obtain ⟨c, hc⟩ := hw; exact run_bounded hc.2.1 (fork_not_through ⟨c, hc⟩) hr)
    have hwb : w ≠ b := fun h => hw.2.2.2.2.2.1 h.symm
    exact ⟨_, _, w, b, _, ⟨hwb, hc, split hw.2.2.1, List.Perm.refl _⟩,
      fun _ => ⟨y, k, hw, hr, fun w' y' j h1 h2 => hmax j ⟨w', y', h1, h2⟩⟩, fun h => absurd ⟨w0, y0, hw0⟩ h,
      fun h => absurd hS h, fun h => absurd hS h⟩
  · by_cases hS : HasSink G
    · obtain ⟨a, ha⟩ := hS
      obtain ⟨b, hb, hdb⟩ := leaves_pos.1 ha
      have hab : a ≠ b := by intro h; subst h; have := edge_loop_deg hb; omega
      exact ⟨_, _, a, b, _, ⟨hab, hc, split hb, List.Perm.refl _⟩, fun h => absurd h hF, fun _ _ => hdb,
        fun h => absurd ⟨a, ha⟩ h, fun h => absurd ⟨a, ha⟩ h⟩
    · by_cases hP : ∃ u, PureSink G u
      · obtain ⟨b, hb⟩ := hP
        obtain ⟨a, hab, ha⟩ := hb.1
        exact ⟨_, _, a, b, _, ⟨hab, hc, split ha, List.Perm.refl _⟩, fun h => absurd h hF, fun _ h => absurd h hS,
          fun _ _ => hb, fun _ h => absurd ⟨b, hb⟩ h⟩
      · obtain ⟨n, ⟨a, ⟨b, hba, hb⟩, hn⟩, hmax⟩ := exists_max (P := fun n => ∃ v, TailV G v ∧ ind G v = n)
          ⟨_, a0, ⟨b0, fun h => hab0 h.symm, m0⟩, rfl⟩ G.length (by rintro n ⟨v, _, rfl⟩; exact List.countP_le_length)
        exact ⟨_, _, a, b, _, ⟨fun h => hba h.symm, hc, split hb, List.Perm.refl _⟩, fun h => absurd h hF, fun _ h => absurd h hS,
          fun _ h => absurd h hP, fun _ _ v hv => by have := hmax _ ⟨v, hv, rfl⟩; omega⟩

/-- Facts shared by all moves. -/
theorem head_common {G H C : Graph} {a b c : Nat} (h : HeadData G H C a b c) :
    a ≠ c ∧ b ≠ c ∧ (∀ v, V C v → V G v) ∧ (∀ e, e ∈ C → e ∈ G) ∧ (∀ e, e ∈ C → e ∈ H) ∧ (a,b) ∈ G ∧ (b,a) ∈ H ∧ (b,c) ∈ H ∧
    (∀ y, y ≠ c → degAt H y = degAt G y + (if b = y then 1 else 0)) ∧ degAt H c = 1 ∧
    (∀ e, e ∈ H → e ∈ C ∨ e = (b,a) ∨ e = (b,c)) := by
  obtain ⟨hab, hc, hs, ht⟩ := h
  have aG : V G a := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inl rfl⟩))
  have bG : V G b := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inr rfl⟩))
  have nac : a ≠ c := fun h => hc (h ▸ aG)
  have nbc : b ≠ c := fun h => hc (h ▸ bG)
  have cC : ∀ v, V C v → V G v := fun v hv => (V_perm hs).2 (V_append.2 (Or.inl hv))
  refine ⟨nac, nbc, cC, fun e he => hs.mem_iff.2 (List.mem_append.2 (Or.inl he)), fun e he => ht.mem_iff.2 (List.mem_append.2 (Or.inl he)),
    hs.mem_iff.2 (by simp), ht.mem_iff.2 (by simp), ht.mem_iff.2 (by simp), ?_, ?_, fun e he => by simpa using ht.mem_iff.1 he⟩
  · intro y hy
    have hy' : ¬ c = y := fun h => hy h.symm
    rw [degAt_perm ht, degAt_perm hs, degAt_append, degAt_append, degAt_two, degAt_singleton]
    simp only [hy', ite_false]; omega
  · rw [degAt_perm ht, degAt_append, degAt_eq_zero (fun h => hc (cC _ h)), degAt_two]; simp [nac, nbc]

/-- After a move of case (1) the old leaf is the unique fork with the longest run. -/
theorem hmove1_champion {G H C : Graph} {a b c : Nat} (h : HeadData G H C a b c) (hb1 : degAt G b = 1)
    (hm : HasFork G → ∃ y k, ForkAt G a y b ∧ Run G k y ∧ ∀ w y' j, Fork G w y' → Run G j y' → j ≤ k) :
    Champion Fork H b ∧ ForkAt H b a c := by
  obtain ⟨nac, nbc, cC, CG, CH, mab, mba, mbc, dH, dc, mem⟩ := head_common h
  obtain ⟨hab, hc, hs, ht⟩ := h
  have nba : b ≠ a := fun h => hab h.symm
  have bC : ¬ V C b := by
    intro hv
    have h1 := degAt_perm hs b
    rw [degAt_append, degAt_singleton] at h1
    have h2 := degAt_pos hv
    simp at h1; omega
  have hcC : ¬ V C c := fun h => hc (cC _ h)
  have db : degAt H b = 2 := by rw [dH b nbc]; simp [hb1]
  have hf : ForkAt H b a c := ⟨db, mba, mbc, nac, hab, nbc.symm, dc⟩
  have bNT : ¬ Through H b := fork_not_through ⟨c, hf⟩
  have inC : ∀ v w, v ≠ b → (v,w) ∈ H → (v,w) ∈ C := by
    intro v w hv h
    rcases mem _ h with h | h | h
    · exact h
    · exact absurd (congrArg Prod.fst h) hv
    · exact absurd (congrArg Prod.fst h) hv
  have cNT : ¬ Through H c := fun h => by have := h.1; omega
  -- a fork of `H` other than `b` is a fork of `G`
  have backF : ∀ w y, w ≠ b → Fork H w y → Fork G w y := by
    rintro w y hwb ⟨c', hw⟩
    obtain ⟨hd, h1, h2, h3, h4, h5, h6⟩ := hw
    have e1 := inC _ _ hwb h1
    have e2 := inC _ _ hwb h2
    have hwc : w ≠ c := fun h => hcC (h ▸ V_fst e1)
    have hbw : ¬ b = w := fun h => hwb h.symm
    have hc'c : c' ≠ c := fun h => hcC (h ▸ V_snd e2)
    have hc'b : ¬ b = c' := fun h => bC (h ▸ V_snd e2)
    refine ⟨c', ?_, CG _ e1, CG _ e2, h3, h4, h5, ?_⟩
    · rw [dH w hwc] at hd; simpa only [hbw, ite_false, Nat.add_zero] using hd
    · rw [dH c' hc'c] at h6; simpa only [hc'b, ite_false, Nat.add_zero] using h6
  have backT : ∀ v, v ≠ a → Through H v → Through G v ∧ ∀ y, (v,y) ∈ H → (v,y) ∈ G := by
    rintro v hva hv
    have hvb : v ≠ b := fun h => bNT (h ▸ hv)
    have hvc : v ≠ c := fun h => cNT (h ▸ hv)
    obtain ⟨hd, ⟨u, hu, huv⟩, ⟨y, hy, hvy⟩⟩ := hv
    have hbv : ¬ b = v := fun h => hvb h.symm
    refine ⟨⟨?_, ⟨u, hu, ?_⟩, ⟨y, hy, CG _ (inC _ _ hvb hvy)⟩⟩, fun y hy => CG _ (inC _ _ hvb hy)⟩
    · rw [dH v hvc] at hd; simpa only [hbv, ite_false, Nat.add_zero] using hd
    · rcases mem _ huv with h | h | h
      · exact CG _ h
      · exact absurd (congrArg Prod.snd h) hva
      · exact absurd (congrArg Prod.snd h) hvc
  by_cases hF : HasFork G
  · obtain ⟨y, k, hfa, hr, hmax⟩ := hm hF
    have hfa' := hfa
    obtain ⟨hd, hay, _, hyb, hya, _, _⟩ := hfa'
    have hayC : (a,y) ∈ C := by
      rcases List.mem_append.1 (hs.mem_iff.1 hay) with h | h
      · exact h
      · exact absurd (congrArg Prod.snd (List.mem_singleton.1 h)) hyb
    have aT : Through H a := by
      refine ⟨?_, ⟨b, nba, mba⟩, ⟨y, hya, CH _ hayC⟩⟩
      rw [dH a nac]; simp only [nba, ite_false]; exact hd
    have aNT : ¬ Through G a := fork_not_through ⟨b, hfa⟩
    have fwd : ∀ v, Through G v → Through H v ∧ ∀ y, (v,y) ∈ G → (v,y) ∈ H := by
      rintro v hv
      have hva : v ≠ a := fun h => aNT (h ▸ hv)
      obtain ⟨hd', ⟨u, hu, huv⟩, ⟨w, hw, hvw⟩⟩ := hv
      have hvb : v ≠ b := by intro h; subst h; omega
      have hvc : v ≠ c := fun h => hc (h ▸ V_fst hvw)
      have hbv : ¬ b = v := fun h => hvb h.symm
      have GH : ∀ e, e ∈ G → e ≠ (a,b) → e ∈ H := by
        intro e he hne
        rcases List.mem_append.1 (hs.mem_iff.1 he) with h | h
        · exact CH _ h
        · exact absurd (List.mem_singleton.1 h) hne
      refine ⟨⟨?_, ⟨u, hu, GH _ huv (fun h => hvb (congrArg Prod.snd h))⟩, ⟨w, hw, GH _ hvw (fun h => hva (congrArg Prod.fst h))⟩⟩,
        fun y hy => GH _ hy (fun h => hva (congrArg Prod.fst h))⟩
      rw [dH v hvc]; simp only [hbv, ite_false]; exact hd'
    have hz : ∀ v, (v,a) ∈ H → ¬ Through H v := by
      intro v hv; rw [← through_in aT mba hv]; exact bNT
    refine ⟨⟨k+1, a, ⟨c, hf⟩, Run.succ aT (CH _ hayC) (run_mono fwd hr), ?_, ?_⟩, hf⟩
    · intro w y' j hw hj
      by_cases hwb : w = b
      · subst hwb
        obtain ⟨c', hw⟩ := hw
        rcases (fork_facts hf).2 y' hw.2.1 with h | h
        · subst h
          cases hj with
          | zero => omega
          | succ ht' he hj' =>
            have := through_out ht' he (CH _ hayC)
            subst this
            have := hmax _ _ _ ⟨w, hfa⟩ (run_back hz backT hj' hya)
            omega
        · subst h
          cases hj with
          | zero => omega
          | succ ht' _ _ => exact absurd ht' cNT
      · have hw' := backF w y' hwb hw
        have hy'a : y' ≠ a := by
          intro h
          obtain ⟨c', hw⟩ := hw
          have := through_in aT mba (h ▸ hw.2.1)
          exact hwb this.symm
        have := hmax w y' j hw' (run_back hz backT hj hy'a)
        omega
    · intro w y' hw hj
      by_cases hwb : w = b
      · exact hwb
      · exfalso
        have hw' := backF w y' hwb hw
        have hy'a : y' ≠ a := by
          intro h
          obtain ⟨c', hw⟩ := hw
          have := through_in aT mba (h ▸ hw.2.1)
          exact hwb this.symm
        have := hmax w y' _ hw' (run_back hz backT hj hy'a)
        omega
  · have only : ∀ w y, Fork H w y → w = b := by
      intro w y hw
      by_cases hwb : w = b
      · exact hwb
      · exact absurd ⟨w, y, backF w y hwb hw⟩ hF
    refine ⟨⟨0, a, ⟨c, hf⟩, Run.zero _, ?_, fun w y hw _ => only w y hw⟩, hf⟩
    intro w y j hw hj
    have h1 := only w y hw; subst h1
    obtain ⟨c', hw⟩ := hw
    rcases (fork_facts hf).2 y hw.2.1 with h | h
    · subst h
      cases hj with
      | zero => exact Nat.le_refl _
      | @succ k' _ v ht' he _ =>
        exfalso
        apply hF
        -- then `a` was a fork in `G`, with the old leaf `b`
        have hav : v ≠ y := fun h => through_noloop ht' (by rw [h] at he; exact he)
        have heC := inC _ _ hab he
        have hvb : v ≠ w := fun h => bC (h ▸ V_snd heC)
        refine ⟨y, v, w, ?_, CG _ heC, mab, hvb, hav, nba, hb1⟩
        have := ht'.1
        rw [dH y nac] at this; simpa only [nba, ite_false, Nat.add_zero] using this
    · subst h
      cases hj with
      | zero => exact Nat.le_refl _
      | succ ht' _ _ => exact absurd ht' cNT

/-- In cases (P) and (N) every sink-leaf of the result hangs on `b`, and there is no fork. -/
theorem hmove2_facts {G H C : Graph} {a b c : Nat} (hS : ¬ HasSink G) (h : HeadData G H C a b c) :
    (∀ x y, (x,y) ∈ H → degAt H y = 1 → x = b ∧ (y = a ∨ y = c)) ∧ ¬ HasFork H := by
  obtain ⟨nac, nbc, cC, CG, CH, mab, mba, mbc, dH, dc, mem⟩ := head_common h
  obtain ⟨hab, hc, hs, ht⟩ := h
  have f1 : ∀ x y, (x,y) ∈ H → degAt H y = 1 → x = b ∧ (y = a ∨ y = c) := by
    intro x y hxy hy
    rcases mem _ hxy with h | h | h
    · exfalso
      have hyc : y ≠ c := fun hh => hc (hh ▸ cC _ (V_snd h))
      rw [dH y hyc] at hy
      have h1 : 0 < degAt G y := degAt_pos (V_snd (CG _ h))
      exact hS ⟨x, leaves_pos.2 ⟨y, CG _ h, by omega⟩⟩
    · exact ⟨congrArg Prod.fst h, Or.inl (congrArg Prod.snd h)⟩
    · exact ⟨congrArg Prod.fst h, Or.inr (congrArg Prod.snd h)⟩
  refine ⟨f1, ?_⟩
  rintro ⟨w, y, c', hd, _, h2, _, _, _, h6⟩
  have hw := (f1 _ _ h2 h6).1
  subst hw
  rw [dH w nbc] at hd
  have h1 : degAt G w ≠ 1 := fun h => hS ⟨a, leaves_pos.2 ⟨w, mab, h⟩⟩
  simp only [ite_true] at hd
  have := degAt_pos (V_snd mab); simp only at this; omega

/-- Once `b` and the pair `{a, c}` are recognised, the source is recovered. -/
theorem head_finish {G H C G' H' C' : Graph} {a b c a' b' c' : Nat} (h : HeadData G H C a b c) (h' : HeadData G' H' C' a' b' c')
    {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') (eb : φ b = b')
    (hac : (φ a = a' ∧ φ c = c') ∨ (φ a = c' ∧ φ c = a')) : Iso G G' := by
  have k := head_common h
  have k' := head_common h'
  obtain ⟨hab, hc, hs, ht⟩ := h
  obtain ⟨hab', hc', hs', ht'⟩ := h'
  obtain ⟨nac, nbc, cC, _, _, _, mba, mbc, _, dc, _⟩ := k
  obtain ⟨nac', nbc', cC', _, _, _, mba', _, _, _, _⟩ := k'
  have hperm : (C.map (ren φ)).Perm C' := by
    have h1 := (hp.symm.trans (ht.map (ren φ))).symm.trans ht'
    rw [List.map_append] at h1
    rcases hac with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · simp only [List.map_cons, List.map_nil, ren, eb, h2, h3] at h1
      exact (List.perm_append_right_iff _).1 h1
    · simp only [List.map_cons, List.map_nil, ren, eb, h2, h3] at h1
      exact (List.perm_append_right_iff _).1 (h1.trans ((List.Perm.swap _ _ _).append_left C'))
  have sub' : ∀ v, V G v → V H v := by
    intro v hv
    rcases V_append.1 ((V_perm hs).1 hv) with h | ⟨e, he, h⟩
    · exact (V_perm ht).2 (V_append.2 (Or.inl h))
    · simp only [List.mem_singleton] at he; subst he
      rcases h with h | h
      · exact h ▸ (V_snd mba : V H a)
      · exact h ▸ (V_fst mba : V H b)
  have i1 : Iso G (C' ++ [(φ a, b')]) := by
    refine ⟨φ, fun x y hx hy => hφ x y (sub' x hx) (sub' y hy), ?_⟩
    have h2 := hs.map (ren φ)
    rw [List.map_append] at h2
    simp only [List.map_cons, List.map_nil, ren, eb] at h2
    exact h2.trans (hperm.append_right _)
  rcases hac with ⟨h2, _⟩ | ⟨h2, h3⟩
  · rw [h2] at i1
    exact i1.trans (Iso.of_perm hs'.symm)
  · rw [h2] at i1
    refine i1.trans (Iso.trans ?_ (Iso.of_perm hs'.symm))
    -- `a'` is a leaf of `H'`, so it does not occur in `C'`
    have da : degAt H' a' = 1 := by rw [← h3]; exact (deg_iso hφ hp (V_snd mbc)).2.trans dc
    have ha'C : ¬ V C' a' := by
      intro hv
      have := degAt_pos hv
      rw [degAt_perm ht', degAt_append, degAt_two] at da
      simp only [ite_true] at da; omega
    refine iso_subst c' a' (fun h => hc' (cC' _ h)) ha'C ?_ ?_
    · rintro ⟨e, he, h⟩
      simp only [List.mem_singleton] at he; subst he
      rcases h with h | h
      · exact nac' h.symm
      · exact hab' h.symm
    · simp [ren, sub, nbc']

def outNL (G : Graph) (v : Nat) : Nat := G.countP (fun e => e.1 == v && e.2 != v)

theorem outNL_map {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') {v : Nat}
    (hv : V H v) : outNL H' (φ v) = outNL H v := by
  unfold outNL
  rw [← hp.countP_eq, List.countP_map]
  apply List.countP_congr
  intro d hd
  have h1 : (φ d.1 = φ v) ↔ d.1 = v := ⟨fun h => hφ _ _ (V_fst hd) hv h, fun h => by rw [h]⟩
  have h2 : (φ d.2 = φ v) ↔ d.2 = v := ⟨fun h => hφ _ _ (V_snd hd) hv h, fun h => by rw [h]⟩
  simp only [Function.comp, ren, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, h1, h2]

/-- Cases (P) and (N) seen from the result: in (P) the vertex `b` has only its two new edges out;
    in (N) the vertex `a` has the largest in-degree among the vertices reached from `b`. -/
theorem head_key {G H C : Graph} {a b c : Nat} (hd : HeadData G H C a b c) (hP : (∃ u, PureSink G u) → PureSink G b)
    (hN : (¬ ∃ u, PureSink G u) → TailV G a ∧ ∀ v, TailV G v → ind G v ≤ ind G a) :
    (outNL H b = 2 ∨ (2 < outNL H b ∧ 1 < ind H a ∧ ∀ v, v ≠ b → v ≠ a → (b,v) ∈ H → ind H v < ind H a)) ∧
    (outNL H b = 2 → ∀ v, v ≠ b → (b,v) ∈ H → v = a ∨ v = c) := by
  obtain ⟨nac, nbc, cC, CG, CH, mab, mba, mbc, dH, dc, mem⟩ := head_common hd
  obtain ⟨hab, hc, hs, ht⟩ := hd
  have hba : ¬ b = a := fun h => hab h.symm
  have hcb : ¬ c = b := fun h => nbc h.symm
  have hca : ¬ c = a := fun h => nac h.symm
  have eo : outNL H b = outNL C b + 2 := by
    unfold outNL; rw [ht.countP_eq, List.countP_append]; simp [hab, hcb]
  constructor
  · by_cases hPS : ∃ u, PureSink G u
    · left
      have h0 : outNL C b = 0 := by
        unfold outNL; rw [List.countP_eq_zero]; intro e he h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
        have he' : (b, e.2) ∈ G := by have := CG e he; rw [← h.1]; exact this
        exact (hP hPS).2 ⟨e.2, h.2, he'⟩
      omega
    · right
      obtain ⟨_, hmax⟩ := hN hPS
      have hbt : TailV G b := by
        by_cases h : TailV G b
        · exact h
        · exact absurd ⟨b, ⟨a, hab, mab⟩, h⟩ hPS
      have h1 : 0 < outNL C b := by
        obtain ⟨w, hw, hbw⟩ := hbt
        unfold outNL; rw [List.countP_pos_iff]
        rcases List.mem_append.1 (hs.mem_iff.1 hbw) with h | h
        · exact ⟨_, h, by simp [hw]⟩
        · exact absurd (congrArg Prod.fst (List.mem_singleton.1 h)) hba
      have h2 : 0 < ind G b := by unfold ind; rw [List.countP_pos_iff]; exact ⟨_, mab, by simp⟩
      have h3 := hmax b hbt
      have h4 : ind H a = ind G a + 1 := by
        unfold ind; rw [ht.countP_eq, hs.countP_eq, List.countP_append, List.countP_append]; simp [hba, hca]
      refine ⟨by omega, by omega, ?_⟩
      intro v hvb hva hv
      rcases mem _ hv with h | h | h
      · have hvc : ¬ c = v := fun h' => hc (h' ▸ cC _ (V_snd h))
        have hbv : ¬ b = v := fun h' => hvb h'.symm
        have hav : ¬ a = v := fun h' => hva h'.symm
        have hvt : TailV G v := by
          by_cases h' : TailV G v
          · exact h'
          · exact absurd ⟨v, ⟨b, hbv, CG _ h⟩, h'⟩ hPS
        have h5 := hmax v hvt
        have h6 : ind H v = ind G v := by
          unfold ind; rw [ht.countP_eq, hs.countP_eq, List.countP_append, List.countP_append]; simp [hvc, hbv, hav]
        omega
      · exact absurd (congrArg Prod.snd h) hva
      · have h5 : v = c := congrArg Prod.snd h
        subst h5
        have : ind H v = 1 := by
          have h7 : ind C v = 0 := by
            unfold ind; rw [List.countP_eq_zero]; intro e he h'
            have : e.2 = v := by simpa using h'
            exact hc (this ▸ cC _ (V_snd he))
          unfold ind at h7 ⊢; rw [ht.countP_eq, List.countP_append, h7]; simp [nac]
        omega
  · intro h2 v hvb hv
    have h0 : outNL C b = 0 := by omega
    rcases mem _ hv with h | h | h
    · exfalso
      have : 0 < outNL C b := by unfold outNL; rw [List.countP_pos_iff]; exact ⟨_, h, by simp [hvb]⟩
      omega
    · exact Or.inl (congrArg Prod.snd h)
    · exact Or.inr (congrArg Prod.snd h)

theorem flipHead_inj : ∀ G G' H H', HeadRel G H → HeadRel G' H' → Iso H H' → Iso G G' := by
  have mixed : ∀ {G G' H H' : Graph}, HMove1 G H → ¬ HasSink G' → HMove2 G' H' → Iso H H' → False := by
    rintro G G' H H' ⟨C, a, b, c, hd, hb, hm⟩ hS' ⟨C', a', b', c', hd', _⟩ ⟨φ, hφ, hp⟩
    have h1 := (hmove1_champion hd hb hm).2
    exact (hmove2_facts hS' hd').2 ⟨φ b, φ a, fork_map hφ hp ⟨c, h1⟩⟩
  rintro G G' H H' ⟨_, h1, h2⟩ ⟨_, h1', h2'⟩ hi
  by_cases g : HasSink G <;> by_cases g' : HasSink G'
  · obtain ⟨C, a, b, c, hd, hb, hm⟩ := h1 g
    obtain ⟨C', a', b', c', hd', hb', hm'⟩ := h1' g'
    obtain ⟨φ, hφ, hp⟩ := hi
    obtain ⟨c1, f1⟩ := hmove1_champion hd hb hm
    obtain ⟨c1', f1'⟩ := hmove1_champion hd' hb' hm'
    have eb : φ b = b' := champion_iso (fun h1 h2 h3 => fork_map h1 h2 h3) hφ hp c1 c1'
    have ia : (b', φ a) ∈ H' := by have := hp.mem_iff.1 (List.mem_map.2 ⟨_, f1.2.1, rfl⟩); simpa only [ren, eb] using this
    have ic : (b', φ c) ∈ H' := by have := hp.mem_iff.1 (List.mem_map.2 ⟨_, f1.2.2.1, rfl⟩); simpa only [ren, eb] using this
    have nac : φ a ≠ φ c := fun h => f1.2.2.2.1 (hφ _ _ (V_snd f1.2.1) (V_snd f1.2.2.1) h)
    refine head_finish hd hd' hφ hp eb ?_
    rcases (fork_facts f1').2 _ ia with h | h <;> rcases (fork_facts f1').2 _ ic with h' | h'
    · exact absurd (h.trans h'.symm) nac
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) nac
  · exact (mixed (h1 g) g' (h2' g') hi).elim
  · exact (mixed (h1' g') g (h2 g) hi.symm).elim
  · obtain ⟨C, a, b, c, hd, hP, hN⟩ := h2 g
    obtain ⟨C', a', b', c', hd', hP', hN'⟩ := h2' g'
    obtain ⟨φ, hφ, hp⟩ := hi
    obtain ⟨f1, _⟩ := hmove2_facts g hd
    obtain ⟨f1', _⟩ := hmove2_facts g' hd'
    have k := head_key hd hP hN
    have k' := head_key hd' hP' hN'
    obtain ⟨nac, nbc, _, _, _, _, mba, mbc, _, dc, _⟩ := head_common hd
    obtain ⟨_, _, _, _, _, _, mba', _, _, _, _⟩ := head_common hd'
    have nab : a ≠ b := hd.1
    have Va : V H a := V_snd mba
    have Vb : V H b := V_fst mba
    have Vc : V H c := V_snd mbc
    have ic0 : (φ b, φ c) ∈ H' := hp.mem_iff.1 (List.mem_map.2 ⟨_, mbc, rfl⟩)
    have hc1 := f1' _ _ ic0 ((deg_iso hφ hp Vc).2.trans dc)
    have eb : φ b = b' := hc1.1
    have ia : (b', φ a) ∈ H' := by have := hp.mem_iff.1 (List.mem_map.2 ⟨_, mba, rfl⟩); simpa only [ren, eb] using this
    have hab' : φ a ≠ b' := fun h => nab (hφ _ _ Va Vb (h.trans eb.symm))
    have hac' : φ a ≠ φ c := fun h => nac (hφ _ _ Va Vc h)
    have eo : outNL H' b' = outNL H b := by have := outNL_map hφ hp Vb; rwa [eb] at this
    refine head_finish hd hd' hφ hp eb ?_
    rcases k'.1 with h1 | ⟨h1, h2, h3⟩
    · rcases k'.2 h1 _ hab' ia with h | h <;> rcases hc1.2 with h' | h'
      · exact absurd (h.trans h'.symm) hac'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
      · exact absurd (h.trans h'.symm) hac'
    · have ea : φ a = a' := by
        by_cases ea : φ a = a'
        · exact ea
        · exfalso
          have l1 : ind H a < ind H' a' := by
            have h4 := h3 _ hab' ea ia
            rwa [ind_map hφ hp Va] at h4
          obtain ⟨u, hu, hu'⟩ := V_map.1 ((V_perm hp).2 (V_snd mba'))
          have hu'' : φ u = a' := hu'
          have hub : u ≠ b := fun h => hd'.1 (hu''.symm.trans ((congrArg φ h).trans eb))
          have hua : u ≠ a := fun h => ea ((congrArg φ h).symm.trans hu'')
          have i2 : (b,u) ∈ H := by
            have h5 : (b',a') ∈ H.map (ren φ) := hp.mem_iff.2 mba'
            obtain ⟨e, he, hee⟩ := List.mem_map.1 h5
            have e1 : e.1 = b := hφ _ _ (V_fst he) Vb ((congrArg Prod.fst hee).trans eb.symm)
            have e2 : e.2 = u := hφ _ _ (V_snd he) hu ((congrArg Prod.snd hee).trans hu''.symm)
            rw [← e1, ← e2]; exact he
          rcases k.1 with h5 | ⟨_, _, h5⟩
          · omega
          · have l2 : ind H' a' < ind H a := by
              have h4 := h5 u hub hua i2
              rwa [← ind_map hφ hp hu, hu''] at h4
            omega
      rcases hc1.2 with h' | h'
      · exact absurd (ea.trans h'.symm) hac'
      · exact Or.inl ⟨ea, h'⟩

theorem flipHead_table : ReversibleUnder flipHead HeadMove :=
  reversibleUnder _ (fun _ _ h => h.rel.1) (fun _ hG => flipHead_total hG) (fun _ _ _ _ h h' => flipHead_inj _ _ _ _ h.rel h'.rel)

theorem flipHead_reversible : ∃ s : Scheduler flipHead, s.Reversible := flipHead_table.exists

end Sched
