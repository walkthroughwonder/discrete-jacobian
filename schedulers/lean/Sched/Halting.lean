/-
  Sched/Halting.lean -- reversibility and termination exclude each other.

  If the left-hand side is connected and all runs halt that start from two non-isomorphic connected
  active graphs, then the rule has no reversible scheduler (`halting_connected`).
-/
import Sched.Subdivide
namespace Sched

/-! ### the counting lemma -/

theorem countP_split {α : Type} (p q : α → Prop) [DecidablePred p] [DecidablePred q] (l : List α) :
    l.countP (fun a => decide (p a)) = l.countP (fun a => decide (p a ∧ q a)) + l.countP (fun a => decide (p a ∧ ¬ q a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : p a <;> by_cases h2 : q a <;> simp [h1, h2] <;> omega

/-- Graphs with a value at most `q` (`Hi`) are mapped to graphs with a smaller value (`Lo`).  So there are at
    most as many graphs of value exactly `q` as inactive graphs of value at most `q`. -/
theorem count_lemma {r : Rule} (s : Scheduler r) (hs : s.Reversible) (F : List Graph)
    (hF : F.Pairwise (fun G H => ¬ Iso G H)) (closed : ∀ G ∈ F, ∀ H, Step r G H → ∃ K ∈ F, Iso H K)
    (Lo Hi : Graph → Prop) [DecidablePred Lo] [DecidablePred Hi] [DecidablePred (Active r)]
    (lh : ∀ G, Lo G → Hi G) (down : ∀ G H K, Hi G → Step r G H → Iso H K → Lo K) :
    F.countP (fun G => decide (Hi G ∧ ¬ Lo G)) ≤ F.countP (fun G => decide (Hi G ∧ ¬ Active r G)) := by
  have h1 := countP_split Hi (Active r) F
  have h2 := countP_split Hi Lo F
  have h3 : F.countP (fun G => decide (Hi G ∧ Lo G)) = F.countP (fun G => decide (Lo G)) := by
    apply List.countP_congr
    intro G _
    simp only [decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨lh G h, h⟩⟩
  have h4 : F.countP (fun G => decide (Hi G ∧ Active r G)) ≤ F.countP (fun G => decide (Lo G)) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply pigeonhole (fun G K => Iso (s.next G) K) Iso
    · exact hF.filter _
    · intro G hG
      obtain ⟨hG, hd⟩ := List.mem_filter.1 hG
      have hd := of_decide_eq_true hd
      have hst := s.step G hd.2
      obtain ⟨K, hK, hi⟩ := closed G hG _ hst
      exact ⟨K, List.mem_filter.2 ⟨hK, decide_eq_true (down _ _ _ hd.1 hst hi)⟩, hi⟩
    · intro G hG G' hG' K h1 h2
      have a1 := (of_decide_eq_true (List.mem_filter.1 hG).2).2
      have a2 := (of_decide_eq_true (List.mem_filter.1 hG').2).2
      exact hs G G' a1 a2 (h1.trans h2.symm)
  omega

/-! ### lengths of runs -/

/-- There is a run of `k` steps from `G`. -/
inductive RunLen (r : Rule) : Graph → Nat → Prop
  | zero (G : Graph) : RunLen r G 0
  | succ {G H : Graph} {k : Nat} : Step r G H → RunLen r H k → RunLen r G (k+1)

theorem RunLen.iso {r : Rule} {G : Graph} {k : Nat} (h : RunLen r G k) : ∀ {G'}, Iso G G' → RunLen r G' k := by
  induction h with
  | zero G => intro G' _; exact RunLen.zero _
  | succ hs _ ih =>
    intro G' hi
    obtain ⟨H', hs', hi'⟩ := hs.transport hi
    exact RunLen.succ hs' (ih hi')

theorem RunLen.pred {r : Rule} : ∀ {k : Nat} {G : Graph}, RunLen r G (k+1) → RunLen r G k
  | 0, G, _ => RunLen.zero G
  | _+1, _, RunLen.succ hs h => RunLen.succ hs h.pred

theorem RunLen.le {r : Rule} {G : Graph} {k j : Nat} (h : RunLen r G k) (hj : j ≤ k) : RunLen r G j := by
  induction k with
  | zero => have : j = 0 := by omega
            subst this; exact h
  | succ k ih =>
    by_cases hjk : j = k + 1
    · subst hjk; exact h
    · exact ih h.pred (by omega)

theorem active_iff_run {r : Rule} {G : Graph} : Active r G ↔ RunLen r G 1 := by
  constructor
  · rintro ⟨H, h⟩; exact RunLen.succ h (RunLen.zero _)
  · intro h; cases h with
    | succ hs _ => exact ⟨_, hs⟩

/-- Every run from `G` halts. -/
def Halts (r : Rule) (G : Graph) : Prop := ¬ ∃ f : Nat → Graph, f 0 = G ∧ ∀ n, Step r (f n) (f (n+1))

abbrev Below (r : Rule) (H G : Graph) : Prop := Step r G H

theorem acc_of_halts {r : Rule} {G : Graph} (h : Halts r G) : Acc (Below r) G := by
  classical
  apply Classical.byContradiction
  intro hn
  have next : ∀ K : {K : Graph // ¬ Acc (Below r) K}, ∃ K' : {K : Graph // ¬ Acc (Below r) K}, Step r K.1 K'.1 := by
    rintro ⟨K, hK⟩
    apply Classical.byContradiction
    intro hno
    apply hK
    refine Acc.intro K (fun K' hs => ?_)
    apply Classical.byContradiction
    intro hK'
    exact hno ⟨⟨K', hK'⟩, hs⟩
  let g : Nat → {K : Graph // ¬ Acc (Below r) K} := fun n => Nat.rec ⟨G, hn⟩ (fun _ K => Classical.choose (next K)) n
  exact h ⟨fun n => (g n).1, rfl, fun n => Classical.choose_spec (next (g n))⟩

theorem acc_iso {r : Rule} {G : Graph} (h : Acc (Below r) G) : ∀ {G'}, Iso G G' → Acc (Below r) G' := by
  induction h with
  | intro G _ ih =>
    intro G' hi
    refine Acc.intro G' (fun H' hs' => ?_)
    obtain ⟨H, hs, hi'⟩ := Step.transport hs' hi.symm
    exact ih H hs hi'.symm

theorem common_bound {α : Type} (P : α → Nat → Prop) (mono : ∀ a n m, P a n → n ≤ m → P a m) :
    ∀ l : List α, (∀ a ∈ l, ∃ n, P a n) → ∃ n, ∀ a ∈ l, P a n
  | [], _ => ⟨0, by simp⟩
  | a :: l, h => by
    obtain ⟨n, hn⟩ := h a List.mem_cons_self
    obtain ⟨m, hm⟩ := common_bound P mono l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨n + m, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact mono _ _ _ hn (by omega)
    · exact mono _ _ _ (hm b hb) (by omega)

/-- König's lemma: a graph all of whose runs halt has a bound on the lengths of its runs. -/
theorem bounded_of_acc {r : Rule} {G : Graph} (h : Acc (Below r) G) : ∃ n, ¬ RunLen r G n := by
  induction h with
  | intro G _ ih =>
    obtain ⟨n, hn⟩ := common_bound (fun K n => ¬ RunLen r K n) (fun K n m h hnm hm => h (hm.le hnm)) (succs r G)
      (fun K hK => ih K (succs_sound hK))
    refine ⟨n + 1, fun hr => ?_⟩
    cases hr with
    | succ hs hr' =>
      obtain ⟨K, hK, hi⟩ := succs_complete hs
      exact hn K hK (hr'.iso hi)

def Rk (r : Rule) (G : Graph) (k : Nat) : Prop := RunLen r G k ∧ ¬ RunLen r G (k+1)

theorem exists_rank {r : Rule} {G : Graph} : ∀ {n : Nat}, ¬ RunLen r G n → ∃ k, Rk r G k
  | 0, h => absurd (RunLen.zero G) h
  | n+1, h => by
    by_cases h1 : RunLen r G n
    · exact ⟨n, h1, h⟩
    · exact exists_rank h1

open Classical in
/-- the length of a longest run -/
noncomputable def rk (r : Rule) (G : Graph) : Nat := if h : ∃ k, Rk r G k then Classical.choose h else 0

theorem rk_spec {r : Rule} {G : Graph} (h : Acc (Below r) G) : Rk r G (rk r G) := by
  obtain ⟨n, hn⟩ := bounded_of_acc h
  have hk := exists_rank hn
  simp only [rk, hk, dite_eq_left]
  exact Classical.choose_spec hk

theorem rk_step {r : Rule} {G H : Graph} (h : Acc (Below r) G) (hs : Step r G H) : rk r H + 1 ≤ rk r G := by
  have h1 := rk_spec h
  have h2 := rk_spec (h.inv hs)
  apply Nat.le_of_not_lt
  intro hlt
  exact h1.2 ((RunLen.succ hs h2.1).le (by omega))

theorem rk_inactive {r : Rule} {G : Graph} (h : Acc (Below r) G) (hn : ¬ Active r G) : rk r G = 0 := by
  have h1 := (rk_spec h).1
  cases hk : rk r G with
  | zero => rfl
  | succ k => rw [hk] at h1; exact absurd (active_iff_run.2 (h1.le (by omega))) hn

theorem rk_active {r : Rule} {G : Graph} (h : Acc (Below r) G) (ha : Active r G) : 1 ≤ rk r G := by
  apply Nat.le_of_not_lt
  intro hlt
  exact (rk_spec h).2 ((active_iff_run.1 ha).le (by omega))

/-! ### disjoint parts -/

def Dj (G H : Graph) : Prop := ∀ v, V G v → ¬ V H v

theorem Dj.symm {G H : Graph} (h : Dj G H) : Dj H G := fun v h1 h2 => h v h2 h1

/-- Connectedness: a set of vertices that is closed under the edges contains all vertices or none. -/
def Conn (L : Graph) : Prop := ∀ P : Nat → Prop, (∀ e ∈ L, (P e.1 ↔ P e.2)) → (∃ v, V L v ∧ P v) → ∀ v, V L v → P v

theorem exists_compl : ∀ (M G : Graph), (∀ e, M.count e ≤ G.count e) → ∃ C, G.Perm (C ++ M)
  | [], G, _ => ⟨G, by simp⟩
  | e :: M, G, h => by
    have he : e ∈ G := by
      have := h e
      rw [List.count_cons_self] at this
      exact List.count_pos_iff.1 (by omega)
    obtain ⟨C, hC⟩ := exists_compl M (G.erase e) (by
      intro d
      have h1 := h d
      rw [List.count_cons] at h1
      rw [List.count_erase]
      by_cases hd : e = d
      · subst hd; simp at h1 ⊢; omega
      · have hd' : ¬ d = e := fun h => hd h.symm
        simp [hd] at h1 ⊢; omega)
    exact ⟨C, (List.perm_cons_erase he).trans ((hC.cons e).trans List.perm_middle.symm)⟩

/-- A part of `G + H` whose vertices all lie in `G` is a part of `G`. -/
theorem part_left {G H C M : Graph} (d : Dj G H) (h : (G ++ H).Perm (C ++ M)) (hM : ∀ v, V M v → V G v) :
    ∃ C', G.Perm (C' ++ M) ∧ C.Perm (C' ++ H) := by
  obtain ⟨C', hC'⟩ := exists_compl M G (by
    intro e
    by_cases he : e ∈ M
    · have h0 : H.count e = 0 := count_eq_zero_of_not_V (Or.inl (d _ (hM _ (V_fst he))))
      have h1 := h.count_eq e
      rw [List.count_append, List.count_append, h0] at h1; omega
    · rw [List.count_eq_zero_of_not_mem he]; omega)
  refine ⟨C', hC', ?_⟩
  have h1 : (C ++ M).Perm ((C' ++ H) ++ M) := by
    refine h.symm.trans ((hC'.append_right H).trans ?_)
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left C' List.perm_append_comm
  exact (List.perm_append_right_iff M).1 h1

/-- A connected part of a disjoint union lies on one side. -/
theorem one_side {G H M : Graph} (hc : Conn M) (d : Dj G H) (hM : ∀ e ∈ M, e ∈ G ++ H) :
    (∀ v, V M v → V G v) ∨ (∀ v, V M v → V H v) := by
  by_cases h : ∃ v, V M v ∧ V G v
  · left
    apply hc (V G) ?_ h
    intro e he
    rcases List.mem_append.1 (hM e he) with h1 | h1
    · exact ⟨fun _ => V_snd h1, fun _ => V_fst h1⟩
    · exact ⟨fun h2 => absurd (V_fst h1) (d _ h2), fun h2 => absurd (V_snd h1) (d _ h2)⟩
  · right
    rintro v ⟨e, he, hv⟩
    rcases List.mem_append.1 (hM e he) with h1 | h1
    · exact absurd ⟨v, ⟨e, he, hv⟩, ⟨e, h1, hv⟩⟩ h
    · exact ⟨e, h1, hv⟩

theorem conn_map {G : Graph} (h : Conn G) (f : Nat → Nat) : Conn (G.map (ren f)) := by
  rintro P hP ⟨w, hw, hPw⟩ v hv
  obtain ⟨a, ha, rfl⟩ := V_map.1 hw
  obtain ⟨b, hb, rfl⟩ := V_map.1 hv
  exact h (fun x => P (f x)) (fun e he => hP (ren f e) (List.mem_map.2 ⟨e, he, rfl⟩)) ⟨a, ha, hPw⟩ b hb

theorem conn_perm {G H : Graph} (h : Conn G) (hp : G.Perm H) : Conn H := by
  rintro P hP ⟨w, hw, hPw⟩ v hv
  exact h P (fun e he => hP e (hp.mem_iff.1 he)) ⟨w, (V_perm hp).2 hw, hPw⟩ v ((V_perm hp).2 hv)

theorem conn_iso {G H : Graph} (h : Conn G) (hi : Iso G H) : Conn H := by
  obtain ⟨f, _, hp⟩ := hi
  exact conn_perm (conn_map h f) hp

theorem step_in_left {r : Rule} {G H K C : Graph} {m : Nat → Nat} (d : Dj G H) (h : StepAt r (G ++ H) K C m)
    (hm : ∀ v, V (r.lhs.map (ren m)) v → V G v) : ∃ G', Step r G G' ∧ Dj G' H ∧ K.Perm (G' ++ H) := by
  obtain ⟨C', h1, h2⟩ := part_left d h.src hm
  refine ⟨C' ++ r.rhs.map (ren m), ⟨C', m, h.inj, fun x hx hv => h.new x hx (V_append.2 (Or.inl hv)), h1, List.Perm.refl _⟩, ?_, ?_⟩
  · intro v hv
    rcases V_append.1 hv with hv | hv
    · exact d v ((V_perm h1).2 (V_append.2 (Or.inl hv)))
    · obtain ⟨x, hx, rfl⟩ := V_map.1 hv
      by_cases hl : V r.lhs x
      · exact d _ (hm _ (V_map.2 ⟨x, hl, rfl⟩))
      · exact fun hH => h.new x ⟨hx, hl⟩ (V_append.2 (Or.inr hH))
  · refine h.tgt.trans ((h2.append_right _).trans ?_)
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left C' List.perm_append_comm

/-- A step in a disjoint union takes place in one of the parts. -/
theorem step_split {r : Rule} (hc : Conn r.lhs) {G H K : Graph} (d : Dj G H) (h : Step r (G ++ H) K) :
    (∃ G', Step r G G' ∧ Dj G' H ∧ K.Perm (G' ++ H)) ∨ (∃ H', Step r H H' ∧ Dj H' G ∧ K.Perm (H' ++ G)) := by
  obtain ⟨C, m, h⟩ := h
  have hsub : ∀ e ∈ r.lhs.map (ren m), e ∈ G ++ H := fun e he => h.src.mem_iff.2 (List.mem_append.2 (Or.inr he))
  rcases one_side (conn_map hc m) d hsub with hm | hm
  · exact Or.inl (step_in_left d h hm)
  · have h' : StepAt r (H ++ G) K C m :=
      ⟨h.inj, fun x hx hv => h.new x hx ((V_perm List.perm_append_comm).1 hv), List.perm_append_comm.trans h.src, h.tgt⟩
    exact Or.inr (step_in_left d.symm h' hm)

/-- Two steps at the same match have isomorphic results. -/
theorem same_match {r : Rule} {C : Graph} {m m' : Nat → Nat} (hm : InjOn m r.var) (hm' : InjOn m' r.var)
    (heq : ∀ x, V r.rhs x → V r.lhs x → m' x = m x) (hn : ∀ x, r.fresh x → ¬ V C (m x)) (hn' : ∀ x, r.fresh x → ¬ V C (m' x)) :
    Iso (C ++ r.rhs.map (ren m)) (C ++ r.rhs.map (ren m')) := by
  classical
  let f : Nat → Nat := fun v => if h : ∃ x, r.fresh x ∧ m x = v then m' (Classical.choose h) else v
  have f1 : ∀ x, r.fresh x → f (m x) = m' x := by
    intro x hx
    have h : ∃ y, r.fresh y ∧ m y = m x := ⟨x, hx, rfl⟩
    have h1 := Classical.choose_spec h
    simp only [f, h, dite_eq_left]
    rw [hm _ _ (Or.inr h1.1.1) (Or.inr hx.1) h1.2]
  have f2 : ∀ v, (¬ ∃ x, r.fresh x ∧ m x = v) → f v = v := fun v h => dite_eq_right h
  have f3 : ∀ v, V C v → f v = v := by
    intro v hv; apply f2; rintro ⟨x, hx, rfl⟩; exact hn x hx hv
  have f4 : ∀ x, V r.rhs x → f (m x) = m' x := by
    intro x hx
    by_cases hl : V r.lhs x
    · rw [heq x hx hl]; apply f2
      rintro ⟨y, hy, hyx⟩
      exact hy.2 (hm _ _ (Or.inr hy.1) (Or.inr hx) hyx ▸ hl)
    · exact f1 x ⟨hx, hl⟩
  refine ⟨f, ?_, ?_⟩
  · -- injective on the vertices of the first result
    have key : ∀ v w, V C v → V r.rhs w → f v = f (m w) → v = m w := by
      intro v w hv hw h
      rw [f3 v hv, f4 w hw] at h
      by_cases hl : V r.lhs w
      · rw [h, heq w hw hl]
      · exact absurd (h ▸ hv) (hn' w ⟨hw, hl⟩)
    intro v w hv hw h
    rcases V_append.1 hv with hv | hv <;> rcases V_append.1 hw with hw | hw
    · rw [f3 v hv, f3 w hw] at h; exact h
    · obtain ⟨y, hy, rfl⟩ := V_map.1 hw; exact key v y hv hy h
    · obtain ⟨y, hy, rfl⟩ := V_map.1 hv; exact (key w y hw hy h.symm).symm
    · obtain ⟨x, hx, rfl⟩ := V_map.1 hv
      obtain ⟨y, hy, rfl⟩ := V_map.1 hw
      rw [f4 x hx, f4 y hy] at h
      rw [hm' x y (Or.inr hx) (Or.inr hy) h]
  · rw [List.map_append, map_ren_id f3, map_ren_ren, map_ren_congr f4]

/-- A step in one part is a step of the union. -/
theorem step_lift {r : Rule} {G G' H : Graph} (d : Dj G H) (h : Step r G G') :
    ∃ G'', Iso G' G'' ∧ Dj G'' H ∧ Step r (G ++ H) (G'' ++ H) := by
  obtain ⟨C, m, h⟩ := h
  have hp : (G ++ H).Perm ((C ++ H) ++ r.lhs.map (ren m)) := by
    refine (h.src.append_right H).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left C List.perm_append_comm
  obtain ⟨m', heq, h'⟩ := step_of_match (fun x y hx hy => h.inj x y (Or.inl hx) (Or.inl hy)) hp
  have hCG : ∀ v, V C v → V G v := fun v hv => (V_perm h.src).2 (V_append.2 (Or.inl hv))
  refine ⟨C ++ r.rhs.map (ren m'), ?_, ?_, ⟨C ++ H, m', h'.inj, h'.new, h'.src, ?_⟩⟩
  · refine (Iso.of_perm h.tgt).trans (same_match h.inj h'.inj (fun x _ hx => heq x hx) (fun x hx hv => h.new x hx (hCG _ hv))
      (fun x hx hv => h'.new x hx (V_append.2 (Or.inl (hCG _ hv)))))
  · intro v hv
    rcases V_append.1 hv with hv | hv
    · exact d v (hCG v hv)
    · obtain ⟨x, hx, rfl⟩ := V_map.1 hv
      by_cases hl : V r.lhs x
      · rw [heq x hl]
        exact d _ ((V_perm h.src).2 (V_append.2 (Or.inr (V_map.2 ⟨x, hl, rfl⟩))))
      · exact fun hH => h'.new x ⟨hx, hl⟩ (V_append.2 (Or.inr hH))
  · rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left C List.perm_append_comm

theorem run_perm {r : Rule} {G H : Graph} {k : Nat} (h : RunLen r G k) (hp : G.Perm H) : RunLen r H k := h.iso (Iso.of_perm hp)

/-- Runs of disjoint parts can be concatenated. -/
theorem run_add {r : Rule} : ∀ (a b : Nat) (G H : Graph), Dj G H → RunLen r G a → RunLen r H b → RunLen r (G ++ H) (a + b)
  | 0, 0, _, _, _, _, _ => RunLen.zero _
  | 0, b+1, G, H, d, h1, h2 => by
    cases h2 with
    | succ hs h3 =>
      obtain ⟨H'', hi, d', hs'⟩ := step_lift d.symm hs
      have h4 := run_add 0 b G H'' d'.symm h1 (h3.iso hi)
      have h5 : RunLen r (H ++ G) (0 + b + 1) := RunLen.succ hs' (run_perm h4 List.perm_append_comm)
      exact run_perm h5 List.perm_append_comm
  | a+1, b, G, H, d, h1, h2 => by
    cases h1 with
    | succ hs h3 =>
      obtain ⟨G'', hi, d', hs'⟩ := step_lift d hs
      have h4 := run_add a b G'' H d' (h3.iso hi) h2
      have h5 : RunLen r (G ++ H) (a + b + 1) := RunLen.succ hs' h4
      have h6 : a + 1 + b = a + b + 1 := by omega
      rw [h6]; exact h5

/-! ### unions of lists of graphs -/

/-- `G` is a disjoint union of copies of the graphs in the list. -/
def Un : List Graph → Graph → Prop
  | [], G => G = []
  | K :: Ks, G => ∃ K' D, Iso K K' ∧ Un Ks D ∧ Dj K' D ∧ G.Perm (K' ++ D)

theorem un_exists : ∀ Ks : List Graph, ∃ G, Un Ks G
  | [] => ⟨[], rfl⟩
  | K :: Ks => by
    obtain ⟨D, hD⟩ := un_exists Ks
    refine ⟨K.map (ren (fun v => v + top D)) ++ D, K.map (ren (fun v => v + top D)), D, ?_, hD, ?_, List.Perm.refl _⟩
    · exact ⟨_, fun x y _ _ h => by simpa using h, List.Perm.refl _⟩
    · intro v hv hD'
      obtain ⟨u, _, rfl⟩ := V_map.1 hv
      have := lt_top hD'; omega

theorem un_iso : ∀ {Ks : List Graph} {G G' : Graph}, Un Ks G → Iso G G' → Un Ks G'
  | [], G, G', h, hi => by
    have h1 := hi.length
    rw [h] at h1
    exact List.eq_nil_of_length_eq_zero h1.symm
  | K :: Ks, G, G', ⟨K', D, h1, h2, h3, h4⟩, ⟨f, hf, hp⟩ => by
    have hK : ∀ v, V K' v → V G v := fun v hv => (V_perm h4).2 (V_append.2 (Or.inl hv))
    have hD : ∀ v, V D v → V G v := fun v hv => (V_perm h4).2 (V_append.2 (Or.inr hv))
    refine ⟨K'.map (ren f), D.map (ren f), h1.trans ⟨f, fun x y hx hy => hf x y (hK x hx) (hK y hy), List.Perm.refl _⟩,
      un_iso h2 ⟨f, fun x y hx hy => hf x y (hD x hx) (hD y hy), List.Perm.refl _⟩, ?_, ?_⟩
    · intro v hv hv'
      obtain ⟨a, ha, rfl⟩ := V_map.1 hv
      obtain ⟨b, hb, hab⟩ := V_map.1 hv'
      exact h3 a ha (hf b a (hD b hb) (hK a ha) hab ▸ hb)
    · refine hp.symm.trans ((h4.map _).trans ?_)
      rw [List.map_append]

theorem un_perm {Ks : List Graph} {G G' : Graph} (h : Un Ks G) (hp : G.Perm G') : Un Ks G' := un_iso h (Iso.of_perm hp)

theorem un_unique : ∀ {Ks : List Graph} {G G' : Graph}, Un Ks G → Un Ks G' → Iso G G'
  | [], G, G', h, h' => by rw [h, h']; exact Iso.refl _
  | K :: Ks, G, G', ⟨K1, D1, a1, b1, c1, d1⟩, ⟨K2, D2, a2, b2, c2, d2⟩ =>
    (Iso.of_perm d1).trans ((iso_add (a1.symm.trans a2) (un_unique b1 b2) (fun v h1 h2 => c1 v h2 h1) (fun v h1 h2 => c2 v h2 h1)).trans
      (Iso.of_perm d2).symm)

theorem un_append : ∀ {Ks Ls : List Graph} {G : Graph}, Un (Ks ++ Ls) G → ∃ D E, Un Ks D ∧ Un Ls E ∧ Dj D E ∧ G.Perm (D ++ E)
  | [], Ls, G, h => ⟨[], G, rfl, h, fun v hv => absurd hv (V_nil v), List.Perm.refl _⟩
  | K :: Ks, Ls, G, ⟨K', D, h1, h2, h3, h4⟩ => by
    obtain ⟨D1, E, h5, h6, h7, h8⟩ := un_append h2
    have hD : ∀ v, V D1 v → V D v := fun v hv => (V_perm h8).2 (V_append.2 (Or.inl hv))
    have hE : ∀ v, V E v → V D v := fun v hv => (V_perm h8).2 (V_append.2 (Or.inr hv))
    refine ⟨K' ++ D1, E, ⟨K', D1, h1, h5, fun v hv h => h3 v hv (hD v h), List.Perm.refl _⟩, h6, ?_, ?_⟩
    · intro v hv hEv
      rcases V_append.1 hv with hv | hv
      · exact h3 v hv (hE v hEv)
      · exact h7 v hv hEv
    · rw [List.append_assoc]; exact h4.trans (h8.append_left K')

theorem un_swap {K L : Graph} {Ks : List Graph} {G : Graph} : Un (K :: L :: Ks) G → Un (L :: K :: Ks) G := by
  rintro ⟨K', D, h1, ⟨L', E, h2, h3, h4, h5⟩, h6, h7⟩
  have hL : ∀ v, V L' v → V D v := fun v hv => (V_perm h5).2 (V_append.2 (Or.inl hv))
  have hE : ∀ v, V E v → V D v := fun v hv => (V_perm h5).2 (V_append.2 (Or.inr hv))
  refine ⟨L', K' ++ E, h2, ⟨K', E, h1, h3, fun v hv h => h6 v hv (hE v h), List.Perm.refl _⟩, ?_, ?_⟩
  · intro v hv h
    rcases V_append.1 h with h | h
    · exact h6 v h (hL v hv)
    · exact h4 v hv h
  · refine h7.trans ((h5.append_left K').trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right E

theorem un_list_perm {Ks Ls : List Graph} (h : Ks.Perm Ls) : ∀ {G : Graph}, Un Ks G → Un Ls G := by
  induction h with
  | nil => intro G h; exact h
  | cons K _ ih => rintro G ⟨K', D, h1, h2, h3, h4⟩; exact ⟨K', D, h1, ih h2, h3, h4⟩
  | swap K L Ks => intro G h; exact un_swap h
  | trans _ _ ih1 ih2 => intro G h; exact ih2 (ih1 h)

/-- A step of a union is a step of one of the parts. -/
theorem un_step {r : Rule} (hne : r.lhs ≠ []) (hc : Conn r.lhs) : ∀ {Ks : List Graph} {G H : Graph}, Un Ks G → Step r G H →
    ∃ Ks1 K Ks2 K', Ks = Ks1 ++ K :: Ks2 ∧ Step r K K' ∧ Un (Ks1 ++ K' :: Ks2) H
  | [], G, H, h, hs => by
    exfalso
    obtain ⟨C, m, hs⟩ := hs
    have h1 := hs.src.length_eq
    rw [show G = [] from h] at h1
    simp only [List.length_nil, List.length_append, List.length_map] at h1
    exact hne (List.eq_nil_of_length_eq_zero (by omega))
  | K :: Ks, G, H, ⟨K', D, h1, h2, h3, h4⟩, hs => by
    have hs' : Step r (K' ++ D) H := hs.perm h4 (List.Perm.refl _)
    rcases step_split hc h3 hs' with ⟨G', s1, d1, p1⟩ | ⟨D', s1, d1, p1⟩
    · obtain ⟨K'', s2, i2⟩ := s1.transport h1.symm
      exact ⟨[], K, Ks, K'', rfl, s2, G', D, i2.symm, h2, d1, p1⟩
    · obtain ⟨Ks1, K2, Ks2, K3, e1, s2, u2⟩ := un_step hne hc h2 s1
      refine ⟨K :: Ks1, K2, Ks2, K3, by rw [e1]; rfl, s2, K', D', h1, u2, d1.symm, p1.trans List.perm_append_comm⟩

/-- Ranks add up over the parts of a union. -/
theorem un_run_le {r : Rule} (hne : r.lhs ≠ []) (hc : Conn r.lhs) : ∀ (k : Nat) {Ks : List Graph} {G : Graph}, Un Ks G →
    (∀ K ∈ Ks, Acc (Below r) K) → RunLen r G k → k ≤ (Ks.map (rk r)).sum
  | 0, _, _, _, _, _ => Nat.zero_le _
  | k+1, Ks, G, hu, ha, h => by
    cases h with
    | succ hs h' =>
      obtain ⟨Ks1, K, Ks2, K', e, s, u⟩ := un_step hne hc hu hs
      subst e
      have hK : Acc (Below r) K := ha K (by simp)
      have ih := un_run_le hne hc k u (by
        intro L hL
        rcases List.mem_append.1 hL with h1 | h1
        · exact ha L (by simp [h1])
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact hK.inv s
          · exact ha L (by simp [h1])) h'
      have h1 := rk_step hK s
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ih ⊢
      omega

theorem un_run_ge {r : Rule} : ∀ {Ks : List Graph} {G : Graph}, Un Ks G → (∀ K ∈ Ks, Acc (Below r) K) →
    RunLen r G (Ks.map (rk r)).sum
  | [], G, _, _ => RunLen.zero G
  | K :: Ks, G, ⟨K', D, h1, h2, h3, h4⟩, ha => by
    have a1 := (rk_spec (ha K List.mem_cons_self)).1.iso h1
    have a2 := un_run_ge h2 (fun L hL => ha L (List.mem_cons_of_mem _ hL))
    rw [List.map_cons, List.sum_cons]
    exact run_perm (run_add _ _ K' D h3 a1 a2) h4.symm

theorem un_rank {r : Rule} (hne : r.lhs ≠ []) (hc : Conn r.lhs) {Ks : List Graph} {G : Graph} (hu : Un Ks G)
    (ha : ∀ K ∈ Ks, Acc (Below r) K) : Rk r G (Ks.map (rk r)).sum :=
  ⟨un_run_ge hu ha, fun h => by have := un_run_le hne hc _ hu ha h; omega⟩

theorem un_active {r : Rule} {Ks : List Graph} {G : Graph} (hu : Un Ks G) (ha : ∀ K ∈ Ks, Acc (Below r) K)
    {K : Graph} (hK : K ∈ Ks) (h : Active r K) : Active r G := by
  have h1 := rk_active (ha K hK) h
  have h2 : rk r K ≤ (Ks.map (rk r)).sum := by
    clear hu ha h h1
    induction Ks with
    | nil => cases hK
    | cons L Ks ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hK with rfl | hK
      · omega
      · have := ih hK; omega
  exact active_iff_run.2 ((un_run_ge hu ha).le (by omega))

/-! ### components -/

/-- Some components of `G` form a copy of `A`. -/
def HasComp (G A : Graph) : Prop := ∃ K D, G.Perm (K ++ D) ∧ Iso A K ∧ Dj K D

theorem hasComp_iso {G G' A : Graph} (h : HasComp G A) (hi : Iso G G') : HasComp G' A := by
  obtain ⟨K, D, h1, h2, h3⟩ := h
  have hu : Un [K, D] G := ⟨K, D, Iso.refl _, ⟨D, [], Iso.refl _, rfl, fun v _ h => V_nil v h, by simp⟩, h3, h1⟩
  obtain ⟨K', D', a1, _, a3, a4⟩ := un_iso hu hi
  exact ⟨K', D', a4, h2.trans a1, a3⟩

theorem un_mem_comp : ∀ {Ks : List Graph} {G K : Graph}, Un Ks G → K ∈ Ks → HasComp G K
  | K :: Ks, G, L, ⟨K', D, h1, h2, h3, h4⟩, hL => by
    rcases List.mem_cons.1 hL with rfl | hL
    · exact ⟨K', D, h4, h1, h3⟩
    · obtain ⟨M, E, a1, a2, a3⟩ := un_mem_comp h2 hL
      have hM : ∀ v, V M v → V D v := fun v hv => (V_perm a1).2 (V_append.2 (Or.inl hv))
      refine ⟨M, K' ++ E, ?_, a2, ?_⟩
      · refine h4.trans ((a1.append_left K').trans ?_)
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right E
      · intro v hv h
        rcases V_append.1 h with h | h
        · exact h3 v h (hM v hv)
        · exact a3 v hv h

theorem hasComp_left {G H K D A : Graph} (d : Dj G H) (hp : (G ++ H).Perm (K ++ D)) (hi : Iso A K) (hd : Dj K D)
    (hK : ∀ v, V K v → V G v) : HasComp G A := by
  obtain ⟨C', h1, h2⟩ := part_left d (hp.trans List.perm_append_comm) hK
  exact ⟨K, C', h1.trans List.perm_append_comm, hi, fun v hv h => hd v hv ((V_perm h2).2 (V_append.2 (Or.inl h)))⟩

theorem hasComp_split {G H A : Graph} (hA : Conn A) (d : Dj G H) (h : HasComp (G ++ H) A) : HasComp G A ∨ HasComp H A := by
  obtain ⟨K, D, h1, h2, h3⟩ := h
  rcases one_side (conn_iso hA h2) d (fun e he => h1.mem_iff.2 (List.mem_append.2 (Or.inl he))) with hK | hK
  · exact Or.inl (hasComp_left d h1 h2 h3 hK)
  · exact Or.inr (hasComp_left d.symm (List.perm_append_comm.trans h1) h2 h3 hK)

theorem hasComp_conn {G A : Graph} (hG : Conn G) (hA : A ≠ []) (h : HasComp G A) : Iso A G := by
  obtain ⟨K, D, h1, h2, h3⟩ := h
  have hK : K ≠ [] := by
    intro hK; apply hA; have := h2.length; rw [hK] at this; exact List.eq_nil_of_length_eq_zero this
  obtain ⟨e, K0, rfl⟩ := List.exists_cons_of_ne_nil hK
  have hall : ∀ v, V G v → V (e :: K0) v := by
    apply hG (V (e :: K0))
    · intro d hd
      rcases List.mem_append.1 (h1.mem_iff.1 hd) with h4 | h4
      · exact ⟨fun _ => V_snd h4, fun _ => V_fst h4⟩
      · exact ⟨fun h5 => absurd (V_fst h4) (h3 _ h5), fun h5 => absurd (V_snd h4) (h3 _ h5)⟩
    · exact ⟨e.1, (V_perm h1).2 (V_append.2 (Or.inl (V_fst List.mem_cons_self))), V_fst List.mem_cons_self⟩
  have hD : D = [] := by
    cases D with
    | nil => rfl
    | cons d D =>
      have h4 : V (d :: D) d.1 := V_fst List.mem_cons_self
      exact absurd h4 (h3 _ (hall _ ((V_perm h1).2 (V_append.2 (Or.inr h4)))))
  rw [hD, List.append_nil] at h1
  exact h2.trans (Iso.of_perm h1.symm)

theorem hasComp_active {r : Rule} {G A : Graph} (h : HasComp G A) (ha : Active r A) : Active r G := by
  obtain ⟨K, D, h1, h2, h3⟩ := h
  obtain ⟨H, hs⟩ := ha.iso h2
  obtain ⟨H', _, _, hs'⟩ := step_lift h3 hs
  exact ⟨_, hs'.perm h1.symm (List.Perm.refl _)⟩

theorem un_comp {A : Graph} (hA : Conn A) (hn : A ≠ []) : ∀ {Ks : List Graph} {G : Graph}, Un Ks G → HasComp G A →
    ∃ K ∈ Ks, HasComp K A
  | [], G, h, ⟨K, D, h1, h2, _⟩ => by
    exfalso; apply hn
    have h3 := h1.length_eq
    have h4 := h2.length
    rw [show G = [] from h] at h3
    simp only [List.length_nil, List.length_append] at h3
    exact List.eq_nil_of_length_eq_zero (by omega)
  | K :: Ks, G, ⟨K', D, h1, h2, h3, h4⟩, hc => by
    have hc' : HasComp (K' ++ D) A := hasComp_iso hc (Iso.of_perm h4)
    rcases hasComp_split hA h3 hc' with h | h
    · exact ⟨K, List.mem_cons_self, hasComp_iso h h1.symm⟩
    · obtain ⟨L, hL, hL'⟩ := un_comp hA hn h2 h
      exact ⟨L, List.mem_cons_of_mem _ hL, hL'⟩

/-! ### finite sets of graphs up to isomorphism -/

theorem exists_reps : ∀ l : List Graph, ∃ F : List Graph, F.Pairwise (fun G H => ¬ Iso G H) ∧ (∀ G ∈ F, G ∈ l) ∧
    ∀ G ∈ l, ∃ K ∈ F, Iso G K
  | [] => ⟨[], List.Pairwise.nil, by simp, by simp⟩
  | G :: l => by
    classical
    obtain ⟨F, h1, h2, h3⟩ := exists_reps l
    by_cases h : ∃ K ∈ F, Iso G K
    · refine ⟨F, h1, fun K hK => List.mem_cons_of_mem _ (h2 K hK), fun K hK => ?_⟩
      rcases List.mem_cons.1 hK with rfl | hK
      · exact h
      · exact h3 K hK
    · refine ⟨G :: F, List.Pairwise.cons (fun K hK hi => h ⟨K, hK, hi⟩) h1, fun K hK => ?_, fun K hK => ?_⟩
      · rcases List.mem_cons.1 hK with rfl | hK
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h2 K hK)
      · rcases List.mem_cons.1 hK with rfl | hK
        · exact ⟨K, List.mem_cons_self, Iso.refl _⟩
        · obtain ⟨L, hL, hi⟩ := h3 K hK
          exact ⟨L, List.mem_cons_of_mem _ hL, hi⟩

/-- pairwise non-isomorphic graphs, each isomorphic to a member of a list -/
theorem length_le_of_cover {A N : List Graph} (hA : A.Pairwise (fun G H => ¬ Iso G H)) (h : ∀ G ∈ A, ∃ K ∈ N, Iso G K) :
    A.length ≤ N.length :=
  pigeonhole Iso Iso N A hA h (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)

def Closed (r : Rule) (l : List Graph) : Prop := ∀ K ∈ l, ∀ H, Step r K H → ∃ K' ∈ l, Iso H K'

/-- Finitely many graphs can be reached from a graph all of whose runs halt. -/
theorem exists_closed {r : Rule} {A : Graph} (h : Acc (Below r) A) :
    ∃ l : List Graph, A ∈ l ∧ (∀ K ∈ l, Acc (Below r) K) ∧ Closed r l := by
  induction h with
  | intro A hA ih =>
    have key : ∀ S : List Graph, (∀ K ∈ S, Step r A K) →
        ∃ l : List Graph, (∀ K ∈ S, K ∈ l) ∧ (∀ K ∈ l, Acc (Below r) K) ∧ Closed r l := by
      intro S
      induction S with
      | nil => intro _; exact ⟨[], by simp, by simp, by intro K hK; cases hK⟩
      | cons K S ihS =>
        intro hS
        obtain ⟨l1, a1, a2, a3⟩ := ih K (hS K List.mem_cons_self)
        obtain ⟨l2, b1, b2, b3⟩ := ihS (fun L hL => hS L (List.mem_cons_of_mem _ hL))
        refine ⟨l1 ++ l2, fun L hL => ?_, fun L hL => ?_, fun L hL H hs => ?_⟩
        · rcases List.mem_cons.1 hL with rfl | hL
          · exact List.mem_append.2 (Or.inl a1)
          · exact List.mem_append.2 (Or.inr (b1 L hL))
        · rcases List.mem_append.1 hL with hL | hL
          · exact a2 L hL
          · exact b2 L hL
        · rcases List.mem_append.1 hL with hL | hL
          · obtain ⟨K', hK', hi⟩ := a3 L hL H hs; exact ⟨K', List.mem_append.2 (Or.inl hK'), hi⟩
          · obtain ⟨K', hK', hi⟩ := b3 L hL H hs; exact ⟨K', List.mem_append.2 (Or.inr hK'), hi⟩
    obtain ⟨l, h1, h2, h3⟩ := key (succs r A) (fun K hK => succs_sound hK)
    refine ⟨A :: l, List.mem_cons_self, fun K hK => ?_, fun K hK H hs => ?_⟩
    · rcases List.mem_cons.1 hK with rfl | hK
      · exact Acc.intro _ hA
      · exact h2 K hK
    · rcases List.mem_cons.1 hK with rfl | hK
      · obtain ⟨K', hK', hi⟩ := succs_complete hs
        exact ⟨K', List.mem_cons_of_mem _ (h1 K' hK'), hi⟩
      · obtain ⟨K', hK', hi⟩ := h3 K hK H hs
        exact ⟨K', List.mem_cons_of_mem _ hK', hi⟩

/-- all lists of length `n` over `l`, in any order of the entries -/
def tuples (l : List Graph) : Nat → List (List Graph)
  | 0 => [[]]
  | n+1 => l.flatMap (fun K => (tuples l n).map (K :: ·))

theorem mem_tuples {l : List Graph} : ∀ {n : Nat} {Ks : List Graph}, Ks ∈ tuples l n ↔ Ks.length = n ∧ ∀ K ∈ Ks, K ∈ l
  | 0, Ks => by
    simp only [tuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | n+1, Ks => by
    simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨K, hK, Ls, hLs, rfl⟩
      obtain ⟨h1, h2⟩ := mem_tuples.1 hLs
      refine ⟨by simp [h1], fun L hL => ?_⟩
      rcases List.mem_cons.1 hL with rfl | hL
      · exact hK
      · exact h2 L hL
    · rintro ⟨h1, h2⟩
      cases Ks with
      | nil => simp at h1
      | cons K Ls =>
        exact ⟨K, h2 K List.mem_cons_self, Ls, mem_tuples.2 ⟨by simpa using h1, fun L hL => h2 L (List.mem_cons_of_mem _ hL)⟩, rfl⟩

/-- the multisets of size `n` over `l` -/
def multi {α : Type} : List α → Nat → List (List α)
  | [], 0 => [[]]
  | [], _+1 => []
  | H :: Hs, n => (List.range (n+1)).flatMap (fun k => (multi Hs (n - k)).map (List.replicate k H ++ ·))

theorem multi_length {α : Type} : ∀ (l : List α) (n : Nat), (multi l n).length ≤ (n+1) ^ l.length
  | [], 0 => by simp [multi]
  | [], n+1 => by simp [multi]
  | H :: Hs, n => by
    have key : ∀ m, m ≤ n + 1 → ((List.range m).flatMap (fun k => (multi Hs (n - k)).map (List.replicate k H ++ ·))).length
        ≤ m * (n+1) ^ Hs.length := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.flatMap_append, List.length_append, Nat.succ_mul]
        apply Nat.add_le_add (ih (by omega))
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map]
        exact Nat.le_trans (multi_length Hs (n - m)) (Nat.pow_le_pow_left (by omega) _)
    have := key (n+1) (Nat.le_refl _)
    simpa [multi, Nat.pow_succ, Nat.mul_comm] using this

theorem multi_cover {α : Type} [DecidableEq α] : ∀ (l : List α) (n : Nat) (Ks : List α), Ks.length = n → (∀ K ∈ Ks, K ∈ l) →
    ∃ Ls ∈ multi l n, Ks.Perm Ls
  | [], n, Ks, h1, h2 => by
    have h3 : Ks = [] := by
      cases Ks with
      | nil => rfl
      | cons K _ => exact absurd (h2 K List.mem_cons_self) (by simp)
    subst h3
    simp only [List.length_nil] at h1
    subst h1
    exact ⟨[], by simp [multi], List.Perm.refl _⟩
  | H :: Hs, n, Ks, h1, h2 => by
    let Ns := Ks.filter (fun K => decide (¬ K = H))
    let Es := Ks.filter (fun K => decide (K = H))
    have hp : Ks.Perm (Es ++ Ns) := by
      have := List.filter_append_perm (fun K => decide (K = H)) Ks
      refine this.symm.trans ?_
      apply List.Perm.append_left
      apply List.Perm.of_eq
      apply List.filter_congr
      intro K _; simp
    have hE : Es = List.replicate Es.length H := by
      apply List.eq_replicate_of_mem
      intro K hK
      simpa using (List.mem_filter.1 hK).2
    have hl : Es.length + Ns.length = n := by rw [← h1, hp.length_eq, List.length_append]
    obtain ⟨Ls, h3, h4⟩ := multi_cover Hs (n - Es.length) Ns (by omega) (by
      intro K hK
      obtain ⟨hK1, hK2⟩ := List.mem_filter.1 hK
      rcases List.mem_cons.1 (h2 K hK1) with h | h
      · simp [h] at hK2
      · exact h)
    refine ⟨List.replicate Es.length H ++ Ls, ?_, ?_⟩
    · simp only [multi, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨Es.length, by omega, Ls, h3, rfl⟩
    · refine hp.trans ?_
      rw [← hE]
      exact h4.append_left Es

theorem multi_mem {α : Type} : ∀ {l : List α} {n : Nat} {Ks : List α}, Ks ∈ multi l n → Ks.length = n ∧ ∀ K ∈ Ks, K ∈ l
  | [], 0, Ks, h => by
    simp only [multi, List.mem_singleton] at h; subst h; simp
  | [], n+1, Ks, h => by simp [multi] at h
  | H :: Hs, n, Ks, h => by
    simp only [multi, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨k, hk, Ls, hL, rfl⟩ := h
    obtain ⟨h1, h2⟩ := multi_mem hL
    refine ⟨by simp only [List.length_append, List.length_replicate]; omega, fun K hK => ?_⟩
    rcases List.mem_append.1 hK with hK | hK
    · rw [List.eq_of_mem_replicate hK]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h2 K hK)

/-! ### growth -/

theorem exp_beats_poly (c d : Nat) : ∃ k, (k * c + 1) ^ d < 2 ^ k := by
  let i := (2 + c) * d
  let j := i + i
  refine ⟨2 ^ j, ?_⟩
  have h1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h3 : 2 ^ j * c + 1 ≤ 2 ^ (j + c) := by
    calc 2 ^ j * c + 1 ≤ 2 ^ j * c + 2 ^ j := by omega
      _ = 2 ^ j * (c + 1) := by rw [Nat.mul_succ]
      _ ≤ 2 ^ j * 2 ^ c := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (j + c) := (Nat.pow_add 2 j c).symm
  have h4 : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
  have h5 : (j + c) * d < 2 ^ j := by
    have a1 : (j + c) * d ≤ (2 + c) * (i + 1) * d := by
      apply Nat.mul_le_mul_right
      have : (2 + c) * (i + 1) = 2 * i + c * i + 2 + c := by
        rw [Nat.mul_succ, Nat.add_mul]; omega
      show i + i + c ≤ _
      have h0 : 0 ≤ c * i := Nat.zero_le _
      omega
    have a2 : (2 + c) * (i + 1) * d = i * (i + 1) := by
      show (2 + c) * (i + 1) * d = (2 + c) * d * (i + 1)
      rw [Nat.mul_assoc, Nat.mul_comm (i+1) d, ← Nat.mul_assoc]
    have a3 : i * (i + 1) < (i + 1) * (i + 1) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self i) (Nat.succ_pos i)
    have a4 : (i + 1) * (i + 1) ≤ 2 ^ i * 2 ^ i := Nat.mul_le_mul h4 h4
    have a5 : 2 ^ i * 2 ^ i = 2 ^ j := (Nat.pow_add 2 i i).symm
    omega
  calc (2 ^ j * c + 1) ^ d ≤ (2 ^ (j + c)) ^ d := Nat.pow_le_pow_left h3 d
    _ = 2 ^ ((j + c) * d) := (Nat.pow_mul 2 (j+c) d).symm
    _ < 2 ^ (2 ^ j) := Nat.pow_lt_pow_right (by omega) h5

/-! ### the theorem -/

noncomputable def mk (Ks : List Graph) : Graph := Classical.choose (un_exists Ks)
theorem mk_spec (Ks : List Graph) : Un Ks (mk Ks) := Classical.choose_spec (un_exists Ks)

theorem un_replace {K' K'' : Graph} (hi : Iso K' K'') : ∀ {Ks1 Ks2 : List Graph} {H : Graph}, Un (Ks1 ++ K' :: Ks2) H → Un (Ks1 ++ K'' :: Ks2) H
  | [], _, _, ⟨M, D, h1, h2, h3, h4⟩ => ⟨M, D, hi.symm.trans h1, h2, h3, h4⟩
  | _ :: Ks1, _, _, ⟨M, D, h1, h2, h3, h4⟩ => ⟨M, D, h1, un_replace hi (Ks1 := Ks1) h2, h3, h4⟩

theorem un_append_intro : ∀ {Ks Ls : List Graph} {D E : Graph}, Un Ks D → Un Ls E → Dj D E → Un (Ks ++ Ls) (D ++ E)
  | [], Ls, D, E, h1, h2, _ => by rw [show D = [] from h1]; exact h2
  | K :: Ks, Ls, D, E, ⟨K', D', a1, a2, a3, a4⟩, h2, h3 => by
    have hK : ∀ v, V K' v → V D v := fun v hv => (V_perm a4).2 (V_append.2 (Or.inl hv))
    have hD : ∀ v, V D' v → V D v := fun v hv => (V_perm a4).2 (V_append.2 (Or.inr hv))
    refine ⟨K', D' ++ E, a1, un_append_intro a2 h2 (fun v hv => h3 v (hD v hv)), ?_, ?_⟩
    · intro v hv h
      rcases V_append.1 h with h | h
      · exact a3 v hv h
      · exact h3 v (hK v hv) h
    · rw [← List.append_assoc]; exact a4.append_right E

theorem un_inactive {r : Rule} (hne : r.lhs ≠ []) (hc : Conn r.lhs) {Ks : List Graph} {G : Graph} (hu : Un Ks G)
    (h : ∀ K ∈ Ks, ¬ Active r K) : ¬ Active r G := by
  rintro ⟨H, hs⟩
  obtain ⟨Ks1, K, Ks2, K', rfl, s, _⟩ := un_step hne hc hu hs
  exact h K (by simp) ⟨K', s⟩

theorem lhs_ne_nil {r : Rule} {G : Graph} (h : Halts r G) : r.lhs ≠ [] := by
  intro h0
  obtain ⟨n, hn⟩ := bounded_of_acc (acc_of_halts h)
  have key : ∀ n G, RunLen r G n := by
    intro n
    induction n with
    | zero => intro G; exact RunLen.zero G
    | succ n ih =>
      intro G
      have hm : InjOn id (V r.lhs) := fun _ _ _ _ h => h
      obtain ⟨m', _, hs⟩ := step_of_match (r := r) (G := G) (C := G) hm (by rw [h0]; simp)
      exact RunLen.succ ⟨_, _, hs⟩ (ih _)
  exact hn (key n G)

theorem exists_inactive {r : Rule} {l : List Graph} (hl : ∀ K ∈ l, Acc (Below r) K) (hc : Closed r l) :
    ∀ n, ∀ K ∈ l, rk r K ≤ n → ∃ K' ∈ l, ¬ Active r K' := by
  classical
  intro n
  induction n with
  | zero =>
    intro K hK h
    exact ⟨K, hK, fun ha => by have := rk_active (hl K hK) ha; omega⟩
  | succ n ih =>
    intro K hK h
    by_cases ha : Active r K
    · obtain ⟨H, hs⟩ := ha
      obtain ⟨K', hK', hi⟩ := hc K hK H hs
      apply ih K' hK'
      apply Nat.le_of_not_lt
      intro hlt
      have h1 := (rk_spec (hl K' hK')).1.iso hi.symm
      exact (rk_spec (hl K hK)).2 ((RunLen.succ hs h1).le (by omega))
    · exact ⟨K, hK, ha⟩

theorem sum_replicate (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega

theorem sum_zero {r : Rule} {Ks : List Graph} (h : ∀ K ∈ Ks, rk r K = 0) : (Ks.map (rk r)).sum = 0 := by
  induction Ks with
  | nil => rfl
  | cons K Ks ih =>
    rw [List.map_cons, List.sum_cons, h K List.mem_cons_self, ih (fun L hL => h L (List.mem_cons_of_mem _ hL))]

/-- **Reversibility and termination exclude each other** (connected left-hand side). -/
theorem halting_connected {r : Rule} (hL : Conn r.lhs) {A₁ A₂ : Graph} (c₁ : Conn A₁) (c₂ : Conn A₂)
    (a₁ : Active r A₁) (a₂ : Active r A₂) (hne : ¬ Iso A₁ A₂) (h₁ : Halts r A₁) (h₂ : Halts r A₂) :
    ¬ ∃ s : Scheduler r, s.Reversible := by
  classical
  rintro ⟨s, hs⟩
  have hl := lhs_ne_nil h₁
  obtain ⟨l1, m1, b1, d1⟩ := exists_closed (acc_of_halts h₁)
  obtain ⟨l2, m2, b2, d2⟩ := exists_closed (acc_of_halts h₂)
  -- all graphs that can be reached, and the inactive ones among them
  let 𝒦 := l1 ++ l2
  have kA : ∀ K ∈ 𝒦, Acc (Below r) K := by
    intro K hK; rcases List.mem_append.1 hK with h | h
    · exact b1 K h
    · exact b2 K h
  have kC : Closed r 𝒦 := by
    intro K hK H hst; rcases List.mem_append.1 hK with h | h
    · obtain ⟨K', hK', hi⟩ := d1 K h H hst; exact ⟨K', List.mem_append.2 (Or.inl hK'), hi⟩
    · obtain ⟨K', hK', hi⟩ := d2 K h H hst; exact ⟨K', List.mem_append.2 (Or.inr hK'), hi⟩
  have k1 : A₁ ∈ 𝒦 := List.mem_append.2 (Or.inl m1)
  have k2 : A₂ ∈ 𝒦 := List.mem_append.2 (Or.inr m2)
  let ℐ := 𝒦.filter (fun K => decide (¬ Active r K))
  have iK : ∀ K, K ∈ ℐ ↔ K ∈ 𝒦 ∧ ¬ Active r K := by intro K; simp [ℐ, List.mem_filter]
  obtain ⟨H0, hH0, hH0'⟩ := exists_inactive kA kC _ A₁ k1 (Nat.le_refl _)
  -- two unions of the same rank
  let h1 := rk r A₁
  let h2 := rk r A₂
  have p1 : 1 ≤ h1 := rk_active (kA _ k1) a₁
  have p2 : 1 ≤ h2 := rk_active (kA _ k2) a₂
  let c := h1 + h2
  let Q := h1 * h2
  let T1 := List.replicate h2 A₁ ++ List.replicate h1 H0
  let T2 := List.replicate h1 A₂ ++ List.replicate h2 H0
  have r0 : rk r H0 = 0 := rk_inactive (kA _ hH0) hH0'
  have t1 : T1.length = c := by simp only [T1, List.length_append, List.length_replicate, c]; omega
  have t2 : T2.length = c := by simp only [T2, List.length_append, List.length_replicate, c]
  have s1 : (T1.map (rk r)).sum = Q := by
    simp only [T1, List.map_append, List.map_replicate, List.sum_append, sum_replicate, r0]
    show h2 * h1 + h1 * 0 = h1 * h2
    rw [Nat.mul_zero, Nat.mul_comm]; rfl
  have s2 : (T2.map (rk r)).sum = Q := by
    simp only [T2, List.map_append, List.map_replicate, List.sum_append, sum_replicate, r0]
    show h1 * h2 + h2 * 0 = h1 * h2
    rw [Nat.mul_zero]; rfl
  have u1 : ∀ K ∈ T1, K ∈ 𝒦 := by
    intro K hK; rcases List.mem_append.1 hK with h | h
    · rw [List.eq_of_mem_replicate h]; exact k1
    · rw [List.eq_of_mem_replicate h]; exact hH0
  have u2 : ∀ K ∈ T2, K ∈ 𝒦 := by
    intro K hK; rcases List.mem_append.1 hK with h | h
    · rw [List.eq_of_mem_replicate h]; exact k2
    · rw [List.eq_of_mem_replicate h]; exact hH0
  -- representatives of the inactive unions of `N` graphs
  have hZ := fun N => exists_reps ((multi ℐ N).map mk)
  let Z : Nat → List Graph := fun N => Classical.choose (hZ N)
  have zP : ∀ N, (Z N).Pairwise (fun G H => ¬ Iso G H) := fun N => (Classical.choose_spec (hZ N)).1
  have zM : ∀ N, ∀ z ∈ Z N, ∃ Ks, Un Ks z ∧ Ks.length = N ∧ ∀ K ∈ Ks, K ∈ ℐ := by
    intro N z hz
    obtain ⟨Ks, hK, rfl⟩ := List.mem_map.1 ((Classical.choose_spec (hZ N)).2.1 z hz)
    exact ⟨Ks, mk_spec Ks, multi_mem hK⟩
  have zC : ∀ N Ks G, Un Ks G → Ks.length = N → (∀ K ∈ Ks, K ∈ ℐ) → ∃ z ∈ Z N, Iso G z := by
    intro N Ks G hu hl hK
    obtain ⟨Ls, h3, h4⟩ := multi_cover ℐ N Ks hl hK
    obtain ⟨z, hz, hi⟩ := (Classical.choose_spec (hZ N)).2.2 (mk Ls) (List.mem_map.2 ⟨Ls, h3, rfl⟩)
    exact ⟨z, hz, (un_unique (un_list_perm h4 hu) (mk_spec Ls)).trans hi⟩
  have zI : ∀ N, ∀ z ∈ Z N, ¬ Active r z := by
    intro N z hz
    obtain ⟨Ks, hu, _, hK⟩ := zM N z hz
    exact un_inactive hl hL hu (fun K h => ((iK K).1 (hK K h)).2)
  have zU : ∀ N, (Z N).length ≤ (N + 1) ^ ℐ.length := by
    intro N
    refine Nat.le_trans (length_le_of_cover (N := (multi ℐ N).map mk) (zP N) ?_) ?_
    · intro z hz; exact ⟨z, (Classical.choose_spec (hZ N)).2.1 z hz, Iso.refl _⟩
    · rw [List.length_map]; exact multi_length ℐ N
  -- the doubling step
  have double : ∀ N, 2 * (Z N).length ≤ (Z (c + N)).length := by
    intro N
    obtain ⟨F, fP, fM, fC⟩ := exists_reps ((tuples 𝒦 (c + N)).map mk)
    have fU : ∀ G ∈ F, ∃ Ks, Un Ks G ∧ Ks.length = c + N ∧ ∀ K ∈ Ks, K ∈ 𝒦 := by
      intro G hG
      obtain ⟨Ks, hK, rfl⟩ := List.mem_map.1 (fM G hG)
      exact ⟨Ks, mk_spec Ks, mem_tuples.1 hK⟩
    have fI : ∀ Ks G, Un Ks G → Ks.length = c + N → (∀ K ∈ Ks, K ∈ 𝒦) → ∃ K ∈ F, Iso G K := by
      intro Ks G hu hl hK
      obtain ⟨K, hK', hi⟩ := fC (mk Ks) (List.mem_map.2 ⟨Ks, mem_tuples.2 ⟨hl, hK⟩, rfl⟩)
      exact ⟨K, hK', (un_unique hu (mk_spec Ks)).trans hi⟩
    have closed : ∀ G ∈ F, ∀ H, Step r G H → ∃ K ∈ F, Iso H K := by
      intro G hG H hst
      obtain ⟨Ks, hu, hlen, hK⟩ := fU G hG
      obtain ⟨Ks1, K, Ks2, K', rfl, st, hu'⟩ := un_step hl hL hu hst
      obtain ⟨K'', hK'', hi⟩ := kC K (hK K (by simp)) K' st
      apply fI (Ks1 ++ K'' :: Ks2) H (un_replace hi hu')
      · simpa using hlen
      · intro L hL'
        rcases List.mem_append.1 hL' with h | h
        · exact hK L (by simp [h])
        · rcases List.mem_cons.1 h with rfl | h
          · exact hK''
          · exact hK L (by simp [h])
    have main := count_lemma s hs F fP closed (fun G => ¬ RunLen r G Q) (fun G => ¬ RunLen r G (Q+1))
      (fun G h h' => h h'.pred) (fun G H K h hst hi h' => h (RunLen.succ hst (h'.iso hi.symm)))
    -- the inactive graphs are few
    have upper : F.countP (fun G => decide (¬ RunLen r G (Q+1) ∧ ¬ Active r G)) ≤ (Z (c + N)).length := by
      rw [List.countP_eq_length_filter]
      apply length_le_of_cover (fP.filter _)
      intro G hG
      obtain ⟨hG, hd⟩ := List.mem_filter.1 hG
      have hd := (of_decide_eq_true hd).2
      obtain ⟨Ks, hu, hlen, hK⟩ := fU G hG
      exact zC _ Ks G hu hlen (fun K h => (iK K).2 ⟨hK K h, fun ha => hd (un_active hu (fun L hL => kA L (hK L hL)) h ha)⟩)
    -- the graphs of rank `Q` are many
    have rank : ∀ T : List Graph, T.length = c → (T.map (rk r)).sum = Q → (∀ K ∈ T, K ∈ 𝒦) → ∀ z ∈ Z N,
        ∃ G ∈ F.filter (fun G => decide (¬ RunLen r G (Q+1) ∧ ¬ ¬ RunLen r G Q)), Iso (mk (T ++ [z])) G := by
      intro T hT hsum hTK z hz
      obtain ⟨Ks, hu, hlen, hK⟩ := zM N z hz
      obtain ⟨D, E, w1, w2, w3, w4⟩ := un_append (mk_spec (T ++ [z]))
      obtain ⟨z', D', v1, v2, v3, v4⟩ := w2
      have hE : Iso z E := by
        rw [show D' = [] from v2, List.append_nil] at v4
        exact v1.trans (Iso.of_perm v4.symm)
      have hU : Un (T ++ Ks) (mk (T ++ [z])) := un_perm (un_append_intro w1 (un_iso hu hE) w3) w4.symm
      have hall : ∀ K ∈ T ++ Ks, K ∈ 𝒦 := by
        intro K h; rcases List.mem_append.1 h with h | h
        · exact hTK K h
        · exact ((iK K).1 (hK K h)).1
      have hr := un_rank hl hL hU (fun K h => kA K (hall K h))
      have h0 : (Ks.map (rk r)).sum = 0 := sum_zero (fun K h => rk_inactive (kA K ((iK K).1 (hK K h)).1) ((iK K).1 (hK K h)).2)
      rw [List.map_append, List.sum_append, hsum, h0, Nat.add_zero] at hr
      obtain ⟨G, hG, hi⟩ := fI _ _ hU (by rw [List.length_append, hT, hlen]) hall
      refine ⟨G, List.mem_filter.2 ⟨hG, decide_eq_true ⟨fun h => hr.2 (h.iso hi.symm), fun h => h (hr.1.iso hi)⟩⟩, hi⟩
    have inj : ∀ T : List Graph, ∀ z z', ¬ Iso z z' → ¬ Iso (mk (T ++ [z])) (mk (T ++ [z'])) := by
      intro T z z' hz hi
      apply hz
      obtain ⟨D, E, w1, w2, w3, w4⟩ := un_append (mk_spec (T ++ [z]))
      obtain ⟨D', E', w1', w2', w3', w4'⟩ := un_append (mk_spec (T ++ [z']))
      have single : ∀ {y E : Graph}, Un [y] E → Iso y E := by
        rintro y E ⟨y', D, v1, v2, _, v4⟩
        rw [show D = [] from v2, List.append_nil] at v4
        exact v1.trans (Iso.of_perm v4.symm)
      have h3 : Iso (E ++ D) (E' ++ D') :=
        (Iso.of_perm (List.perm_append_comm.trans w4.symm)).trans (hi.trans (Iso.of_perm (w4'.trans List.perm_append_comm)))
      exact (single w2).trans ((cancel h3 (un_unique w1' w1) w3 w3').trans (single w2').symm)
    have lower : 2 * (Z N).length ≤ F.countP (fun G => decide (¬ RunLen r G (Q+1) ∧ ¬ ¬ RunLen r G Q)) := by
      rw [List.countP_eq_length_filter]
      have hX : 2 * (Z N).length = ((Z N).map (fun z => mk (T1 ++ [z])) ++ (Z N).map (fun z => mk (T2 ++ [z]))).length := by
        rw [List.length_append, List.length_map, List.length_map]; omega
      rw [hX]
      apply length_le_of_cover
      · rw [List.pairwise_append]
        refine ⟨(zP N).map _ (fun z z' h => inj T1 z z' h), (zP N).map _ (fun z z' h => inj T2 z z' h), ?_⟩
        intro G hG H hH hi
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hG
        obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hH
        have hn : A₁ ≠ [] := by
          intro h0
          obtain ⟨H, C, m, hst⟩ := a₁
          have := hst.src.length_eq
          rw [h0] at this
          simp only [List.length_nil, List.length_append, List.length_map] at this
          exact hl (List.eq_nil_of_length_eq_zero (by omega))
        have hA1 : A₁ ∈ T1 ++ [z] := by
          apply List.mem_append.2; left; apply List.mem_append.2; left
          exact List.mem_replicate.2 ⟨by omega, rfl⟩
        obtain ⟨K, hK, hcK⟩ := un_comp c₁ hn (mk_spec (T2 ++ [z'])) (hasComp_iso (un_mem_comp (mk_spec _) hA1) hi)
        rcases List.mem_append.1 hK with hK | hK
        · rcases List.mem_append.1 hK with hK | hK
          · rw [List.eq_of_mem_replicate hK] at hcK
            exact hne (hasComp_conn c₂ hn hcK)
          · rw [List.eq_of_mem_replicate hK] at hcK
            exact hH0' (hasComp_active hcK a₁)
        · rw [List.mem_singleton.1 hK] at hcK
          exact zI N z' hz' (hasComp_active hcK a₁)
      · intro G hG
        rcases List.mem_append.1 hG with hG | hG
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hG; exact rank T1 t1 s1 u1 z hz
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hG; exact rank T2 t2 s2 u2 z hz
    exact Nat.le_trans lower (Nat.le_trans main upper)
  -- exponential growth against a polynomial bound
  have grow : ∀ k, 2 ^ k ≤ (Z (k * c)).length := by
    intro k
    induction k with
    | zero =>
      obtain ⟨z, hz, _⟩ := zC 0 [] [] rfl rfl (by simp)
      rw [Nat.zero_mul]
      exact List.length_pos_of_mem hz
    | succ k ih =>
      have h3 := double (k * c)
      have h4 : (k + 1) * c = c + k * c := by rw [Nat.succ_mul]; omega
      rw [h4, Nat.pow_succ]; omega
  obtain ⟨k, hk⟩ := exp_beats_poly c ℐ.length
  have h3 := grow k
  have h4 := zU (k * c)
  omega

theorem conn_double {L : Graph} {e : Edge} (h : Conn L) (he : e ∈ L) : Conn (e :: L) := by
  rintro P hP ⟨w, hw, hPw⟩ v hv
  have hV : ∀ u, V (e :: L) u → V L u := by
    intro u hu; rcases V_cons.1 hu with h1 | h1
    · rcases h1 with rfl | rfl
      · exact V_fst he
      · exact V_snd he
    · exact h1
  exact h P (fun d hd => hP d (List.mem_cons_of_mem _ hd)) ⟨w, hV w hw, hPw⟩ v (hV v hv)

/-- A terminating rule with a connected left-hand side has no reversible scheduler. -/
theorem terminating_connected {r : Rule} (hL : Conn r.lhs) (h : ∀ G, Halts r G) : ¬ ∃ s : Scheduler r, s.Reversible := by
  have hl := lhs_ne_nil (h [])
  obtain ⟨e, L, hr⟩ := List.exists_cons_of_ne_nil hl
  have he : e ∈ r.lhs := by rw [hr]; exact List.mem_cons_self
  have hid : r.lhs.map (ren id) = r.lhs := map_ren_id (fun _ _ => rfl)
  have a1 : Active r r.lhs := by
    obtain ⟨m, _, hs⟩ := step_of_match (r := r) (G := r.lhs) (C := []) (m := id) (fun _ _ _ _ h => h) (by rw [hid]; simp)
    exact ⟨_, _, _, hs⟩
  have a2 : Active r (e :: r.lhs) := by
    obtain ⟨m, _, hs⟩ := step_of_match (r := r) (G := e :: r.lhs) (C := [e]) (m := id) (fun _ _ _ _ h => h) (by rw [hid]; simp)
    exact ⟨_, _, _, hs⟩
  exact halting_connected hL hL (conn_double hL he) a1 a2 (fun hi => by have := hi.length; simp at this) (h _) (h _)

end Sched
