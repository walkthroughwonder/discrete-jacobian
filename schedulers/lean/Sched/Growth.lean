/-
  Sched/Growth.lean -- the ten rules with one edge on the left that add one edge attached to an old vertex.  They are non-interfering,
  so all of them have a fair reversible scheduler (`fair_edge`, `fair_leaf` and mirror images).
-/
import Sched.Leaf
namespace Sched

/-- Rename the variables of a rule. -/
theorem stepAt_of_equiv {r r' : Rule} (π : Nat → Nat) (hπ : ∀ x y, π x = π y → x = y)
    (hl : (r'.lhs.map (ren π)).Perm r.lhs) (hr : (r'.rhs.map (ren π)).Perm r.rhs) {G H C : Graph} {m : Nat → Nat}
    (h : StepAt r G H C m) : StepAt r' G H C (fun x => m (π x)) := by
  have v1 : ∀ x, V r'.lhs x ↔ V r.lhs (π x) := by
    intro x
    rw [← V_perm hl, V_map]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => hπ _ _ hxy ▸ hy⟩
  have v2 : ∀ x, V r'.rhs x ↔ V r.rhs (π x) := by
    intro x
    rw [← V_perm hr, V_map]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => hπ _ _ hxy ▸ hy⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    exact hπ _ _ (h.inj _ _ (hx.imp (v1 x).1 (v2 x).1) (hy.imp (v1 y).1 (v2 y).1) hxy)
  · intro x hx
    exact h.new (π x) ⟨(v2 x).1 hx.1, fun hh => hx.2 ((v1 x).2 hh)⟩
  · have := hl.map (ren m)
    rw [map_ren_ren] at this
    exact h.src.trans (this.symm.append_left C)
  · have := hr.map (ren m)
    rw [map_ren_ren] at this
    exact h.tgt.trans (this.symm.append_left C)

theorem fits_of_equiv {r r' : Rule} (π : Nat → Nat) (hπ : ∀ x y, π x = π y → x = y)
    (hl : (r'.lhs.map (ren π)).Perm r.lhs) {G : Graph} {m : Nat → Nat} (h : Fits r G m) : Fits r' G (fun x => m (π x)) := by
  obtain ⟨h1, C, hC⟩ := h
  refine ⟨fun x y hx hy hxy => hπ _ _ (h1 _ _ ((V_perm hl).1 (V_map.2 ⟨x, hx, rfl⟩)) ((V_perm hl).1 (V_map.2 ⟨y, hy, rfl⟩)) hxy), C, ?_⟩
  have := hl.map (ren m)
  rw [map_ren_ren] at this
  exact hC.trans (this.symm.append_left C)

theorem step_of_equiv {r r' : Rule} (π : Nat → Nat) (hπ : ∀ x y, π x = π y → x = y)
    (hl : (r'.lhs.map (ren π)).Perm r.lhs) (hr : (r'.rhs.map (ren π)).Perm r.rhs) {G H : Graph} :
    Step r G H → Step r' G H := fun ⟨C, _, h⟩ => ⟨C, _, stepAt_of_equiv π hπ hl hr h⟩

theorem reversible_congr {r r' : Rule} (h1 : ∀ G H, Step r G H → Step r' G H) (h2 : ∀ G H, Step r' G H → Step r G H)
    (h : ∃ s : Scheduler r, s.Reversible) : ∃ s : Scheduler r', s.Reversible := by
  obtain ⟨s, hs⟩ := h
  have act : ∀ G, Active r' G → Active r G := fun G ⟨H, hH⟩ => ⟨H, h2 G H hH⟩
  exact ⟨⟨s.next, fun G hG => h1 _ _ (s.step G (act G hG)), s.iso⟩, fun G G' hG hG' => hs G G' (act G hG) (act G' hG')⟩

/-- exchange the variables 0 and 1 -/
def sw (x : Nat) : Nat := if x = 0 then 1 else if x = 1 then 0 else x

theorem sw_inj : ∀ x y, sw x = sw y → x = y := by
  intro x y h; unfold sw at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

/-- For rules whose mirror image is obtained by exchanging the variables 0 and 1. -/
theorem reversible_mirror {r r' : Rule} (hl : (r'.lhs.map (ren sw)).Perm r.op.lhs) (hr : (r'.rhs.map (ren sw)).Perm r.op.rhs)
    (hl' : (r.op.lhs.map (ren sw)).Perm r'.lhs) (hr' : (r.op.rhs.map (ren sw)).Perm r'.rhs)
    (h : ∃ s : Scheduler r, s.Reversible) : ∃ s : Scheduler r', s.Reversible :=
  reversible_congr (fun _ _ => step_of_equiv sw sw_inj hl hr) (fun _ _ => step_of_equiv sw sw_inj hl' hr') (reversible_op h)

theorem sw_sw (x : Nat) : sw (sw x) = x := by
  unfold sw; split
  · simp_all
  · split <;> simp_all

/-- The same for fair schedulers; `site' m` is the site of `m` in terms of the new names. -/
theorem fair_mirror {r r' : Rule} {site site' : (Nat → Nat) → Edge} (hl : (r'.lhs.map (ren sw)).Perm r.op.lhs)
    (hr : (r'.rhs.map (ren sw)).Perm r.op.rhs) (hl' : (r.op.lhs.map (ren sw)).Perm r'.lhs) (hr' : (r.op.rhs.map (ren sw)).Perm r'.rhs)
    (hs : ∀ m, site' (fun x => m (sw x)) = site m) (h : ∃ s : Scheduler r, s.Reversible ∧ s.Fair site) :
    ∃ s : Scheduler r', s.Reversible ∧ s.Fair site' := by
  obtain ⟨s, h1, h2⟩ := fair_op h
  have to : ∀ {G H}, Step r.op G H → Step r' G H := step_of_equiv sw sw_inj hl hr
  have fro : ∀ {G H}, Step r' G H → Step r.op G H := step_of_equiv sw sw_inj hl' hr'
  have act : ∀ G, Active r' G → Active r.op G := fun G ⟨H, hH⟩ => ⟨H, fro hH⟩
  let s' : Scheduler r' := ⟨s.next, fun G hG => to (s.step G (act G hG)), s.iso⟩
  have hrun : ∀ n G, s'.run n G = s.run n G := by
    intro n G
    induction n with
    | zero => rfl
    | succ n ih => show s.next (s'.run n G) = s.next (s.run n G); rw [ih]
  refine ⟨s', fun G G' hG hG' => h1 G G' (act G hG) (act G' hG'), fun G hG n m hm => ?_⟩
  rw [hrun] at hm
  obtain ⟨k, hk, C, m', hst, he⟩ := h2 G (act G hG) n _ (fits_of_equiv sw sw_inj hl' hm)
  refine ⟨k, hk, C, fun x => m' (sw x), by rw [hrun, hrun]; exact stepAt_of_equiv sw sw_inj hl hr hst, ?_⟩
  rw [hs, he, ← hs]
  exact congrArg site' (funext fun x => by simp only [sw_sw])

theorem fits_of_mem {e : Edge} {R : Graph} {G : Graph} {m : Nat → Nat} (hinj : InjOn m (V [e]))
    (h : ren m e ∈ G) : Fits ⟨[e], R⟩ G m :=
  ⟨hinj, G.erase (ren m e), (List.perm_cons_erase h).trans (List.perm_append_comm (l₁ := [ren m e]))⟩

/-- If the left-hand side is one edge, only a match that uses the new edge can create a site. -/
theorem ni_single {e f : Edge} {R : Graph} {site : (Nat → Nat) → Edge} {load : Graph → Edge → Nat} (he : R.Perm ([e] ++ [f]))
    (key : ∀ G H C m m', StepAt ⟨[e], R⟩ G H C m → Fits ⟨[e], R⟩ H m' → ren m' e = ren m f → 0 < load H (site m') →
      site m' = site m) : NonInterfering ⟨[e], R⟩ site load := by
  intro G H C m m' h h' hl
  have h1 : ren m' e ∈ H := by obtain ⟨_, D, hD⟩ := h'; exact hD.mem_iff.2 (by simp)
  rcases List.mem_append.1 ((rhs_split (r := ⟨[e], R⟩) he h).mem_iff.1 h1) with h2 | h2
  · exact ⟨m', fits_of_mem h'.1 h2, rfl⟩
  · exact ⟨m, h.fits, (key _ _ _ _ _ h h' (List.mem_singleton.1 h2) hl).symm⟩

theorem ne01 {R H : Graph} {m : Nat → Nat} (h : Fits ⟨[(0,1)], R⟩ H m) : m 0 ≠ m 1 :=
  fun hh => absurd (h.1 0 1 ⟨(0,1), by simp, Or.inl rfl⟩ ⟨(0,1), by simp, Or.inr rfl⟩ hh) (by omega)

/-! ### the ten rules -/

/-- The rule has a reversible scheduler that is fair to the sites given by `site`. -/
def HasFair (r : Rule) (site : (Nat → Nat) → Edge) : Prop := ∃ s : Scheduler r, s.Reversible ∧ s.Fair site

theorem HasFair.reversible {r : Rule} {site : (Nat → Nat) → Edge} (h : HasFair r site) : ∃ s : Scheduler r, s.Reversible := by
  obtain ⟨s, hs, _⟩ := h; exact ⟨s, hs⟩

/-- `a→a ⟹ a→a, a→a` -/
theorem f_loop_loop : HasFair ⟨[(0,0)], [(0,0),(0,0)]⟩ (fun m => (m 0, m 0)) :=
  fair_edge (e := (0,0)) (List.Perm.refl _) (by constructor <;> exact ⟨(0,0), by simp, Or.inl rfl⟩)
    (ni_single (f := (0,0)) (List.Perm.refl _) (fun _ _ _ _ _ _ _ hh _ => hh))

/-- `a→b ⟹ a→b, a→b` -/
theorem f_double : HasFair ⟨[(0,1)], [(0,1),(0,1)]⟩ (fun m => (m 0, m 1)) :=
  fair_edge (e := (0,1)) (List.Perm.refl _) ⟨⟨(0,1), by simp, Or.inl rfl⟩, ⟨(0,1), by simp, Or.inr rfl⟩⟩
    (ni_single (f := (0,1)) (List.Perm.refl _) (fun _ _ _ _ _ _ _ hh _ => hh))

/-- `a→b ⟹ a→b, b→b` -/
theorem f_loop_head : HasFair ⟨[(0,1)], [(0,1),(1,1)]⟩ (fun m => (m 1, m 1)) :=
  fair_edge (e := (1,1)) (List.Perm.refl _) (by constructor <;> exact ⟨(0,1), by simp, Or.inr rfl⟩)
    (ni_single (f := (1,1)) (List.Perm.refl _) (fun _ _ _ _ _ _ h' hh _ =>
      absurd ((congrArg Prod.fst hh).trans (congrArg Prod.snd hh).symm) (ne01 h')))

/-- `a→b ⟹ a→a, a→b` -/
theorem f_loop_tail : HasFair ⟨[(0,1)], [(0,0),(0,1)]⟩ (fun m => (m 0, m 0)) :=
  fair_edge (e := (0,0)) (List.Perm.swap _ _ _) (by constructor <;> exact ⟨(0,1), by simp, Or.inl rfl⟩)
    (ni_single (f := (0,0)) (List.Perm.swap _ _ _) (fun _ _ _ _ _ _ h' hh _ =>
      absurd ((congrArg Prod.fst hh).trans (congrArg Prod.snd hh).symm) (ne01 h')))

/-- `a→a ⟹ a→a, a→b` -/
theorem f_leaf_loop : HasFair ⟨[(0,0)], [(0,0),(0,1)]⟩ (fun m => (m 0, m 0)) := by
  refine fair_leaf (x := 0) (c := 1) (List.Perm.refl _) ⟨(0,0), by simp, Or.inl rfl⟩ ?_ ?_
  · rintro ⟨e, he, hv⟩; simp at he; subst he; simp at hv
  · refine ni_single (f := (0,1)) (List.Perm.refl _) (fun _ _ _ m m' h _ hh _ => ?_)
    have h1 : m 0 = m 1 := (congrArg Prod.fst hh).symm.trans (congrArg Prod.snd hh)
    exact absurd (h.inj 0 1 (Or.inl ⟨(0,0), by simp, Or.inl rfl⟩) (Or.inr ⟨(0,1), by simp, Or.inr rfl⟩) h1) (by omega)

/-- `a→b ⟹ a→b, a→c` -/
theorem f_leaf_tail : HasFair ⟨[(0,1)], [(0,1),(0,2)]⟩ (fun m => (m 0, m 0)) := by
  refine fair_leaf (x := 0) (c := 2) (List.Perm.refl _) ⟨(0,1), by simp, Or.inl rfl⟩ ?_ ?_
  · rintro ⟨e, he, hv⟩; simp at he; subst he; simp at hv
  · refine ni_single (f := (0,2)) (List.Perm.refl _) (fun _ _ _ m m' _ _ hh _ => ?_)
    have h1 : m' 0 = m 0 := congrArg Prod.fst hh
    simp only [h1]

/-- `a→b ⟹ a→b, b→c`: here every step creates a site, the new leaf, and its load is zero. -/
theorem f_leaf_head : HasFair ⟨[(0,1)], [(0,1),(1,2)]⟩ (fun m => (m 1, m 1)) := by
  have hc : ¬ V [((0:Nat),(1:Nat))] 2 := by rintro ⟨e, he, hv⟩; simp at he; subst he; simp at hv
  refine fair_leaf (x := 1) (c := 2) (List.Perm.refl _) ⟨(0,1), by simp, Or.inr rfl⟩ hc ?_
  refine ni_single (f := (1,2)) (List.Perm.refl _) (fun G H C m m' h _ hh hl => ?_)
  have h1 : m' 1 = m 2 := congrArg Prod.snd hh
  have hf : (⟨[(0,1)], [(0,1),(1,2)]⟩ : Rule).fresh 2 := ⟨⟨(1,2), by simp, Or.inr rfl⟩, hc⟩
  have hH : H.Perm (G ++ [(m 1, m 2)]) := rhs_split (r := ⟨[(0,1)], [(0,1),(1,2)]⟩) (e := (1,2)) (List.Perm.refl _) h
  obtain ⟨d, hd, hd'⟩ := List.countP_pos_iff.1 hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hd'
  rcases List.mem_append.1 (hH.mem_iff.1 hd) with h3 | h3
  · exact absurd (h1 ▸ hd'.1 ▸ V_fst h3) (h.new 2 hf)
  · have h4 : m 1 = m 2 := by rw [← h1, ← hd'.1, List.mem_singleton.1 h3]
    exact absurd (h.inj 1 2 (Or.inl ⟨(0,1), by simp, Or.inr rfl⟩) (Or.inr hf.1) h4) (by omega)

/-- `a→a ⟹ a→a, b→a` -/
theorem f_leaf_loop' : HasFair ⟨[(0,0)], [(0,0),(1,0)]⟩ (fun m => (m 0, m 0)) := fair_op f_leaf_loop

/-- `a→b ⟹ a→b, c→b` -/
theorem f_leaf_tail' : HasFair ⟨[(0,1)], [(0,1),(2,1)]⟩ (fun m => (m 1, m 1)) :=
  fair_mirror (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) f_leaf_tail

/-- `a→b ⟹ a→b, c→a` -/
theorem f_leaf_head' : HasFair ⟨[(0,1)], [(0,1),(2,0)]⟩ (fun m => (m 0, m 0)) :=
  fair_mirror (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) f_leaf_head

/-- The ten rules with one edge on the left that add an edge at an old vertex, each with its site. -/
def adding : List (Rule × ((Nat → Nat) → Edge)) := [
  (⟨[(0,0)], [(0,0),(0,0)]⟩, fun m => (m 0, m 0)), (⟨[(0,0)], [(0,0),(0,1)]⟩, fun m => (m 0, m 0)),
  (⟨[(0,0)], [(0,0),(1,0)]⟩, fun m => (m 0, m 0)), (⟨[(0,1)], [(0,1),(0,1)]⟩, fun m => (m 0, m 1)),
  (⟨[(0,1)], [(0,0),(0,1)]⟩, fun m => (m 0, m 0)), (⟨[(0,1)], [(0,1),(1,1)]⟩, fun m => (m 1, m 1)),
  (⟨[(0,1)], [(0,1),(0,2)]⟩, fun m => (m 0, m 0)), (⟨[(0,1)], [(0,1),(2,1)]⟩, fun m => (m 1, m 1)),
  (⟨[(0,1)], [(0,1),(1,2)]⟩, fun m => (m 1, m 1)), (⟨[(0,1)], [(0,1),(2,0)]⟩, fun m => (m 0, m 0))]

theorem adding_fair : ∀ p ∈ adding, HasFair p.1 p.2 := by
  intro p hp
  simp only [adding, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact f_loop_loop
  · exact f_leaf_loop
  · exact f_leaf_loop'
  · exact f_double
  · exact f_loop_tail
  · exact f_loop_head
  · exact f_leaf_tail
  · exact f_leaf_tail'
  · exact f_leaf_head
  · exact f_leaf_head'

end Sched
