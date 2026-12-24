/-
  Sched/AddOld.lean -- rules `L ⟹ L + e` that add an edge `e` between two old vertices.  The site of a match `m` is the pair `m(e)`,
  and its load is the number of edges that join this pair.
-/
import Sched.Fair
namespace Sched

/-- In every run of `s`, whenever there is a match, its site is used in some later step. -/
def Scheduler.Fair {r : Rule} (s : Scheduler r) (site : (Nat → Nat) → Edge) : Prop :=
  ∀ G, Active r G → ∀ n m, Fits r (s.run n G) m →
    ∃ k, n ≤ k ∧ ∃ C m', StepAt r (s.run k G) (s.run (k + 1) G) C m' ∧ site m' = site m

/-- sites and loads of a rule that adds an edge between two old vertices -/
def edgeFeeding {r : Rule} {e : Edge} (he : r.rhs.Perm (r.lhs ++ [e])) (hold : V r.lhs e.1 ∧ V r.lhs e.2)
    (hni : NonInterfering r (fun m => ren m e) (fun G z => G.count z)) : Feeding r where
  S G z := ∃ m, Fits r G m ∧ ren m e = z
  load G z := G.count z
  F G z H := ∃ C m, StepAt r G H C m ∧ ren m e = z
  step := fun ⟨C, m, h, _⟩ => ⟨C, m, h⟩
  of_step := fun ⟨C, m, h⟩ => ⟨_, C, m, h, rfl⟩
  site := fun ⟨_, m, h, hz⟩ => ⟨m, h.fits, hz⟩
  ex := by
    rintro G z ⟨m, ⟨h1, C, hC⟩, rfl⟩
    obtain ⟨m', h2, hs⟩ := step_of_match h1 hC
    exact ⟨_, C, m', hs, by simp only [ren, h2 _ hold.1, h2 _ hold.2]⟩
  len := by
    rintro G H ⟨C, m, h⟩
    have := (rhs_split he h).length_eq; simpa using this
  bound := List.count_le_length
  persist := by
    rintro G H z y ⟨C, m, h, _⟩ ⟨m', h', hy⟩
    exact ⟨m', h'.mono (rhs_split he h), hy⟩
  created := by
    rintro G H z y ⟨C, m, h, _⟩ ⟨m', h', rfl⟩ hl
    exact hni _ _ _ _ _ h h' hl
  own := by
    rintro G H z ⟨C, m, h, rfl⟩
    rw [(rhs_split he h).count_eq, List.count_append]; simp
  other := by
    rintro G H z y ⟨C, m, h, rfl⟩ _ hne
    have : ¬ ren m e = y := fun hh => hne hh.symm
    rw [(rhs_split he h).count_eq, List.count_append, List.count_singleton]; simp [this]
  keep := by
    rintro G H z y ⟨C, m, h, rfl⟩ _ hne _
    have : ¬ ren m e = y := fun hh => hne hh.symm
    rw [(rhs_split he h).count_eq, List.count_append, List.count_singleton]; simp [this]
  comm := by
    rintro G H G' H' y z ⟨C, m, h, rfl⟩ ⟨C', m', h', rfl⟩ ⟨C'', m'', h'', h3⟩ hne _
    have e1 := (rhs_split he h).count_eq
    have e2 := (rhs_split he h').count_eq
    have e3 := (rhs_split he h'').count_eq
    rw [h3] at e3
    refine ⟨?_, fun v _ hv => ?_⟩
    · rw [e3, e1, List.count_append, e2, List.count_append, List.count_append]; simp; omega
    · have : ¬ ren m' e = v := fun hh => hv hh.symm
      rw [e3, e1, List.count_append, e2, List.count_append, List.count_append, List.count_singleton (b := ren m' e)]; simp [this]
  iso := by
    rintro G G' φ z hφ hp ⟨m, h, rfl⟩
    refine ⟨⟨_, h.rename hφ hp, rfl⟩, ?_⟩
    rw [← hp.count_eq]
    exact count_map_ren hφ (ren m e) ⟨h.vertex hold.1, h.vertex hold.2⟩ G (fun _ h => h)
  ends := by rintro G z ⟨m, h, rfl⟩; exact ⟨h.vertex hold.1, h.vertex hold.2⟩
  undo := by
    rintro G G' H H' z z' φ ⟨C, m, h, rfl⟩ ⟨C', m', h', rfl⟩ hφ hp hs
    have pH := rhs_split he h
    have pH' := rhs_split he h'
    have hsub : ∀ v, V G v → V H v := fun v hv => (V_perm pH).2 (V_append.2 (Or.inl hv))
    refine (iso_map (fun x y hx hy => hφ x y (hsub x hx) (hsub y hy))).trans (Iso.of_perm ?_)
    have h6 := (hp.symm.trans (pH.map (ren φ))).symm
    rw [List.map_append, List.map_singleton, hs] at h6
    exact (List.perm_append_right_iff _).1 (h6.trans pH')

/-- Feed the largest: the step adds a copy of the edge `e` at a site where `G` has the largest number of copies. -/
def FeedEdge (r : Rule) (e : Edge) (G H : Graph) : Prop :=
  ∃ C m, StepAt r G H C m ∧ ∀ m', Fits r G m' → G.count (ren m' e) ≤ G.count (ren m e)

/-- **Feed the largest, new edge between old vertices.** -/
theorem feed_edge {r : Rule} {e : Edge} (he : r.rhs.Perm (r.lhs ++ [e])) (hold : V r.lhs e.1 ∧ V r.lhs e.2)
    (hni : NonInterfering r (fun m => ren m e) (fun G z => G.count z)) : ReversibleUnder r (FeedEdge r e) := by
  have h : FeedEdge r e = (edgeFeeding he hold hni).Largest := by
    funext G H; apply propext; constructor
    · rintro ⟨C, m, h, hm⟩; exact ⟨_, ⟨C, m, h, rfl⟩, by rintro y ⟨m', h', rfl⟩; exact hm m' h'⟩
    · rintro ⟨_, ⟨C, m, h, rfl⟩, hm⟩; exact ⟨C, m, h, fun m' h' => hm _ ⟨m', h', rfl⟩⟩
  rw [h]; exact Feeding.feed _

theorem add_old_edge {r : Rule} {e : Edge} (he : r.rhs.Perm (r.lhs ++ [e])) (hold : V r.lhs e.1 ∧ V r.lhs e.2)
    (hni : NonInterfering r (fun m => ren m e) (fun G z => G.count z)) : ∃ s : Scheduler r, s.Reversible :=
  (feed_edge he hold hni).exists

/-- **Fair schedulers, new edge between old vertices.** -/
theorem fair_edge {r : Rule} {e : Edge} (he : r.rhs.Perm (r.lhs ++ [e])) (hold : V r.lhs e.1 ∧ V r.lhs e.2)
    (hni : NonInterfering r (fun m => ren m e) (fun G z => G.count z)) :
    ∃ s : Scheduler r, s.Reversible ∧ s.Fair (fun m => ren m e) := by
  obtain ⟨s, h1, h2⟩ := (edgeFeeding he hold hni).fair
  exact ⟨s, h1, fun G hG n m hm => h2 G hG n _ ⟨m, hm, rfl⟩⟩

end Sched
