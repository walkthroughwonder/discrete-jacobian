/-
  Sched/Basic.lean -- graphs, isomorphism, rules, steps, schedulers.
  Self-contained: Lean 4 core only.

  A graph is a finite directed multigraph (loops and parallel edges allowed), given by the list
  of its edges; the order of the list is irrelevant (`List.Perm`).  A vertex exists only as an
  endpoint of an edge.
-/
namespace Sched

abbrev Edge := Nat × Nat
abbrev Graph := List Edge

/-- Rename the endpoints of an edge. -/
def ren (f : Nat → Nat) (e : Edge) : Edge := (f e.1, f e.2)

/-- `v` is a vertex of `G`. -/
def V (G : Graph) (v : Nat) : Prop := ∃ e ∈ G, e.1 = v ∨ e.2 = v

def InjOn (f : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ x y, P x → P y → f x = f y → x = y

/-- Isomorphism: an injective renaming of vertices carries `G` to `H`. -/
def Iso (G H : Graph) : Prop := ∃ f, InjOn f (V G) ∧ (G.map (ren f)).Perm H

/-! ### vertices -/

@[simp] theorem V_nil (v : Nat) : ¬ V [] v := by simp [V]

theorem V_append {G H : Graph} {v : Nat} : V (G ++ H) v ↔ V G v ∨ V H v := by
  constructor
  · rintro ⟨e, he, h⟩
    rcases List.mem_append.1 he with h1 | h1
    · exact Or.inl ⟨e, h1, h⟩
    · exact Or.inr ⟨e, h1, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, List.mem_append.2 (Or.inl he), h⟩
    · exact ⟨e, List.mem_append.2 (Or.inr he), h⟩

theorem V_cons {e : Edge} {G : Graph} {v : Nat} : V (e :: G) v ↔ (e.1 = v ∨ e.2 = v) ∨ V G v := by
  constructor
  · rintro ⟨d, hd, h⟩
    rcases List.mem_cons.1 hd with rfl | h1
    · exact Or.inl h
    · exact Or.inr ⟨d, h1, h⟩
  · rintro (h | ⟨d, hd, h⟩)
    · exact ⟨e, List.mem_cons_self, h⟩
    · exact ⟨d, List.mem_cons_of_mem _ hd, h⟩

theorem V_perm {G H : Graph} (h : G.Perm H) {v : Nat} : V G v ↔ V H v := by
  constructor
  · rintro ⟨e, he, hv⟩; exact ⟨e, h.mem_iff.1 he, hv⟩
  · rintro ⟨e, he, hv⟩; exact ⟨e, h.mem_iff.2 he, hv⟩

theorem V_map {f : Nat → Nat} {G : Graph} {w : Nat} :
    V (G.map (ren f)) w ↔ ∃ v, V G v ∧ f v = w := by
  constructor
  · rintro ⟨e, he, hw⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    rcases hw with h | h
    · exact ⟨d.1, ⟨d, hd, Or.inl rfl⟩, h⟩
    · exact ⟨d.2, ⟨d, hd, Or.inr rfl⟩, h⟩
  · rintro ⟨v, ⟨d, hd, hv⟩, rfl⟩
    refine ⟨ren f d, List.mem_map.2 ⟨d, hd, rfl⟩, ?_⟩
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem V_fst {G : Graph} {e : Edge} (h : e ∈ G) : V G e.1 := ⟨e, h, Or.inl rfl⟩
theorem V_snd {G : Graph} {e : Edge} (h : e ∈ G) : V G e.2 := ⟨e, h, Or.inr rfl⟩

/-! ### renaming -/

theorem ren_ren (f g : Nat → Nat) (e : Edge) : ren g (ren f e) = ren (fun x => g (f x)) e := rfl

theorem map_ren_ren (f g : Nat → Nat) (G : Graph) :
    (G.map (ren f)).map (ren g) = G.map (ren (fun x => g (f x))) := by
  rw [List.map_map]; rfl

theorem map_ren_congr {f g : Nat → Nat} {G : Graph} (h : ∀ v, V G v → f v = g v) :
    G.map (ren f) = G.map (ren g) := by
  apply List.map_congr_left
  intro e he
  simp only [ren, h e.1 (V_fst he), h e.2 (V_snd he)]

theorem map_ren_id {G : Graph} {f : Nat → Nat} (h : ∀ v, V G v → f v = v) : G.map (ren f) = G := by
  rw [map_ren_congr (g := id) (by simpa using h)]
  have : ren id = id := by funext e; rfl
  rw [this, List.map_id]

theorem ren_injOn {f : Nat → Nat} {G : Graph} (hf : InjOn f (V G)) {d e : Edge}
    (hd : V G d.1 ∧ V G d.2) (he : V G e.1 ∧ V G e.2) (h : ren f d = ren f e) : d = e := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (hf _ _ hd.1 he.1 h1) (hf _ _ hd.2 he.2 h2)

/-- Multiplicities are carried along by a renaming that is injective on the vertices involved. -/
theorem count_map_ren {f : Nat → Nat} {P : Nat → Prop} (hf : InjOn f P) (e : Edge)
    (he : P e.1 ∧ P e.2) : ∀ (G : Graph), (∀ v, V G v → P v) →
    (G.map (ren f)).count (ren f e) = G.count e
  | [], _ => rfl
  | d :: G, hG => by
    have ih := count_map_ren hf e he G (fun v hv => hG v (V_cons.2 (Or.inr hv)))
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    congr 1
    have hd : P d.1 ∧ P d.2 := ⟨hG _ (V_cons.2 (Or.inl (Or.inl rfl))), hG _ (V_cons.2 (Or.inl (Or.inr rfl)))⟩
    by_cases h : d = e
    · subst h; simp
    · have h' : ren f d ≠ ren f e := by
        intro hh
        exact h (Prod.ext (hf _ _ hd.1 he.1 (congrArg Prod.fst hh)) (hf _ _ hd.2 he.2 (congrArg Prod.snd hh)))
      simp [h, h']

/-! ### isomorphism is an equivalence relation -/

theorem Iso.of_perm {G H : Graph} (h : G.Perm H) : Iso G H :=
  ⟨id, fun _ _ _ _ h => h, by rw [map_ren_id (f := id) (fun _ _ => rfl)]; exact h⟩

theorem Iso.refl (G : Graph) : Iso G G := Iso.of_perm (List.Perm.refl G)

theorem Iso.trans {G H K : Graph} : Iso G H → Iso H K → Iso G K := by
  rintro ⟨f, hf, hp⟩ ⟨g, hg, hq⟩
  refine ⟨fun x => g (f x), ?_, ?_⟩
  · intro x y hx hy hxy
    have h1 : V H (f x) := (V_perm hp).1 (V_map.2 ⟨x, hx, rfl⟩)
    have h2 : V H (f y) := (V_perm hp).1 (V_map.2 ⟨y, hy, rfl⟩)
    exact hf x y hx hy (hg _ _ h1 h2 hxy)
  · rw [← map_ren_ren]
    exact (hp.map (ren g)).trans hq

/-- A left inverse on the vertices of `G`. -/
theorem exists_leftInv {f : Nat → Nat} {G : Graph} (hf : InjOn f (V G)) :
    ∃ g : Nat → Nat, ∀ v, V G v → g (f v) = v := by
  classical
  refine ⟨fun w => if h : ∃ v, V G v ∧ f v = w then Classical.choose h else 0, ?_⟩
  intro v hv
  have h : ∃ u, V G u ∧ f u = f v := ⟨v, hv, rfl⟩
  simp only [h, dite_eq_left]
  exact hf _ _ (Classical.choose_spec h).1 hv (Classical.choose_spec h).2

theorem Iso.symm {G H : Graph} : Iso G H → Iso H G := by
  rintro ⟨f, hf, hp⟩
  obtain ⟨g, hg⟩ := exists_leftInv hf
  refine ⟨g, ?_, ?_⟩
  · intro x y hx hy hxy
    obtain ⟨u, hu, rfl⟩ := V_map.1 ((V_perm hp).2 hx)
    obtain ⟨v, hv, rfl⟩ := V_map.1 ((V_perm hp).2 hy)
    rw [hg u hu, hg v hv] at hxy
    rw [hxy]
  · have h1 : (H.map (ren g)).Perm ((G.map (ren f)).map (ren g)) := (hp.symm).map (ren g)
    rw [map_ren_ren, map_ren_id (f := fun x => g (f x)) (by intro v hv; exact hg v hv)] at h1
    exact h1

theorem Iso.length {G H : Graph} : Iso G H → G.length = H.length := by
  rintro ⟨f, _, hp⟩
  simpa using hp.length_eq

/-- Extend an injective renaming to finitely many further vertices is never needed; what is needed
    is a vertex outside any given finite graph. -/
def top (G : Graph) : Nat := G.foldr (fun e n => max (max e.1 e.2 + 1) n) 0

theorem lt_top {G : Graph} {v : Nat} : V G v → v < top G := by
  induction G with
  | nil => intro h; exact absurd h (V_nil v)
  | cons e G ih =>
    intro h
    simp only [top, List.foldr_cons]
    rcases V_cons.1 h with h | h
    · rcases h with rfl | rfl <;> omega
    · have := ih h
      simp only [top] at this
      omega

/-! ### rules, steps, schedulers -/

structure Rule where
  lhs : Graph
  rhs : Graph
deriving DecidableEq, Repr

/-- `x` is a variable of the rule. -/
def Rule.var (r : Rule) (x : Nat) : Prop := V r.lhs x ∨ V r.rhs x

/-- `x` stands for a vertex created by the rule. -/
def Rule.fresh (r : Rule) (x : Nat) : Prop := V r.rhs x ∧ ¬ V r.lhs x

/-- `r` rewrites `G` to `H` at the match `m`, in the context `C`:  `G = C + m(L)`, `H = C + m(R)`,
    the match is injective on the variables, and created vertices are new. -/
structure StepAt (r : Rule) (G H C : Graph) (m : Nat → Nat) : Prop where
  inj : InjOn m r.var
  new : ∀ x, r.fresh x → ¬ V G (m x)
  src : G.Perm (C ++ r.lhs.map (ren m))
  tgt : H.Perm (C ++ r.rhs.map (ren m))

def Step (r : Rule) (G H : Graph) : Prop := ∃ C m, StepAt r G H C m

/-- The rule applies to `G`. -/
def Active (r : Rule) (G : Graph) : Prop := ∃ H, Step r G H

/-- A scheduler picks one successor for every graph to which the rule applies, and it cannot see
    the names of the vertices: isomorphic graphs get isomorphic successors. -/
structure Scheduler (r : Rule) where
  next : Graph → Graph
  step : ∀ G, Active r G → Step r G (next G)
  iso : ∀ G G', Iso G G' → Iso (next G) (next G')

/-- The deterministic system defined by the scheduler is injective on isomorphism classes. -/
def Scheduler.Reversible {r : Rule} (s : Scheduler r) : Prop :=
  ∀ G G', Active r G → Active r G' → Iso (s.next G) (s.next G') → Iso G G'

/-! ### steps respect isomorphism -/

theorem Step.perm {r : Rule} {G G' H H' : Graph} (hG : G.Perm G') (hH : H.Perm H') :
    Step r G H → Step r G' H' := by
  rintro ⟨C, m, h⟩
  exact ⟨C, m, h.inj, fun x hx hv => h.new x hx ((V_perm hG).2 hv), hG.symm.trans h.src, hH.symm.trans h.tgt⟩

/-- Steps can be carried along an isomorphism of the source. -/
theorem Step.transport {r : Rule} {G G' H : Graph} (hs : Step r G H) (hi : Iso G G') :
    ∃ H', Step r G' H' ∧ Iso H H' := by
  classical
  obtain ⟨C, m, h⟩ := hs
  obtain ⟨f, hf, hp⟩ := hi
  -- extend `f` to the created vertices by names above everything in `G'`
  let F : Nat → Nat := fun v => if V G v then f v else top G' + v
  have hFG : ∀ v, V G v → F v = f v := fun v hv => by simp [F, hv]
  have hVG' : ∀ v, V G v → V G' (f v) := fun v hv => (V_perm hp).1 (V_map.2 ⟨v, hv, rfl⟩)
  have hFinj : ∀ x y, F x = F y → x = y := by
    intro x y hxy
    by_cases hx : V G x <;> by_cases hy : V G y
    · rw [hFG x hx, hFG y hy] at hxy; exact hf x y hx hy hxy
    · have := lt_top (hVG' x hx)
      simp only [F, hx, hy, ite_true, ite_false] at hxy; omega
    · have := lt_top (hVG' y hy)
      simp only [F, hx, hy, ite_true, ite_false] at hxy; omega
    · simp only [F, hx, hy, ite_false] at hxy; omega
  have hsrc : G'.Perm (C.map (ren F) ++ r.lhs.map (ren (fun x => F (m x)))) := by
    have h1 : (G.map (ren F)).Perm ((C ++ r.lhs.map (ren m)).map (ren F)) := h.src.map _
    rw [List.map_append, map_ren_ren] at h1
    rw [map_ren_congr hFG] at h1
    exact hp.symm.trans h1
  refine ⟨C.map (ren F) ++ r.rhs.map (ren (fun x => F (m x))), ⟨C.map (ren F), fun x => F (m x), ?_, ?_, hsrc, List.Perm.refl _⟩, ?_⟩
  · intro x y hx hy hxy
    exact h.inj x y hx hy (hFinj _ _ hxy)
  · intro x hx hv
    have hn := h.new x hx
    have h1 := lt_top hv
    simp only [F, hn, ite_false] at h1
    omega
  · refine ⟨F, fun x y _ _ hxy => hFinj x y hxy, ?_⟩
    have h1 : (H.map (ren F)).Perm ((C ++ r.rhs.map (ren m)).map (ren F)) := h.tgt.map _
    rw [List.map_append, map_ren_ren] at h1
    exact h1

theorem Active.iso {r : Rule} {G G' : Graph} (h : Active r G) (hi : Iso G G') : Active r G' := by
  obtain ⟨H, hs⟩ := h
  obtain ⟨H', hs', _⟩ := hs.transport hi
  exact ⟨H', hs'⟩

/-! ### building schedulers -/

instance isoSetoid : Setoid Graph := ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩

/-- Any total choice of moves `σ` on active graphs comes from a scheduler, up to isomorphism. -/
theorem exists_scheduler {r : Rule} (σ : Graph → Graph → Prop)
    (hσ : ∀ G H, σ G H → Step r G H) (tot : ∀ G, Active r G → ∃ H, σ G H) :
    ∃ s : Scheduler r, ∀ G, Active r G → ∃ G' H', Iso G G' ∧ σ G' H' ∧ Iso (s.next G) H' := by
  classical
  let pick : Quotient isoSetoid → Graph := fun q => Classical.choose (Quotient.exists_rep q)
  have hpick : ∀ q, Quotient.mk isoSetoid (pick q) = q := fun q => Classical.choose_spec (Quotient.exists_rep q)
  let rep : Graph → Graph := fun G => pick (Quotient.mk isoSetoid G)
  have hrep : ∀ G, Iso (rep G) G := fun G => Quotient.exact (hpick (Quotient.mk isoSetoid G))
  have hrepeq : ∀ G G', Iso G G' → rep G = rep G' := fun G G' h =>
    congrArg pick (Quotient.sound (s := isoSetoid) h)
  -- the chosen move of the representative, carried to `G`
  have key : ∀ G, Active r G → ∃ H, Step r G H ∧
      Iso H (if h : ∃ K, σ (rep G) K then Classical.choose h else []) := by
    intro G hG
    have h : ∃ K, σ (rep G) K := tot _ (hG.iso (hrep G).symm)
    simp only [h, dite_eq_left]
    obtain ⟨H, h1, h2⟩ := (hσ _ _ (Classical.choose_spec h)).transport (hrep G)
    exact ⟨H, h1, h2.symm⟩
  let next : Graph → Graph := fun G => if h : Active r G then Classical.choose (key G h) else G
  have hnext : ∀ G (h : Active r G), Step r G (next G) ∧
      Iso (next G) (if h : ∃ K, σ (rep G) K then Classical.choose h else []) := by
    intro G h
    simp only [next, h, dite_eq_left]
    exact Classical.choose_spec (key G h)
  refine ⟨⟨next, fun G h => (hnext G h).1, ?_⟩, ?_⟩
  · intro G G' hi
    by_cases h : Active r G
    · have h' : Active r G' := h.iso hi
      have h1 := (hnext G h).2
      have h2 := (hnext G' h').2
      rw [← hrepeq G G' hi] at h2
      exact h1.trans h2.symm
    · have h' : ¬ Active r G' := fun h' => h (h'.iso hi.symm)
      simp only [next, h, h', dite_eq_right, not_false_iff]
      exact hi
  · intro G hG
    have h : ∃ K, σ (rep G) K := tot _ (hG.iso (hrep G).symm)
    refine ⟨rep G, Classical.choose h, (hrep G).symm, Classical.choose_spec h, ?_⟩
    have := (hnext G hG).2
    simp only [h, dite_eq_left] at this
    exact this

/-- Up to isomorphism, every step of `s` is one of the moves permitted by `σ`. -/
def Scheduler.Follows {r : Rule} (s : Scheduler r) (σ : Graph → Graph → Prop) : Prop :=
  ∀ G, Active r G → ∃ G' H', Iso G G' ∧ σ G' H' ∧ Iso (s.next G) H'

/-- The moves `σ` make the rule reversible: some scheduler follows `σ`, and every scheduler that follows `σ`
    is reversible. -/
def ReversibleUnder (r : Rule) (σ : Graph → Graph → Prop) : Prop :=
  (∃ s : Scheduler r, s.Follows σ) ∧ ∀ s : Scheduler r, s.Follows σ → s.Reversible

/-- If every active graph has a permitted move and the result of a permitted move determines its source, then the
    rule is reversible under `σ`. -/
theorem reversibleUnder {r : Rule} (σ : Graph → Graph → Prop)
    (hσ : ∀ G H, σ G H → Step r G H) (tot : ∀ G, Active r G → ∃ H, σ G H)
    (inj : ∀ G G' H H', σ G H → σ G' H' → Iso H H' → Iso G G') : ReversibleUnder r σ := by
  refine ⟨exists_scheduler σ hσ tot, ?_⟩
  intro s hs G G' hG hG' hi
  obtain ⟨A, B, h1, h2, h3⟩ := hs G hG
  obtain ⟨A', B', h1', h2', h3'⟩ := hs G' hG'
  exact h1.trans ((inj A A' B B' h2 h2' (h3.symm.trans (hi.trans h3'))).trans h1'.symm)

theorem ReversibleUnder.exists {r : Rule} {σ : Graph → Graph → Prop} (h : ReversibleUnder r σ) :
    ∃ s : Scheduler r, s.Reversible := by
  obtain ⟨⟨s, hs⟩, h2⟩ := h
  exact ⟨s, h2 s hs⟩

/-- Every rule has a scheduler. -/
theorem scheduler_exists (r : Rule) : Nonempty (Scheduler r) := by
  obtain ⟨s, _⟩ := exists_scheduler (r := r) (Step r) (fun _ _ h => h) (fun _ h => h)
  exact ⟨s⟩

/-- Every scheduler is reversible exactly when a graph determines its predecessor. -/
theorem all_reversible_iff {r : Rule} : (∀ s : Scheduler r, s.Reversible) ↔
    ∀ G G' H H', Step r G H → Step r G' H' → Iso H H' → Iso G G' := by
  constructor
  · intro hall G G' H H' h h' hi
    -- a scheduler that sends `G` to `H` and `G'` to (a copy of) `H'`
    let σ : Graph → Graph → Prop := fun A B => Step r A B ∧ (Iso A G → Iso B H) ∧ (Iso A G' → Iso B H)
    have tot : ∀ A, Active r A → ∃ B, σ A B := by
      intro A hA
      by_cases h1 : Iso A G
      · obtain ⟨B, hB, hi'⟩ := h.transport h1.symm
        exact ⟨B, hB, fun _ => hi'.symm, fun _ => hi'.symm⟩
      · by_cases h2 : Iso A G'
        · obtain ⟨B, hB, hi'⟩ := h'.transport h2.symm
          exact ⟨B, hB, fun hh => absurd hh h1, fun _ => hi'.symm.trans hi.symm⟩
        · obtain ⟨B, hB⟩ := hA
          exact ⟨B, hB, fun hh => absurd hh h1, fun hh => absurd hh h2⟩
    obtain ⟨s, hs⟩ := exists_scheduler σ (fun _ _ h => h.1) tot
    have aG : Active r G := ⟨H, h⟩
    have aG' : Active r G' := ⟨H', h'⟩
    obtain ⟨A, B, h1, h2, h3⟩ := hs G aG
    obtain ⟨A', B', h1', h2', h3'⟩ := hs G' aG'
    have e1 : Iso (s.next G) H := h3.trans (h2.2.1 h1.symm)
    have e2 : Iso (s.next G') H := h3'.trans (h2'.2.2 h1'.symm)
    exact hall s G G' aG aG' (e1.trans e2.symm)
  · intro hinj s G G' hG hG' hi
    exact hinj G G' _ _ (s.step G hG) (s.step G' hG') hi

end Sched
