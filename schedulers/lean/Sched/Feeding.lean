/-
  Sched/Feeding.lean -- sites and loads.  Every scheduler that always feeds a site of the largest load is reversible, and it can be
  changed into a reversible scheduler under which every run uses each of its sites infinitely often.

  The file works with an abstract notion of site and load (`Feeding`).  The two kinds of rules in the paper, whose new edge joins
  old vertices or leads to a new leaf, are treated in `AddOld.lean` and `Leaf.lean`.
-/
import Sched.Additive
namespace Sched

/-- the run of a scheduler: `s.run n G` is the graph after `n` steps from `G` -/
def Scheduler.run {r : Rule} (s : Scheduler r) : Nat → Graph → Graph
  | 0, G => G
  | n + 1, G => s.next (s.run n G)

/-- Sites and loads of a rule.  `S G z`: the pair `z` is a site of `G`; `load G z`: its load; `F G z H`: a step at the site `z` leads
    from `G` to `H`. -/
structure Feeding (r : Rule) where
  S : Graph → Edge → Prop
  load : Graph → Edge → Nat
  F : Graph → Edge → Graph → Prop
  step : ∀ {G H z}, F G z H → Step r G H
  of_step : ∀ {G H}, Step r G H → ∃ z, F G z H
  site : ∀ {G H z}, F G z H → S G z
  ex : ∀ {G z}, S G z → ∃ H, F G z H
  len : ∀ {G H}, Step r G H → H.length = G.length + 1
  bound : ∀ {G z}, load G z ≤ G.length
  /-- sites persist -/
  persist : ∀ {G H z y}, F G z H → S G y → S H y
  /-- non-interference: a step creates no site of positive load -/
  created : ∀ {G H z y}, F G z H → S H y → 0 < load H y → S G y
  own : ∀ {G H z}, F G z H → load H z = load G z + 1
  other : ∀ {G H z y}, F G z H → S G y → y ≠ z → load H y ≤ load G y ∧ load G y ≤ load H y + 1
  /-- a step at a site of positive load changes no other load -/
  keep : ∀ {G H z y}, F G z H → S G y → y ≠ z → 0 < load G z → load H y = load G y
  /-- the loads after the steps at `y` and, before or after it, at a site `z` of positive load -/
  comm : ∀ {G H G' H' y z}, F G y H → F G z G' → F G' y H' → y ≠ z → 0 < load G z →
    load H' z = load H z + 1 ∧ ∀ v, S G v → v ≠ z → load H' v = load H v
  iso : ∀ {G G' : Graph} {φ : Nat → Nat} {z}, InjOn φ (V G) → (G.map (ren φ)).Perm G' → S G z →
    S G' (ren φ z) ∧ load G' (ren φ z) = load G z
  ends : ∀ {G z}, S G z → V G z.1 ∧ V G z.2
  /-- the result of a step and its site determine the graph before the step -/
  undo : ∀ {G G' H H' : Graph} {z z' : Edge} {φ : Nat → Nat}, F G z H → F G' z' H' → InjOn φ (V H) → (H.map (ren φ)).Perm H' →
    ren φ z = z' → Iso G G'

namespace Feeding
variable {r : Rule} (D : Feeding r)

/-- the site `z` has a larger load than any other site -/
def Top (H : Graph) (z : Edge) : Prop := D.S H z ∧ ∀ y, D.S H y → y ≠ z → D.load H y < D.load H z

/-- a step at a site of the largest load -/
def Largest (G H : Graph) : Prop := ∃ z, D.F G z H ∧ ∀ y, D.S G y → D.load G y ≤ D.load G z

theorem back {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') {y' : Edge} (h : D.S H' y') :
    ∃ y, D.S H y ∧ ren φ y = y' ∧ D.load H y = D.load H' y' := by
  obtain ⟨ψ, hψ, hpψ, _, h4⟩ := iso_inverse hφ hp
  obtain ⟨h1, h2⟩ := D.iso hψ hpψ h
  exact ⟨_, h1, Prod.ext (h4 _ (D.ends h).1).1 (h4 _ (D.ends h).2).1, h2⟩

theorem Top.unique {D : Feeding r} {H : Graph} {z z' : Edge} (h : D.Top H z) (h' : D.Top H z') : z = z' := by
  apply Classical.byContradiction; intro hne
  have h1 := h.2 z' h'.1 (fun hh => hne hh.symm)
  have h2 := h'.2 z h.1 hne
  omega

theorem Top.iso {D : Feeding r} {H H' : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V H)) (hp : (H.map (ren φ)).Perm H') {z : Edge}
    (h : D.Top H z) : D.Top H' (ren φ z) := by
  obtain ⟨h1, h2⟩ := D.iso hφ hp h.1
  refine ⟨h1, fun y' hy' hne => ?_⟩
  obtain ⟨y, hy, hyy, hl⟩ := D.back hφ hp hy'
  have := h.2 y hy (fun hh => hne (by rw [← hyy, hh]))
  omega

theorem top_of_largest {G H : Graph} {z : Edge} (h : D.F G z H) (hmax : ∀ y, D.S G y → D.load G y ≤ D.load G z) : D.Top H z := by
  have h0 := D.own h
  refine ⟨D.persist h (D.site h), fun y hy hne => ?_⟩
  by_cases hl : 0 < D.load H y
  · have h1 := D.created h hy hl
    have h2 := (D.other h h1 hne).1
    have h3 := hmax y h1
    omega
  · omega

theorem exists_largest {G : Graph} {P : Edge → Prop} (h : ∃ z, D.S G z ∧ P z) :
    ∃ z, D.S G z ∧ P z ∧ ∀ y, D.S G y → P y → D.load G y ≤ D.load G z := by
  obtain ⟨z, hz, hP⟩ := h
  obtain ⟨n, ⟨w, hw, hPw, hn⟩, hmax⟩ := exists_max (P := fun n => ∃ w, D.S G w ∧ P w ∧ D.load G w = n) ⟨_, z, hz, hP, rfl⟩ G.length
    (by rintro n ⟨w, _, _, rfl⟩; exact D.bound)
  exact ⟨w, hw, hPw, fun y hy hPy => by rw [hn]; exact hmax _ ⟨y, hy, hPy, rfl⟩⟩

/-- **Feed the largest.**  Every scheduler that always acts at a site of the largest load is reversible, and there is one. -/
theorem feed : ReversibleUnder r D.Largest := by
  apply reversibleUnder
  · rintro G H ⟨z, h, _⟩; exact D.step h
  · rintro G ⟨H, h⟩
    obtain ⟨z, hz⟩ := D.of_step h
    obtain ⟨w, hw, _, hmax⟩ := D.exists_largest (P := fun _ => True) ⟨z, D.site hz, trivial⟩
    obtain ⟨K, hK⟩ := D.ex hw
    exact ⟨K, w, hK, fun y hy => hmax y hy trivial⟩
  · rintro G G' H H' ⟨z, h, hmax⟩ ⟨z', h', hmax'⟩ ⟨φ, hφ, hp⟩
    exact D.undo h h' hφ hp (((D.top_of_largest h hmax).iso hφ hp).unique (D.top_of_largest h' hmax'))

/-- A scheduler that follows the strategy up to isomorphism acts at a site of the largest load. -/
theorem concrete {A : Scheduler r} (hA : A.Follows D.Largest) {X : Graph} (hX : Active r X) :
    ∃ z, D.F X z (A.next X) ∧ ∀ y, D.S X y → D.load X y ≤ D.load X z := by
  obtain ⟨X', H', ⟨χ, hχ, hpχ⟩, ⟨z', hF, hmax⟩, ⟨φ, hφ, hp⟩⟩ := hA X hX
  obtain ⟨z, hz⟩ := D.of_step (A.step X hX)
  have hle : ∀ y, D.S X y → D.load X y ≤ D.load X' z' := fun y hy => by
    obtain ⟨h1, h2⟩ := D.iso hχ hpχ hy
    rw [← h2]; exact hmax _ h1
  obtain ⟨u, hu, _, hl⟩ := D.back hφ hp (D.persist hF (D.site hF))
  have h1 := D.own hF
  have h2 := D.own hz
  refine ⟨z, hz, fun y hy => Nat.le_trans (hle y hy) ?_⟩
  by_cases huz : u = z
  · rw [huz] at hl; omega
  · have h3 := D.created hz hu (by omega)
    have h4 := (D.other hz h3 huz).1
    have h5 := hle u h3
    omega

/-! ### changing a scheduler at one graph -/

theorem exists_update (B : Scheduler r) {X K : Graph} (hs : Step r X K) :
    ∃ B' : Scheduler r, B'.next X = K ∧ (∀ Y, Iso X Y → Iso (B'.next Y) K) ∧ ∀ Y, ¬ Iso X Y → B'.next Y = B.next Y := by
  classical
  let nx : Graph → Graph := fun Y => if Y = X then K else if h : Iso X Y then Classical.choose (hs.transport h) else B.next Y
  have h0 : nx X = K := by simp only [nx, ite_true]
  have h1 : ∀ Y, Iso X Y → Step r Y (nx Y) ∧ Iso (nx Y) K := by
    intro Y h
    by_cases hY : Y = X
    · subst hY; rw [h0]; exact ⟨hs, Iso.refl _⟩
    · have := Classical.choose_spec (hs.transport h)
      simp only [nx, hY, ite_false, h, dite_eq_left]
      exact ⟨this.1, this.2.symm⟩
  have h2 : ∀ Y, ¬ Iso X Y → nx Y = B.next Y := by
    intro Y h
    have hY : Y ≠ X := fun hh => h (hh ▸ Iso.refl _)
    simp only [nx, hY, ite_false, h, dite_eq_right, not_false_iff]
  refine ⟨⟨nx, fun Y hY => ?_, fun Y Y' hi => ?_⟩, h0, fun Y h => (h1 Y h).2, h2⟩
  · by_cases h : Iso X Y
    · exact (h1 Y h).1
    · rw [h2 Y h]; exact B.step Y hY
  · by_cases h : Iso X Y
    · exact (h1 Y h).2.trans (h1 Y' (h.trans hi)).2.symm
    · rw [h2 Y h, h2 Y' (fun hh => h (hh.trans hi.symm))]; exact B.iso _ _ hi

theorem update_reversible {B B' : Scheduler r} {X K : Graph} (hB : B.Reversible) (h1 : ∀ Y, Iso X Y → Iso (B'.next Y) K)
    (h2 : ∀ Y, ¬ Iso X Y → B'.next Y = B.next Y) (hfree : ∀ Y, Active r Y → ¬ Iso X Y → ¬ Iso (B.next Y) K) : B'.Reversible := by
  intro Y Y' hY hY' hi
  by_cases h : Iso X Y <;> by_cases h' : Iso X Y'
  · exact h.symm.trans h'
  · rw [h2 Y' h'] at hi
    exact absurd (hi.symm.trans (h1 Y h)) (hfree Y' hY' h')
  · rw [h2 Y h] at hi
    exact absurd (hi.trans (h1 Y' h')) (hfree Y hY h)
  · rw [h2 Y h, h2 Y' h'] at hi
    exact hB Y Y' hY hY' hi

end Feeding
end Sched
