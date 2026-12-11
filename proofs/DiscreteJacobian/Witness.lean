/-
  DiscreteJacobian/Witness.lean

  Top-level kernel-verified certificate checker for the Discrete Jacobian program:
    - `ValidR1Collision`: certifies `¬ Iso s1 s2`, `IsCanonical W`,
      `StepIso r s1 W ∧ StepIso r s2 W`, AND universal policy optimality
      `∀ t, StepIso r s_i t → PolicyBound pol W t` (for both `minSucc` and `maxSucc`)
    - `ValidD1R1Collision`: `IsSyntacticD1 r ∧ ValidR1Collision ...`
    - `ValidR2DeepMerge`: certifies `IsSyntacticD1 r`, `2 ≤ k1 ∧ 2 ≤ k2`,
      `¬ Iso seed1 seed2`, legal multi-step paths `MultiStepIso r k_i seed_i W`,
      AND CR11 deepness `∀ t1 t2, StepIso r seed1 t1 → StepIso r seed2 t2 → ¬ Iso t1 t2`

  Zero external dependencies (no Mathlib), zero `sorry`, zero `native_decide`,
  zero custom axioms.
-/

import DiscreteJacobian.Semantics
import DiscreteJacobian.Canonical

namespace DiscreteJacobian

inductive Policy where
  | minSucc
  | maxSucc
  deriving Repr, DecidableEq

/-- Policy optimality of canonical image `W` relative to successor `t`:
    - `minSucc`: `W ≤_lex canon(t)` (every bijection relabeling of `t` is ≥ W)
    - `maxSucc`: `canon(t) ≤_lex W` (some bijection relabeling of `t` is ≤ W) -/
def PolicyBound (pol : Policy) (W t : State) : Prop :=
  match pol with
  | .minSucc => ∀ f g : Nat → Nat, IsBij f g → lexLe W (sortState (mapState f t)) = true
  | .maxSucc => ∃ f g : Nat → Nat, IsBij f g ∧ lexLe (sortState (mapState f t)) W = true

theorem policyBound_of_iso {pol : Policy} {W t₀ t : State}
    (hiso : Iso t₀ t) (hb : PolicyBound pol W t₀) : PolicyBound pol W t := by
  cases pol with
  | minSucc =>
    intro f g hfg
    rcases hiso with ⟨f0, g0, hf0, hm0⟩
    have hcomp_meq : MultisetEq (mapState (fun x => f (f0 x)) t₀) (mapState f t) := by
      rw [mapState_comp]
      exact mapState_multisetEq hfg hm0
    have hsort : sortState (mapState (fun x => f (f0 x)) t₀) = sortState (mapState f t) :=
      (sortState_eq_iff_multisetEq _ _).mpr hcomp_meq
    rw [← hsort]
    exact hb (fun x => f (f0 x)) (fun y => g0 (g y)) (hf0.comp hfg)
  | maxSucc =>
    rcases hb with ⟨f1, g1, hf1, hle⟩
    rcases hiso.symm with ⟨f0, g0, hf0, hm0⟩
    refine ⟨fun x => f1 (f0 x), fun y => g0 (g1 y), hf0.comp hf1, ?_⟩
    have hcomp_meq : MultisetEq (mapState (fun x => f1 (f0 x)) t) (mapState f1 t₀) := by
      rw [mapState_comp]
      exact mapState_multisetEq hf1 hm0
    have hsort : sortState (mapState (fun x => f1 (f0 x)) t) = sortState (mapState f1 t₀) :=
      (sortState_eq_iff_multisetEq _ _).mpr hcomp_meq
    rw [hsort]
    exact hle

/-- Full kernel-certified R1 deterministic collision theorem statement. -/
def ValidR1Collision (r : Rule) (pol : Policy) (s1 s2 W : State) : Prop :=
  ¬ Iso s1 s2 ∧
  IsCanonical W ∧
  StepIso r s1 W ∧
  StepIso r s2 W ∧
  (∀ t, StepIso r s1 t → PolicyBound pol W t) ∧
  (∀ t, StepIso r s2 t → PolicyBound pol W t)

/-- Full kernel-certified D1-invertible R1 collision theorem statement. -/
def ValidD1R1Collision (r : Rule) (pol : Policy) (s1 s2 W : State) : Prop :=
  IsSyntacticD1 r ∧ ValidR1Collision r pol s1 s2 W

/-- Full kernel-certified R2 deep-merge theorem statement (including CR11 deepness). -/
def ValidR2DeepMerge (r : Rule) (k1 k2 : Nat) (seed1 seed2 W : State) : Prop :=
  IsSyntacticD1 r ∧
  2 ≤ k1 ∧ 2 ≤ k2 ∧
  ¬ Iso seed1 seed2 ∧
  MultiStepIso r k1 seed1 W ∧
  MultiStepIso r k2 seed2 W ∧
  (∀ t1 t2, StepIso r seed1 t1 → StepIso r seed2 t2 → ¬ Iso t1 t2)

/-! ### Decidable Non-Isomorphism Checker (`degProfile` → `wl1Profile`) -/

def checkNotIso (s t : State) : Bool :=
  (degProfile s != degProfile t) || (wl1Profile s != wl1Profile t)

theorem checkNotIso_sound {s t : State} (h : checkNotIso s t = true) : ¬ Iso s t := by
  unfold checkNotIso at h
  simp only [Bool.or_eq_true] at h
  rcases h with hd | hw
  · exact not_iso_of_degProfile_ne hd
  · exact not_iso_of_wl1Profile_ne hw

/-! ### Witness Structures & Soundness Theorems -/

structure PermWitness where
  perm : List Nat
  inv  : List Nat
  deriving Repr

structure StepWitness where
  used    : List Nat
  bindTbl : List (Nat × Nat)
  perm    : List Nat
  inv     : List Nat
  deriving Repr

structure R1Witness where
  step1     : StepWitness
  step2     : StepWitness
  maxPerms1 : List PermWitness := []
  maxPerms2 : List PermWitness := []
  deriving Repr

def checkStepWitness (r : Rule) (s t : State) (w : StepWitness) : Bool :=
  checkStepIso r s t w.used w.bindTbl w.perm w.inv

theorem checkStepWitness_sound (r : Rule) (s t : State) (w : StepWitness)
    (h : checkStepWitness r s t w = true) : StepIso r s t :=
  checkStepIso_sound r s t w.used w.bindTbl w.perm w.inv h

def checkMaxPerm (W t₀ : State) (pw : PermWitness) : Bool :=
  checkBijection pw.perm pw.inv &&
  lexLe (sortState (mapState (applyPerm pw.perm) t₀)) W

theorem checkMaxPerm_sound (W t₀ : State) (pw : PermWitness)
    (h : checkMaxPerm W t₀ pw = true) : PolicyBound .maxSucc W t₀ := by
  unfold checkMaxPerm at h
  simp only [Bool.and_eq_true] at h
  exact ⟨applyPerm pw.perm, applyPerm pw.inv, checkBijection_sound pw.perm pw.inv h.1, h.2⟩

def checkAllMaxPerms (W : State) : List State → List PermWitness → Bool
  | [], [] => true
  | t₀ :: ts, pw :: pws => checkMaxPerm W t₀ pw && checkAllMaxPerms W ts pws
  | _, _ => false

theorem checkAllMaxPerms_sound (W : State) :
    ∀ (ts : List State) (pws : List PermWitness),
      checkAllMaxPerms W ts pws = true → ∀ t₀ ∈ ts, PolicyBound .maxSucc W t₀
  | [], [], _, _, h => nomatch h
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | t₀ :: ts, pw :: pws, h, u, hu => by
    unfold checkAllMaxPerms at h
    simp only [Bool.and_eq_true] at h
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact checkMaxPerm_sound W u pw h.1
    · exact checkAllMaxPerms_sound W ts pws h.2 u hu'

def checkPolicyAllSucc (r : Rule) (pol : Policy) (s W : State) (maxPerms : List PermWitness) : Bool :=
  let succs := allConcreteSuccessors r s
  match pol with
  | .minSucc => succs.all (fun t₀ => bnbLexLe (activeVerts t₀).length W t₀ 0 [] (activeVerts t₀))
  | .maxSucc => checkAllMaxPerms W succs maxPerms

theorem checkPolicyAllSucc_sound (r : Rule) (pol : Policy) (s W : State)
    (maxPerms : List PermWitness)
    (h : checkPolicyAllSucc r pol s W maxPerms = true) :
    ∀ t, StepIso r s t → PolicyBound pol W t := by
  intro t hstep
  rcases stepIso_mem_allConcreteSuccessors r s t hstep with ⟨t₀, ht₀_mem, hiso⟩
  apply policyBound_of_iso hiso
  unfold checkPolicyAllSucc at h
  cases pol with
  | minSucc =>
    simp only [List.all_eq_true] at h
    exact checkLexLeAllPerms_sound W t₀ (h t₀ ht₀_mem)
  | maxSucc =>
    exact checkAllMaxPerms_sound W (allConcreteSuccessors r s) maxPerms h t₀ ht₀_mem

def checkR1Collision (r : Rule) (pol : Policy) (s1 s2 W : State) (w : R1Witness) : Bool :=
  checkNotIso s1 s2 &&
  checkIsCanonical W &&
  checkStepWitness r s1 W w.step1 &&
  checkStepWitness r s2 W w.step2 &&
  checkPolicyAllSucc r pol s1 W w.maxPerms1 &&
  checkPolicyAllSucc r pol s2 W w.maxPerms2

theorem checkR1Collision_sound (r : Rule) (pol : Policy) (s1 s2 W : State) (w : R1Witness)
    (h : checkR1Collision r pol s1 s2 W w = true) :
    ValidR1Collision r pol s1 s2 W := by
  unfold checkR1Collision at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hne, hcan⟩, hs1⟩, hs2⟩, hp1⟩, hp2⟩
  exact ⟨checkNotIso_sound hne, checkIsCanonical_sound W hcan,
         checkStepWitness_sound r s1 W w.step1 hs1,
         checkStepWitness_sound r s2 W w.step2 hs2,
         checkPolicyAllSucc_sound r pol s1 W w.maxPerms1 hp1,
         checkPolicyAllSucc_sound r pol s2 W w.maxPerms2 hp2⟩

def checkD1R1Collision (r : Rule) (pol : Policy) (s1 s2 W : State) (w : R1Witness) : Bool :=
  checkSyntacticD1 r && checkR1Collision r pol s1 s2 W w

theorem checkD1R1Collision_sound (r : Rule) (pol : Policy) (s1 s2 W : State) (w : R1Witness)
    (h : checkD1R1Collision r pol s1 s2 W w = true) :
    ValidD1R1Collision r pol s1 s2 W := by
  unfold checkD1R1Collision at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(checkSyntacticD1_iff r).mp h.1, checkR1Collision_sound r pol s1 s2 W w h.2⟩

/-! ### R2 Deep-Merge Witness Checker (Including CR11 Deepness) -/

structure R2PathStep where
  nextState : State
  step      : StepWitness
  deriving Repr

structure R2Witness where
  path1 : List R2PathStep
  path2 : List R2PathStep
  deriving Repr

def checkMultiPath (r : Rule) (cur target : State) : List R2PathStep → Bool
  | [] => sortState cur == sortState target
  | ps :: rest =>
    checkStepWitness r cur ps.nextState ps.step &&
    checkMultiPath r ps.nextState target rest

theorem checkMultiPath_sound (r : Rule) :
    ∀ (steps : List R2PathStep) (cur target : State),
      checkMultiPath r cur target steps = true →
      MultiStepIso r steps.length cur target
  | [], cur, target, h => by
    unfold checkMultiPath at h
    simp only [beq_iff_eq] at h
    exact MultiStepIso.zero cur target (iso_of_multisetEq ((sortState_eq_iff_multisetEq cur target).mp h))
  | ps :: rest, cur, target, h => by
    unfold checkMultiPath at h
    simp only [Bool.and_eq_true] at h
    exact MultiStepIso.succ
      (checkStepWitness_sound r cur ps.nextState ps.step h.1)
      (checkMultiPath_sound r rest ps.nextState target h.2)

def checkOneStepDisjoint (r : Rule) (seed1 seed2 : State) : Bool :=
  let succs1 := allConcreteSuccessors r seed1
  let succs2 := allConcreteSuccessors r seed2
  succs1.all (fun t1 => succs2.all (fun t2 => checkNotIso t1 t2))

theorem checkOneStepDisjoint_sound (r : Rule) (seed1 seed2 : State)
    (h : checkOneStepDisjoint r seed1 seed2 = true) :
    ∀ t1 t2, StepIso r seed1 t1 → StepIso r seed2 t2 → ¬ Iso t1 t2 := by
  intro t1 t2 hs1 hs2 hiso
  rcases stepIso_mem_allConcreteSuccessors r seed1 t1 hs1 with ⟨a1, ha1, hi1⟩
  rcases stepIso_mem_allConcreteSuccessors r seed2 t2 hs2 with ⟨a2, ha2, hi2⟩
  unfold checkOneStepDisjoint at h
  simp only [List.all_eq_true] at h
  have hne : ¬ Iso a1 a2 := checkNotIso_sound (h a1 ha1 a2 ha2)
  exact hne (hi1.trans (hiso.trans hi2.symm))

def checkR2DeepMerge (r : Rule) (seed1 seed2 W : State) (w : R2Witness) : Bool :=
  checkSyntacticD1 r &&
  decide (2 ≤ w.path1.length) &&
  decide (2 ≤ w.path2.length) &&
  checkNotIso seed1 seed2 &&
  checkMultiPath r seed1 W w.path1 &&
  checkMultiPath r seed2 W w.path2 &&
  checkOneStepDisjoint r seed1 seed2

theorem checkR2DeepMerge_sound (r : Rule) (seed1 seed2 W : State) (w : R2Witness)
    (h : checkR2DeepMerge r seed1 seed2 W w = true) :
    ValidR2DeepMerge r w.path1.length w.path2.length seed1 seed2 W := by
  unfold checkR2DeepMerge at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hd1, hk1⟩, hk2⟩, hne⟩, hp1⟩, hp2⟩, hdisj⟩
  exact ⟨(checkSyntacticD1_iff r).mp hd1, hk1, hk2, checkNotIso_sound hne,
         checkMultiPath_sound r w.path1 seed1 W hp1,
         checkMultiPath_sound r w.path2 seed2 W hp2,
         checkOneStepDisjoint_sound r seed1 seed2 hdisj⟩

end DiscreteJacobian
