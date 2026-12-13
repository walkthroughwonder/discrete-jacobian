/-
  DiscreteJacobian/Witness.lean

  Top-level kernel-verified certificate checker for the Discrete Jacobian program:
    - `ValidR1Collision`: certifies `¬ Iso s1 s2`, **unconditional infinite-depth
      mutual unreachability** (`UnconditionallyIndependent r s1 s2`), `IsCanonical W`,
      `StepIso r s1 W ∧ StepIso r s2 W`, AND universal policy optimality
      `∀ t, StepIso r s_i t → PolicyBound pol W t` (for both `minSucc` and `maxSucc`)
    - `ValidD1R1Collision`: **`IsSemanticD1 r`** (global result-side uniqueness across ALL
      finite states) ∧ `ValidR1Collision r pol s1 s2 W`
    - `ValidD3R1Collision`: **`IsD3Strict r`** (exact edge- & vertex-census preservation) ∧
      `ValidD1R1Collision r pol s1 s2 W`
    - `ValidR2DeepMerge`: full CR11 specification — `IsSemanticD1 r`, `2 ≤ k1 ∧ 2 ≤ k2`,
      `¬ Iso seed1 seed2`, `UnconditionallyIndependent r seed1 seed2` (which also entails
      `¬ StepIso seed1 seed2 ∧ ¬ StepIso seed2 seed1`), legal multi-step paths
      `MultiStepIso r k_i seed_i W`, AND intermediate-depth disjointness for ALL
      `1 ≤ d < min k1 k2`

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

/-- Full kernel-certified R1 deterministic collision theorem statement
    (including unconditional infinite-depth independence). -/
def ValidR1Collision (r : Rule) (pol : Policy) (s1 s2 W : State) : Prop :=
  ¬ Iso s1 s2 ∧
  UnconditionallyIndependent r s1 s2 ∧
  IsCanonical W ∧
  StepIso r s1 W ∧
  StepIso r s2 W ∧
  (∀ t, StepIso r s1 t → PolicyBound pol W t) ∧
  (∀ t, StepIso r s2 t → PolicyBound pol W t)

/-- Full kernel-certified Semantic-D1 R1 collision theorem statement. -/
def ValidD1R1Collision (r : Rule) (pol : Policy) (s1 s2 W : State) : Prop :=
  IsSemanticD1 r ∧ ValidR1Collision r pol s1 s2 W

/-- Full kernel-certified D3-strict (census-preserving) Semantic-D1 R1 collision theorem statement. -/
def ValidD3R1Collision (r : Rule) (pol : Policy) (s1 s2 W : State) : Prop :=
  IsD3Strict r ∧ ValidD1R1Collision r pol s1 s2 W

/-- Full CR11 kernel-certified R2 deep-merge theorem statement (including global Semantic D1,
    unconditional mutual unreachability, and full intermediate-depth disjointness `< min k1 k2`). -/
def ValidR2DeepMerge (r : Rule) (k1 k2 : Nat) (seed1 seed2 W : State) : Prop :=
  IsSemanticD1 r ∧
  2 ≤ k1 ∧ 2 ≤ k2 ∧
  ¬ Iso seed1 seed2 ∧
  UnconditionallyIndependent r seed1 seed2 ∧
  MultiStepIso r k1 seed1 W ∧
  MultiStepIso r k2 seed2 W ∧
  (∀ d, 1 ≤ d → d < min k1 k2 → ∀ a b, MultiStepIso r d seed1 a → MultiStepIso r d seed2 b → ¬ Iso a b)

/-! ### Decidable Non-Isomorphism Checker (`degProfile` → `wl1Profile`) -/

def checkNotIso (s t : State) : Bool :=
  (degProfile s != degProfile t) || (wl1Profile s != wl1Profile t)

theorem checkNotIso_sound {s t : State} (h : checkNotIso s t = true) : ¬ Iso s t := by
  unfold checkNotIso at h
  simp only [Bool.or_eq_true] at h
  rcases h with hd | hw
  · exact not_iso_of_degProfile_ne hd
  · exact not_iso_of_wl1Profile_ne hw

/-! ### Witness Structures & Unconditional Independence Checkers -/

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

structure ConeEntry where
  state   : State
  succMap : List (Nat × PermWitness)
  deriving Repr

inductive IndepWitness where
  | freshVars
  | edgeGrowth
  | terminal
  | closedCone (cone1 : List ConeEntry) (srcMap1 : List (Nat × PermWitness))
               (cone2 : List ConeEntry) (srcMap2 : List (Nat × PermWitness))
  deriving Repr

structure R1Witness where
  step1     : StepWitness
  step2     : StepWitness
  indep     : IndepWitness
  maxPerms1 : List PermWitness := []
  maxPerms2 : List PermWitness := []
  deriving Repr

def checkIsoPerm (s t : State) (pw : PermWitness) : Bool :=
  checkBijection pw.perm pw.inv &&
  (sortState (mapState (applyPerm pw.perm) s) == sortState t)

theorem checkIsoPerm_sound {s t : State} {pw : PermWitness} (h : checkIsoPerm s t pw = true) :
    Iso s t := by
  unfold checkIsoPerm at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact iso_of_perm pw.perm pw.inv s t h.1 h.2

def checkTerminalSide (r : Rule) (src forbid : State) : Bool :=
  (allConcreteSuccessors r src).all (fun t =>
    checkNotIso t forbid && (allConcreteSuccessors r t).isEmpty)

theorem checkTerminalSide_sound (r : Rule) (src forbid : State)
    (h : checkTerminalSide r src forbid = true) :
    ∀ k, 1 ≤ k → ¬ MultiStepIso r k src forbid := by
  unfold checkTerminalSide at h
  simp only [List.all_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h
  intro k hk hms
  cases hms with
  | zero => omega
  | succ hstep hrest =>
    rename_i k' m
    rcases stepIso_mem_allConcreteSuccessors r src m hstep with ⟨t0, ht0_mem, hi0⟩
    have ⟨hne, hempty⟩ := h t0 ht0_mem
    cases hrest with
    | zero _ _ him =>
      exact checkNotIso_sound hne (hi0.trans him)
    | succ hstep2 _ =>
      have hstep_t0 : StepIso r t0 _ := stepIso_of_iso_left hi0.symm hstep2
      rcases stepIso_mem_allConcreteSuccessors r t0 _ hstep_t0 with ⟨u0, hu0, _⟩
      rw [hempty] at hu0
      cases hu0

def checkSuccListInCone (cone : List ConeEntry) : List State → List (Nat × PermWitness) → Bool
  | [], [] => true
  | t :: ts, (idx, pw) :: ms =>
    match cone[idx]? with
    | some entry => checkIsoPerm entry.state t pw && checkSuccListInCone cone ts ms
    | none => false
  | _, _ => false

theorem checkSuccListInCone_sound (cone : List ConeEntry) :
    ∀ (ts : List State) (ms : List (Nat × PermWitness)),
      checkSuccListInCone cone ts ms = true →
      ∀ t ∈ ts, ∃ e ∈ cone, Iso e.state t
  | [], [], _, _, hm => nomatch hm
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | t :: ts, (idx, pw) :: ms, h, u, hu => by
    unfold checkSuccListInCone at h
    cases hg : cone[idx]? with
    | none => simp [hg] at h
    | some entry =>
      simp only [hg, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact ⟨entry, List.mem_of_getElem? hg, checkIsoPerm_sound h.1⟩
      · exact checkSuccListInCone_sound cone ts ms h.2 u hu'

def checkClosedConeSide (r : Rule) (src forbid : State)
    (cone : List ConeEntry) (srcMap : List (Nat × PermWitness)) : Bool :=
  cone.all (fun e => checkNotIso e.state forbid) &&
  checkSuccListInCone cone (allConcreteSuccessors r src) srcMap &&
  cone.all (fun e => checkSuccListInCone cone (allConcreteSuccessors r e.state) e.succMap)

theorem checkClosedConeSide_sound (r : Rule) (src forbid : State)
    (cone : List ConeEntry) (srcMap : List (Nat × PermWitness))
    (h : checkClosedConeSide r src forbid cone srcMap = true) :
    ∀ k, 1 ≤ k → ¬ MultiStepIso r k src forbid := by
  unfold checkClosedConeSide at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨hforb, hsrc⟩, hclosed⟩
  have hstay : ∀ (k : Nat) (u v : State),
      (∃ e ∈ cone, Iso e.state u) → MultiStepIso r k u v → ∃ e' ∈ cone, Iso e'.state v := by
    intro k
    induction k with
    | zero =>
      intro u v ⟨e, he, hiu⟩ hms
      cases hms with
      | zero _ _ huv => exact ⟨e, he, hiu.trans huv⟩
    | succ k' ih =>
      intro u v ⟨e, he, hiu⟩ hms
      cases hms with
      | succ hstep hrest =>
        rename_i mid
        have hstep_e : StepIso r e.state mid := stepIso_of_iso_left hiu.symm hstep
        rcases stepIso_mem_allConcreteSuccessors r e.state mid hstep_e with ⟨t0, ht0_mem, hi0⟩
        rcases checkSuccListInCone_sound cone (allConcreteSuccessors r e.state) e.succMap
            (hclosed e he) t0 ht0_mem with ⟨e1, he1, hie1⟩
        exact ih mid v ⟨e1, he1, hie1.trans hi0⟩ hrest
  intro k hk hms
  cases hms with
  | zero => omega
  | succ hstep hrest =>
    rename_i k' m
    rcases stepIso_mem_allConcreteSuccessors r src m hstep with ⟨t0, ht0_mem, hi0⟩
    rcases checkSuccListInCone_sound cone (allConcreteSuccessors r src) srcMap hsrc t0 ht0_mem
      with ⟨e0, he0, hie0⟩
    rcases hstay k' m forbid ⟨e0, he0, hie0.trans hi0⟩ hrest with ⟨ef, hef, hief⟩
    exact checkNotIso_sound (hforb ef hef) hief

def checkUncondIndep (r : Rule) (s1 s2 : State) (iw : IndepWitness) : Bool :=
  match iw with
  | .freshVars =>
    checkSyntacticD1 r && !(ruleFreshVars r).isEmpty &&
    ((activeVerts s1).length == (activeVerts s2).length)
  | .edgeGrowth =>
    decide (r.lhs.length < r.rhs.length) && (s1.length == s2.length)
  | .terminal =>
    checkTerminalSide r s1 s2 && checkTerminalSide r s2 s1
  | .closedCone c1 m1 c2 m2 =>
    checkClosedConeSide r s1 s2 c1 m1 && checkClosedConeSide r s2 s1 c2 m2

theorem checkUncondIndep_sound (r : Rule) (s1 s2 : State) (iw : IndepWitness)
    (h : checkUncondIndep r s1 s2 iw = true) :
    UnconditionallyIndependent r s1 s2 := by
  cases iw with
  | freshVars =>
    unfold checkUncondIndep at h
    simp only [Bool.and_eq_true, checkSyntacticD1_iff, Bool.not_eq_true',
               List.isEmpty_eq_false_iff, beq_iff_eq] at h
    exact uncond_indep_of_fresh_vars h.1.1 h.1.2 h.2
  | edgeGrowth =>
    unfold checkUncondIndep at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact uncond_indep_of_strict_edge_growth h.1 h.2
  | terminal =>
    unfold checkUncondIndep at h
    simp only [Bool.and_eq_true] at h
    intro k hk
    exact ⟨checkTerminalSide_sound r s1 s2 h.1 k hk, checkTerminalSide_sound r s2 s1 h.2 k hk⟩
  | closedCone c1 m1 c2 m2 =>
    unfold checkUncondIndep at h
    simp only [Bool.and_eq_true] at h
    intro k hk
    exact ⟨checkClosedConeSide_sound r s1 s2 c1 m1 h.1 k hk,
           checkClosedConeSide_sound r s2 s1 c2 m2 h.2 k hk⟩

/-! ### R1 Step, Policy, Semantic-D1, and D3-Strict Checkers -/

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
  checkUncondIndep r s1 s2 w.indep &&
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
  rcases h with ⟨⟨⟨⟨⟨⟨hne, hind⟩, hcan⟩, hs1⟩, hs2⟩, hp1⟩, hp2⟩
  exact ⟨checkNotIso_sound hne, checkUncondIndep_sound r s1 s2 w.indep hind,
         checkIsCanonical_sound W hcan,
         checkStepWitness_sound r s1 W w.step1 hs1,
         checkStepWitness_sound r s2 W w.step2 hs2,
         checkPolicyAllSucc_sound r pol s1 W w.maxPerms1 hp1,
         checkPolicyAllSucc_sound r pol s2 W w.maxPerms2 hp2⟩

def checkD1R1Collision (r : Rule) (pol : Policy) (s1 s2 W : State) (w : R1Witness) : Bool :=
  checkGloballySemanticD1 r && checkR1Collision r pol s1 s2 W w

theorem checkD1R1Collision_sound (r : Rule) (pol : Policy) (s1 s2 W : State) (w : R1Witness)
    (h : checkD1R1Collision r pol s1 s2 W w = true) :
    ValidD1R1Collision r pol s1 s2 W := by
  unfold checkD1R1Collision at h
  simp only [Bool.and_eq_true] at h
  exact ⟨checkGloballySemanticD1_sound r h.1, checkR1Collision_sound r pol s1 s2 W w h.2⟩

def checkD3R1Collision (r : Rule) (pol : Policy) (s1 s2 W : State) (w : R1Witness) : Bool :=
  checkD3Strict r && checkD1R1Collision r pol s1 s2 W w

theorem checkD3R1Collision_sound (r : Rule) (pol : Policy) (s1 s2 W : State) (w : R1Witness)
    (h : checkD3R1Collision r pol s1 s2 W w = true) :
    ValidD3R1Collision r pol s1 s2 W := by
  unfold checkD3R1Collision at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(checkD3Strict_iff r).mp h.1, checkD1R1Collision_sound r pol s1 s2 W w h.2⟩

/-! ### R2 Deep-Merge Witness Checker (Full CR11 Spec for Arbitrary `(k1, k2)`) -/

structure R2PathStep where
  nextState : State
  step      : StepWitness
  deriving Repr

structure R2Witness where
  path1 : List R2PathStep
  path2 : List R2PathStep
  indep : IndepWitness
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

def allMultiStepSuccs (r : Rule) : Nat → List State → List State
  | 0, frontier => frontier
  | d + 1, frontier => allMultiStepSuccs r d (frontier.flatMap (allConcreteSuccessors r))

theorem multiStepIso_mem_allMultiStepSuccs (r : Rule) :
    ∀ (d : Nat) (frontier : List State) (s t : State),
      (∃ f ∈ frontier, Iso f s) →
      MultiStepIso r d s t →
      ∃ t0 ∈ allMultiStepSuccs r d frontier, Iso t0 t
  | 0, frontier, s, t, ⟨f, hf, hfs⟩, hms => by
    cases hms with
    | zero _ _ hst => exact ⟨f, hf, hfs.trans hst⟩
  | d + 1, frontier, s, t, ⟨f, hf, hfs⟩, hms => by
    cases hms with
    | succ hstep hrest =>
      rename_i m
      have hstep_f : StepIso r f m := stepIso_of_iso_left hfs.symm hstep
      rcases stepIso_mem_allConcreteSuccessors r f m hstep_f with ⟨m0, hm0, him0⟩
      have hm0_in : m0 ∈ frontier.flatMap (allConcreteSuccessors r) :=
        List.mem_flatMap.mpr ⟨f, hf, hm0⟩
      exact multiStepIso_mem_allMultiStepSuccs r d
        (frontier.flatMap (allConcreteSuccessors r)) m t ⟨m0, hm0_in, him0⟩ hrest

def checkDepthsDisjoint (r : Rule) (dMax : Nat) (seed1 seed2 : State) : Bool :=
  (List.range dMax).all (fun d =>
    if d == 0 then true
    else
      let f1 := allMultiStepSuccs r d [seed1]
      let f2 := allMultiStepSuccs r d [seed2]
      f1.all (fun a => f2.all (fun b => checkNotIso a b)))

theorem checkDepthsDisjoint_sound (r : Rule) (dMax : Nat) (seed1 seed2 : State)
    (h : checkDepthsDisjoint r dMax seed1 seed2 = true) :
    ∀ d, 1 ≤ d → d < dMax → ∀ a b, MultiStepIso r d seed1 a → MultiStepIso r d seed2 b → ¬ Iso a b := by
  unfold checkDepthsDisjoint at h
  simp only [List.all_eq_true, List.mem_range] at h
  intro d hd1 hdlt a b hma hmb hiso
  have hd := h d hdlt
  have hne0 : (d == 0) = false := beq_false_of_ne (by omega)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hd
  rcases multiStepIso_mem_allMultiStepSuccs r d [seed1] seed1 a
    ⟨seed1, List.mem_cons_self, Iso.refl seed1⟩ hma with ⟨a0, ha0, hia⟩
  rcases multiStepIso_mem_allMultiStepSuccs r d [seed2] seed2 b
    ⟨seed2, List.mem_cons_self, Iso.refl seed2⟩ hmb with ⟨b0, hb0, hib⟩
  exact checkNotIso_sound (hd a0 ha0 b0 hb0) (hia.trans (hiso.trans hib.symm))

def checkR2DeepMerge (r : Rule) (seed1 seed2 W : State) (w : R2Witness) : Bool :=
  checkGloballySemanticD1 r &&
  decide (2 ≤ w.path1.length) &&
  decide (2 ≤ w.path2.length) &&
  checkNotIso seed1 seed2 &&
  checkUncondIndep r seed1 seed2 w.indep &&
  checkMultiPath r seed1 W w.path1 &&
  checkMultiPath r seed2 W w.path2 &&
  checkDepthsDisjoint r (min w.path1.length w.path2.length) seed1 seed2

theorem checkR2DeepMerge_sound (r : Rule) (seed1 seed2 W : State) (w : R2Witness)
    (h : checkR2DeepMerge r seed1 seed2 W w = true) :
    ValidR2DeepMerge r w.path1.length w.path2.length seed1 seed2 W := by
  unfold checkR2DeepMerge at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hd1, hk1⟩, hk2⟩, hne⟩, hind⟩, hp1⟩, hp2⟩, hdisj⟩
  exact ⟨checkGloballySemanticD1_sound r hd1, hk1, hk2,
         checkNotIso_sound hne,
         checkUncondIndep_sound r seed1 seed2 w.indep hind,
         checkMultiPath_sound r w.path1 seed1 W hp1,
         checkMultiPath_sound r w.path2 seed2 W hp2,
         checkDepthsDisjoint_sound r (min w.path1.length w.path2.length) seed1 seed2 hdisj⟩

end DiscreteJacobian
