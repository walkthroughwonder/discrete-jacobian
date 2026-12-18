/-
  DiscreteJacobian/Q5MinCoherence.lean

  Complete analytical Lean 4.36.0 resolution of the Q5 "Min-Coherence of Growth"
  conjecture for ALL FIVE 1→2 D-IA frontier growers from `phase1/ia_holdouts_4_4.jsonl`
  (entries #50–#54):
    - `#50` `growerLoopHeadRule`:   `{(0,1)} → {(0,1), (1,1)}`
    - `#51` `growerLoopTailRule`:   `{(0,1)} → {(0,0), (0,1)}`
    - `#52` `growerDoubleEdgeRule`: `{(0,1)} → {(0,1), (0,1)}`
    - `#53` `growerPendOutRule`:    `{(0,1)} → {(0,1), (1,2)}`  (fresh sink-leaf)
    - `#54` `growerPendInRule`:     `{(0,1)} → {(0,1), (2,0)}`  (fresh source-leaf)

  Main theorem (`q5_all_five_growers_fmin_globally_injective`):
    For EVERY one of the five growers `r`, globally across ALL finite directed
    multigraphs `s1, s2, T` of arbitrary size `(V, E)`:
      1. `IsSemanticD1 r`
      2. `IsFMinImage r s1 T → IsFMinImage r s2 T → Iso s1 s2`
      3. `∀ s1 s2 W, ¬ ValidR1Collision r .minSucc s1 s2 W`

  Unified proof mechanism ("Double-Minimum Image Exchange"):
    Unlike `f_max(s) = max_{t ∈ succ(s)} min_π sort(π(t))` (minimax, where an inner
    relabeling `π` can compress a competing successor back below `T`), `f_min` is a
    double minimum `min_{t ∈ succ(s)} min_π sort(π(t))`. Working directly inside the
    canonical vertex labeling of the shared image `T = f_min(s1) = f_min(s2)` bypasses
    global component-reshuffling completely: whenever the two deleted added edges `e1, e2`
    differ in their support site (or edge identity), assuming WLOG `e1 < e2`, the second
    preimage `S2' ≅ s2` can legally insert the strictly smaller edge `e1` (reusing `w2`
    as its fresh leaf in the pendant cases), yielding `sortState (S2' ++ [e1]) <_{lex} T`
    under the identity bijection `π = id` — directly contradicting `f_min(s2) = T`.

  Zero external dependencies (no Mathlib), zero `sorry`, zero `native_decide`,
  zero custom axioms.
-/

import DiscreteJacobian.Witness
import DiscreteJacobian.GlobalRigidity

namespace DiscreteJacobian

/-- Canonical `f_min` image predicate: `T` is canonical, reachable in one step from `s`,
    and lexicographically `≤` every relabeling of every one-step successor of `s`. -/
def IsFMinImage (r : Rule) (s T : State) : Prop :=
  IsCanonical T ∧ StepIso r s T ∧ ∀ u, StepIso r s u → PolicyBound .minSucc T u

/-- `IsFMinImage` is a genuine partial function on `s`: any two `f_min` images of the
    same state `s` are equal (`T1 = T2`, not merely isomorphic). -/
theorem isFMinImage_unique {r : Rule} {s T1 T2 : State}
    (h1 : IsFMinImage r s T1) (h2 : IsFMinImage r s T2) : T1 = T2 := by
  have h12 : lexLe T1 T2 = true := by
    have hb := h1.2.2 T2 h2.2.1 id id ⟨fun _ => rfl, fun _ => rfl⟩
    rw [mapState_id, ← h2.1.1] at hb
    exact hb
  have h21 : lexLe T2 T1 = true := by
    have hb := h2.2.2 T1 h1.2.1 id id ⟨fun _ => rfl, fun _ => rfl⟩
    rw [mapState_id, ← h1.1.1] at hb
    exact hb
  exact listLe_antisymm T1 T2 h12 h21

theorem isFMinImage_of_validR1Collision {r : Rule} {s1 s2 W : State}
    (h : ValidR1Collision r .minSucc s1 s2 W) :
    ¬ Iso s1 s2 ∧ IsFMinImage r s1 W ∧ IsFMinImage r s2 W :=
  ⟨h.1, ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩, ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-! ### 1. Core Sorted-List Strict Lexicographic Exchange Lemma -/

private theorem insertBy_eq_cons_of_sorted {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ (x : α) (ys : List α), IsSorted LinOrd.le (x :: ys) →
      insertBy LinOrd.le x ys = x :: ys
  | _, [], _ => rfl
  | x, y :: ys, ⟨hxy, _⟩ => by simp [insertBy, hxy]

theorem insertBy_lt_of_lt {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ (ys : List α) (a b : α),
      IsSorted LinOrd.le ys →
      LinOrd.le a b = true → a ≠ b →
      listLe (insertBy LinOrd.le b ys) (insertBy LinOrd.le a ys) = false
  | [], a, b, _, hab, hne => by
    unfold insertBy listLe
    have hba_ne : (b == a) = false := beq_false_of_ne (Ne.symm hne)
    have hba_lt : LinOrd.le b a = false := by
      cases h : LinOrd.le b a with
      | false => rfl
      | true => exact absurd (LinOrd.le_antisymm a b hab h) hne
    simp [hba_ne, hba_lt]
  | y :: ys, a, b, hsort, hab, hne => by
    unfold insertBy
    cases hay : LinOrd.le a y with
    | true =>
      cases hby : LinOrd.le b y with
      | true =>
        simp only [↓reduceIte, listLe]
        have hba_ne : (b == a) = false := beq_false_of_ne (Ne.symm hne)
        have hba_lt : LinOrd.le b a = false := by
          cases h : LinOrd.le b a with
          | false => rfl
          | true => exact absurd (LinOrd.le_antisymm a b hab h) hne
        simp [hba_ne, hba_lt]
      | false =>
        simp only [↓reduceIte, Bool.false_eq_true, listLe]
        by_cases hya : y = a
        · subst hya
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [← insertBy_eq_cons_of_sorted y ys hsort]
          exact insertBy_lt_of_lt ys y b (isSorted_tail _ hsort) hab hne
        · have hya_ne : (y == a) = false := beq_false_of_ne hya
          have hya_lt : LinOrd.le y a = false := by
            cases h : LinOrd.le y a with
            | false => rfl
            | true => exact absurd (LinOrd.le_antisymm a y hay h) (Ne.symm hya)
          simp [hya_ne, hya_lt]
    | false =>
      have hby : LinOrd.le b y = false := by
        cases h : LinOrd.le b y with
        | false => rfl
        | true =>
          have := LinOrd.le_trans a b y hab h
          rw [hay] at this; cases this
      simp only [hby, Bool.false_eq_true, ↓reduceIte, listLe, beq_self_eq_true]
      exact insertBy_lt_of_lt ys a b (isSorted_tail _ hsort) hab hne

theorem sortBy_append_singleton {α : Type} [DecidableEq α] [LinOrd α] (xs : List α) (x : α) :
    sortBy LinOrd.le (xs ++ [x]) = insertBy LinOrd.le x (sortBy LinOrd.le xs) := by
  apply sorted_eq_of_count_eq _ _ (sortBy_sorted _) (insertBy_sorted x _ (sortBy_sorted xs))
  intro z
  rw [sortBy_count, List.count_append, List.count_cons, List.count_nil]
  have hi : (insertBy LinOrd.le x (sortBy LinOrd.le xs)).count z =
            (if x == z then 1 else 0) + (sortBy LinOrd.le xs).count z := by
    simpa [List.count_eq_countP] using insertBy_countP LinOrd.le (fun a => a == z) x (sortBy LinOrd.le xs)
  rw [hi, sortBy_count]
  omega

theorem sortState_append_lt (xs : State) (e1 e2 : Edge)
    (hle : LinOrd.le e1 e2 = true) (hne : e1 ≠ e2) :
    lexLe (sortState (xs ++ [e2])) (sortState (xs ++ [e1])) = false := by
  unfold lexLe sortState
  rw [sortBy_append_singleton, sortBy_append_singleton]
  exact insertBy_lt_of_lt (sortBy LinOrd.le xs) e1 e2 (sortBy_sorted xs) hle hne

private theorem not_fmin_of_smaller_step {r : Rule} {s T xs : State} {e1 e2 : Edge}
    (hfmin : IsFMinImage r s T)
    (hT : MultisetEq (xs ++ [e2]) T)
    (hstep : StepIso r s (xs ++ [e1]))
    (hle : LinOrd.le e1 e2 = true) (hne : e1 ≠ e2) : False := by
  rcases hfmin with ⟨⟨hT_sort, _⟩, _, hopt⟩
  have hbound := hopt (xs ++ [e1]) hstep id id ⟨fun _ => rfl, fun _ => rfl⟩
  rw [mapState_id] at hbound
  have hTeq : T = sortState (xs ++ [e2]) := by
    rw [hT_sort]
    exact ((sortState_eq_iff_multisetEq _ _).mpr hT).symm
  rw [hTeq] at hbound
  have hfalse := sortState_append_lt xs e1 e2 hle hne
  rw [hfalse] at hbound
  cases hbound

private theorem edge_lt_of_fst_lt {a1 a2 b1 b2 : Nat} (h : a1 < a2) :
    LinOrd.le (a1, b1) (a2, b2) = true ∧ (a1, b1) ≠ (a2, b2) := by
  refine ⟨?_, fun heq => by cases heq; omega⟩
  change pairLe (a1, b1) (a2, b2) = true
  unfold pairLe
  have hne : (a1 == a2) = false := beq_false_of_ne (by omega)
  simp [hne, LinOrd.le]
  omega

private theorem edge_lt_of_fst_eq_snd_lt {a b1 b2 : Nat} (h : b1 < b2) :
    LinOrd.le (a, b1) (a, b2) = true ∧ (a, b1) ≠ (a, b2) := by
  refine ⟨?_, fun heq => by cases heq; omega⟩
  change pairLe (a, b1) (a, b2) = true
  simp [pairLe, LinOrd.le]
  omega

/-! ### 2. The Five Q5 1→2 Grower Definitions (Exact Match to `phase1/ia_holdouts_4_4.jsonl` #50–#54) -/

def growerLoopHeadRule   : Rule := { lhs := [(0, 1)], rhs := [(0, 1), (1, 1)] }
def growerLoopTailRule   : Rule := { lhs := [(0, 1)], rhs := [(0, 0), (0, 1)] }
def growerDoubleEdgeRule : Rule := { lhs := [(0, 1)], rhs := [(0, 1), (0, 1)] }
def growerPendOutRule    : Rule := { lhs := [(0, 1)], rhs := [(0, 1), (1, 2)] }
def growerPendInRule     : Rule := { lhs := [(0, 1)], rhs := [(0, 1), (2, 0)] }

def q5Growers5 : List (Nat × Rule) := [
  (50, growerLoopHeadRule),
  (51, growerLoopTailRule),
  (52, growerDoubleEdgeRule),
  (53, growerPendOutRule),
  (54, growerPendInRule)
]

/-! ### 3. Common Single-Edge ConcreteStep Helpers -/

private theorem mem_of_multisetEq_append_singleton_ne {xs T : State} {e f : Edge}
    (hm : MultisetEq (xs ++ [f]) T) (heT : e ∈ T) (hne : e ≠ f) : e ∈ xs := by
  have he' := (multisetEq_mem hm e).mpr heT
  rw [List.mem_append] at he'
  rcases he' with hxs | hsf
  · exact hxs
  · simp at hsf; exact absurd hsf hne

private theorem concreteStep_single_nonfresh (r : Rule)
    (hlhs : r.lhs = [(0, 1)]) (hvars : ruleAllVars r = [0, 1]) (hfr : ruleFreshVars r = [])
    (s : State) (a b : Nat) (hab : a ≠ b) (he : (a, b) ∈ s) :
    let bind : Nat → Nat := fun v => if v == 0 then a else b
    ∃ idx, idx < s.length ∧ s[idx]? = some (a, b) ∧
      ConcreteStep r s (removeIndices s [idx] ++ r.rhs.map (mapEdge bind)) := by
  intro bind
  rcases List.getElem_of_mem he with ⟨idx, hlt, hget⟩
  have hget? : s[idx]? = some (a, b) := by rw [List.getElem?_eq_getElem hlt, hget]
  refine ⟨idx, hlt, hget?, [idx], bind, by simp [hlhs], by simp, ?_, ?_, ?_, ?_, multisetEq_refl _⟩
  · intro i hi; simp at hi; subst hi; exact hlt
  · intro k j pat hkj hpat
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hkj
      rw [hlhs] at hpat
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hpat
      subst hkj; subst hpat
      simpa [mapEdge, bind] using hget?
    | succ k' => simp at hkj
  · intro u hu v hv heq
    rw [hvars] at hu hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · simp [bind] at heq; exact absurd heq hab
    · simp [bind] at heq; exact absurd heq.symm hab
    · rfl
  · intro v hv; rw [hfr] at hv; cases hv

private theorem concreteStep_single_fresh (r : Rule)
    (hlhs : r.lhs = [(0, 1)]) (hvars : ruleAllVars r = [0, 1, 2]) (hfr : ruleFreshVars r = [2])
    (s : State) (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : (a, b) ∈ s) (hc : ¬ IsActive s c) :
    let bind : Nat → Nat := fun v => if v == 0 then a else if v == 1 then b else c
    ∃ idx, idx < s.length ∧ s[idx]? = some (a, b) ∧
      ConcreteStep r s (removeIndices s [idx] ++ r.rhs.map (mapEdge bind)) := by
  intro bind
  rcases List.getElem_of_mem he with ⟨idx, hlt, hget⟩
  have hget? : s[idx]? = some (a, b) := by rw [List.getElem?_eq_getElem hlt, hget]
  refine ⟨idx, hlt, hget?, [idx], bind, by simp [hlhs], by simp, ?_, ?_, ?_, ?_, multisetEq_refl _⟩
  · intro i hi; simp at hi; subst hi; exact hlt
  · intro k j pat hkj hpat
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hkj
      rw [hlhs] at hpat
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hpat
      subst hkj; subst hpat
      simpa [mapEdge, bind] using hget?
    | succ k' => simp at hkj
  · intro u hu v hv heq
    rw [hvars] at hu hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · rfl
    · simp [bind] at heq; exact absurd heq hab
    · simp [bind] at heq; exact absurd heq hac
    · simp [bind] at heq; exact absurd heq.symm hab
    · rfl
    · simp [bind] at heq; exact absurd heq hbc
    · simp [bind] at heq; exact absurd heq.symm hac
    · simp [bind] at heq; exact absurd heq.symm hbc
    · rfl
  · intro v hv
    rw [hfr] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv
    simpa [bind] using hc

private theorem removeIndices_cons_single_perm (s : State) (idx : Nat) (e : Edge)
    (hlt : idx < s.length) (hget : s[idx]? = some e) :
    (removeIndices s [idx] ++ [e]).Perm s := by
  have hp := removeIndices_perm_split s [idx] (by simp) (by intro i hi; simp at hi; subst hi; exact hlt)
  simpa [hget] using hp

/-! ### 4. Proof 1: `growerLoopTailRule` (`{(0,1)} → {(0,0), (0,1)}`) -/

private theorem loopTail_stepIso_unpack {s T : State} (h : StepIso growerLoopTailRule s T) :
    ∃ (S' : State) (a b : Nat),
      Iso s S' ∧ a ≠ b ∧ (a, b) ∈ S' ∧ MultisetEq (S' ++ [(a, a)]) T := by
  rcases h with ⟨t', ⟨used, bind, hlen, hnd, hlt, hmatch, hinj, _, hmeq⟩, ⟨f, g, hbij, hmf⟩⟩
  have hsplit := concreteStep_lhs_split hlen hnd hlt hmatch
  have hab : bind 0 ≠ bind 1 := fun heq => by
    have := hinj 0 (by decide) 1 (by decide) heq; cases this
  have hmem_ab : (bind 0, bind 1) ∈ s :=
    hsplit.subset (List.mem_append_right _ (by simp [growerLoopTailRule, mapEdge]))
  have hperm_t' : (s ++ [(bind 0, bind 0)]).Perm
                  (removeIndices s used ++ growerLoopTailRule.rhs.map (mapEdge bind)) := by
    have h1 : (s ++ [(bind 0, bind 0)]).Perm
              ((removeIndices s used ++ [(bind 0, bind 1)]) ++ [(bind 0, bind 0)]) :=
      hsplit.symm.append (List.Perm.refl _)
    have h2 : ((removeIndices s used ++ [(bind 0, bind 1)]) ++ [(bind 0, bind 0)]).Perm
              (removeIndices s used ++ [(bind 0, bind 0), (bind 0, bind 1)]) := by
      rw [List.append_assoc]
      exact (List.Perm.refl _).append (List.Perm.swap _ _ [])
    simpa [growerLoopTailRule, mapEdge] using h1.trans h2
  have hmt' : MultisetEq (s ++ [(bind 0, bind 0)]) t' := multisetEq_trans (perm_multisetEq hperm_t') hmeq
  refine ⟨mapState f s, f (bind 0), f (bind 1),
          ⟨f, g, hbij, multisetEq_refl _⟩,
          fun heq => hab (hbij.injective heq),
          List.mem_map.mpr ⟨(bind 0, bind 1), hmem_ab, rfl⟩, ?_⟩
  have hmf' := multisetEq_trans (mapState_multisetEq hbij hmt') hmf
  simpa [mapState, mapEdge, List.map_append] using hmf'

private theorem loopTail_stepIso_of_edge {s : State} {a b : Nat} (hab : a ≠ b) (he : (a, b) ∈ s) :
    StepIso growerLoopTailRule s (s ++ [(a, a)]) := by
  rcases concreteStep_single_nonfresh growerLoopTailRule rfl (by decide) (by decide) s a b hab he
    with ⟨idx, hlt, hget, hcs⟩
  refine ⟨_, hcs, iso_of_multisetEq (perm_multisetEq ?_)⟩
  have hp := removeIndices_cons_single_perm s idx (a, b) hlt hget
  have h1 : (removeIndices s [idx] ++ [(a, a), (a, b)]).Perm
            ((removeIndices s [idx] ++ [(a, b)]) ++ [(a, a)]) := by
    rw [List.append_assoc]
    exact (List.Perm.refl _).append (List.Perm.swap _ _ [])
  simpa [growerLoopTailRule, mapEdge] using h1.trans (hp.append (List.Perm.refl _))

theorem grower_loop_tail_fmin_globally_injective :
    IsSemanticD1 growerLoopTailRule ∧
    (∀ s1 s2 T, IsFMinImage growerLoopTailRule s1 T → IsFMinImage growerLoopTailRule s2 T → Iso s1 s2) ∧
    (∀ s1 s2 W, ¬ ValidR1Collision growerLoopTailRule .minSucc s1 s2 W) := by
  have hsem : IsSemanticD1 growerLoopTailRule :=
    checkGloballySemanticD1_sound growerLoopTailRule (by decide)
  have hinj : ∀ s1 s2 T, IsFMinImage growerLoopTailRule s1 T → IsFMinImage growerLoopTailRule s2 T → Iso s1 s2 := by
    intro s1 s2 T hf1 hf2
    rcases loopTail_stepIso_unpack hf1.2.1 with ⟨S1', a1, b1, hi1, hab1, he1, hm1⟩
    rcases loopTail_stepIso_unpack hf2.2.1 with ⟨S2', a2, b2, hi2, hab2, he2, hm2⟩
    by_cases heq : a1 = a2
    · subst heq
      have hms : MultisetEq S1' S2' := by
        intro e
        have h1 := hm1 e; have h2 := hm2 e
        simp only [List.count_append] at h1 h2; omega
      exact hi1.trans ((iso_of_multisetEq hms).trans hi2.symm)
    · exfalso
      cases Nat.lt_or_gt_of_ne heq with
      | inl hlt =>
        have he1_T : (a1, b1) ∈ T := (multisetEq_mem hm1 _).mp (List.mem_append_left _ he1)
        have he1_S2 : (a1, b1) ∈ S2' :=
          mem_of_multisetEq_append_singleton_ne hm2 he1_T (fun h => by cases h; exact hab1 rfl)
        have hstep := stepIso_of_iso_left hi2.symm (loopTail_stepIso_of_edge hab1 he1_S2)
        have ⟨hle, hne⟩ := edge_lt_of_fst_lt (b1 := a1) (b2 := a2) hlt
        exact not_fmin_of_smaller_step hf2 hm2 hstep hle hne
      | inr hgt =>
        have he2_T : (a2, b2) ∈ T := (multisetEq_mem hm2 _).mp (List.mem_append_left _ he2)
        have he2_S1 : (a2, b2) ∈ S1' :=
          mem_of_multisetEq_append_singleton_ne hm1 he2_T (fun h => by cases h; exact hab2 rfl)
        have hstep := stepIso_of_iso_left hi1.symm (loopTail_stepIso_of_edge hab2 he2_S1)
        have ⟨hle, hne⟩ := edge_lt_of_fst_lt (b1 := a2) (b2 := a1) hgt
        exact not_fmin_of_smaller_step hf1 hm1 hstep hle hne
  exact ⟨hsem, hinj, fun s1 s2 W hcol =>
    let ⟨hne, hf1, hf2⟩ := isFMinImage_of_validR1Collision hcol
    hne (hinj s1 s2 W hf1 hf2)⟩

/-! ### 5. Proof 2: `growerLoopHeadRule` (`{(0,1)} → {(0,1), (1,1)}`) -/

private theorem loopHead_stepIso_unpack {s T : State} (h : StepIso growerLoopHeadRule s T) :
    ∃ (S' : State) (a b : Nat),
      Iso s S' ∧ a ≠ b ∧ (a, b) ∈ S' ∧ MultisetEq (S' ++ [(b, b)]) T := by
  rcases h with ⟨t', ⟨used, bind, hlen, hnd, hlt, hmatch, hinj, _, hmeq⟩, ⟨f, g, hbij, hmf⟩⟩
  have hsplit := concreteStep_lhs_split hlen hnd hlt hmatch
  have hab : bind 0 ≠ bind 1 := fun heq => by
    have := hinj 0 (by decide) 1 (by decide) heq; cases this
  have hmem_ab : (bind 0, bind 1) ∈ s :=
    hsplit.subset (List.mem_append_right _ (by simp [growerLoopHeadRule, mapEdge]))
  have hperm_t' : (s ++ [(bind 1, bind 1)]).Perm
                  (removeIndices s used ++ growerLoopHeadRule.rhs.map (mapEdge bind)) := by
    have h1 : (s ++ [(bind 1, bind 1)]).Perm
              ((removeIndices s used ++ [(bind 0, bind 1)]) ++ [(bind 1, bind 1)]) :=
      hsplit.symm.append (List.Perm.refl _)
    simpa [growerLoopHeadRule, mapEdge, List.append_assoc] using h1
  have hmt' : MultisetEq (s ++ [(bind 1, bind 1)]) t' := multisetEq_trans (perm_multisetEq hperm_t') hmeq
  refine ⟨mapState f s, f (bind 0), f (bind 1),
          ⟨f, g, hbij, multisetEq_refl _⟩,
          fun heq => hab (hbij.injective heq),
          List.mem_map.mpr ⟨(bind 0, bind 1), hmem_ab, rfl⟩, ?_⟩
  have hmf' := multisetEq_trans (mapState_multisetEq hbij hmt') hmf
  simpa [mapState, mapEdge, List.map_append] using hmf'

private theorem loopHead_stepIso_of_edge {s : State} {a b : Nat} (hab : a ≠ b) (he : (a, b) ∈ s) :
    StepIso growerLoopHeadRule s (s ++ [(b, b)]) := by
  rcases concreteStep_single_nonfresh growerLoopHeadRule rfl (by decide) (by decide) s a b hab he
    with ⟨idx, hlt, hget, hcs⟩
  refine ⟨_, hcs, iso_of_multisetEq (perm_multisetEq ?_)⟩
  have hp := removeIndices_cons_single_perm s idx (a, b) hlt hget
  simpa [growerLoopHeadRule, mapEdge, List.append_assoc] using hp.append (List.Perm.refl [(b, b)])

theorem grower_loop_head_fmin_globally_injective :
    IsSemanticD1 growerLoopHeadRule ∧
    (∀ s1 s2 T, IsFMinImage growerLoopHeadRule s1 T → IsFMinImage growerLoopHeadRule s2 T → Iso s1 s2) ∧
    (∀ s1 s2 W, ¬ ValidR1Collision growerLoopHeadRule .minSucc s1 s2 W) := by
  have hsem : IsSemanticD1 growerLoopHeadRule :=
    checkGloballySemanticD1_sound growerLoopHeadRule (by decide)
  have hinj : ∀ s1 s2 T, IsFMinImage growerLoopHeadRule s1 T → IsFMinImage growerLoopHeadRule s2 T → Iso s1 s2 := by
    intro s1 s2 T hf1 hf2
    rcases loopHead_stepIso_unpack hf1.2.1 with ⟨S1', a1, b1, hi1, hab1, he1, hm1⟩
    rcases loopHead_stepIso_unpack hf2.2.1 with ⟨S2', a2, b2, hi2, hab2, he2, hm2⟩
    by_cases heq : b1 = b2
    · subst heq
      have hms : MultisetEq S1' S2' := by
        intro e
        have h1 := hm1 e; have h2 := hm2 e
        simp only [List.count_append] at h1 h2; omega
      exact hi1.trans ((iso_of_multisetEq hms).trans hi2.symm)
    · exfalso
      cases Nat.lt_or_gt_of_ne heq with
      | inl hlt =>
        have he1_T : (a1, b1) ∈ T := (multisetEq_mem hm1 _).mp (List.mem_append_left _ he1)
        have he1_S2 : (a1, b1) ∈ S2' :=
          mem_of_multisetEq_append_singleton_ne hm2 he1_T (fun h => by cases h; exact hab1 rfl)
        have hstep := stepIso_of_iso_left hi2.symm (loopHead_stepIso_of_edge hab1 he1_S2)
        have ⟨hle, hne⟩ := edge_lt_of_fst_lt (b1 := b1) (b2 := b2) hlt
        exact not_fmin_of_smaller_step hf2 hm2 hstep hle hne
      | inr hgt =>
        have he2_T : (a2, b2) ∈ T := (multisetEq_mem hm2 _).mp (List.mem_append_left _ he2)
        have he2_S1 : (a2, b2) ∈ S1' :=
          mem_of_multisetEq_append_singleton_ne hm1 he2_T (fun h => by cases h; exact hab2 rfl)
        have hstep := stepIso_of_iso_left hi1.symm (loopHead_stepIso_of_edge hab2 he2_S1)
        have ⟨hle, hne⟩ := edge_lt_of_fst_lt (b1 := b2) (b2 := b1) hgt
        exact not_fmin_of_smaller_step hf1 hm1 hstep hle hne
  exact ⟨hsem, hinj, fun s1 s2 W hcol =>
    let ⟨hne, hf1, hf2⟩ := isFMinImage_of_validR1Collision hcol
    hne (hinj s1 s2 W hf1 hf2)⟩

/-! ### 6. Proof 3: `growerDoubleEdgeRule` (`{(0,1)} → {(0,1), (0,1)}`) -/

private theorem doubleEdge_stepIso_unpack {s T : State} (h : StepIso growerDoubleEdgeRule s T) :
    ∃ (S' : State) (a b : Nat),
      Iso s S' ∧ a ≠ b ∧ (a, b) ∈ S' ∧ MultisetEq (S' ++ [(a, b)]) T := by
  rcases h with ⟨t', ⟨used, bind, hlen, hnd, hlt, hmatch, hinj, _, hmeq⟩, ⟨f, g, hbij, hmf⟩⟩
  have hsplit := concreteStep_lhs_split hlen hnd hlt hmatch
  have hab : bind 0 ≠ bind 1 := fun heq => by
    have := hinj 0 (by decide) 1 (by decide) heq; cases this
  have hmem_ab : (bind 0, bind 1) ∈ s :=
    hsplit.subset (List.mem_append_right _ (by simp [growerDoubleEdgeRule, mapEdge]))
  have hperm_t' : (s ++ [(bind 0, bind 1)]).Perm
                  (removeIndices s used ++ growerDoubleEdgeRule.rhs.map (mapEdge bind)) := by
    have h1 : (s ++ [(bind 0, bind 1)]).Perm
              ((removeIndices s used ++ [(bind 0, bind 1)]) ++ [(bind 0, bind 1)]) :=
      hsplit.symm.append (List.Perm.refl _)
    simpa [growerDoubleEdgeRule, mapEdge, List.append_assoc] using h1
  have hmt' : MultisetEq (s ++ [(bind 0, bind 1)]) t' := multisetEq_trans (perm_multisetEq hperm_t') hmeq
  refine ⟨mapState f s, f (bind 0), f (bind 1),
          ⟨f, g, hbij, multisetEq_refl _⟩,
          fun heq => hab (hbij.injective heq),
          List.mem_map.mpr ⟨(bind 0, bind 1), hmem_ab, rfl⟩, ?_⟩
  have hmf' := multisetEq_trans (mapState_multisetEq hbij hmt') hmf
  simpa [mapState, mapEdge, List.map_append] using hmf'

private theorem doubleEdge_stepIso_of_edge {s : State} {a b : Nat} (hab : a ≠ b) (he : (a, b) ∈ s) :
    StepIso growerDoubleEdgeRule s (s ++ [(a, b)]) := by
  rcases concreteStep_single_nonfresh growerDoubleEdgeRule rfl (by decide) (by decide) s a b hab he
    with ⟨idx, hlt, hget, hcs⟩
  refine ⟨_, hcs, iso_of_multisetEq (perm_multisetEq ?_)⟩
  have hp := removeIndices_cons_single_perm s idx (a, b) hlt hget
  simpa [growerDoubleEdgeRule, mapEdge, List.append_assoc] using hp.append (List.Perm.refl [(a, b)])

theorem grower_double_edge_fmin_globally_injective :
    IsSemanticD1 growerDoubleEdgeRule ∧
    (∀ s1 s2 T, IsFMinImage growerDoubleEdgeRule s1 T → IsFMinImage growerDoubleEdgeRule s2 T → Iso s1 s2) ∧
    (∀ s1 s2 W, ¬ ValidR1Collision growerDoubleEdgeRule .minSucc s1 s2 W) := by
  have hsem : IsSemanticD1 growerDoubleEdgeRule :=
    checkGloballySemanticD1_sound growerDoubleEdgeRule (by decide)
  have hinj : ∀ s1 s2 T, IsFMinImage growerDoubleEdgeRule s1 T → IsFMinImage growerDoubleEdgeRule s2 T → Iso s1 s2 := by
    intro s1 s2 T hf1 hf2
    rcases doubleEdge_stepIso_unpack hf1.2.1 with ⟨S1', a1, b1, hi1, hab1, he1, hm1⟩
    rcases doubleEdge_stepIso_unpack hf2.2.1 with ⟨S2', a2, b2, hi2, hab2, he2, hm2⟩
    by_cases heq : (a1, b1) = (a2, b2)
    · rw [heq] at hm1
      have hms : MultisetEq S1' S2' := by
        intro e
        have h1 := hm1 e; have h2 := hm2 e
        simp only [List.count_append] at h1 h2; omega
      exact hi1.trans ((iso_of_multisetEq hms).trans hi2.symm)
    · exfalso
      rcases LinOrd.le_total (a1, b1) (a2, b2) with hle12 | hle21
      · have he1_T : (a1, b1) ∈ T := (multisetEq_mem hm1 _).mp (List.mem_append_left _ he1)
        have he1_S2 : (a1, b1) ∈ S2' := mem_of_multisetEq_append_singleton_ne hm2 he1_T heq
        have hstep := stepIso_of_iso_left hi2.symm (doubleEdge_stepIso_of_edge hab1 he1_S2)
        exact not_fmin_of_smaller_step hf2 hm2 hstep hle12 heq
      · have he2_T : (a2, b2) ∈ T := (multisetEq_mem hm2 _).mp (List.mem_append_left _ he2)
        have he2_S1 : (a2, b2) ∈ S1' := mem_of_multisetEq_append_singleton_ne hm1 he2_T (Ne.symm heq)
        have hstep := stepIso_of_iso_left hi1.symm (doubleEdge_stepIso_of_edge hab2 he2_S1)
        exact not_fmin_of_smaller_step hf1 hm1 hstep hle21 (Ne.symm heq)
  exact ⟨hsem, hinj, fun s1 s2 W hcol =>
    let ⟨hne, hf1, hf2⟩ := isFMinImage_of_validR1Collision hcol
    hne (hinj s1 s2 W hf1 hf2)⟩

/-! ### 7. Proof 4: `growerPendOutRule` (`{(0,1)} → {(0,1), (1,2)}`) — Fresh Sink-Leaf Grower -/

private theorem pendOut_stepIso_unpack {s T : State} (h : StepIso growerPendOutRule s T) :
    ∃ (S' : State) (u v w : Nat),
      Iso s S' ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      (u, v) ∈ S' ∧ ¬ IsActive S' w ∧ MultisetEq (S' ++ [(v, w)]) T := by
  rcases h with ⟨t', ⟨used, bind, hlen, hnd, hlt, hmatch, hinj, hfresh, hmeq⟩, ⟨f, g, hbij, hmf⟩⟩
  have hsplit := concreteStep_lhs_split hlen hnd hlt hmatch
  have h01 : bind 0 ≠ bind 1 := fun heq => by have := hinj 0 (by decide) 1 (by decide) heq; cases this
  have h12 : bind 1 ≠ bind 2 := fun heq => by have := hinj 1 (by decide) 2 (by decide) heq; cases this
  have h02 : bind 0 ≠ bind 2 := fun heq => by have := hinj 0 (by decide) 2 (by decide) heq; cases this
  have h2fr : ¬ IsActive s (bind 2) := hfresh 2 (by decide)
  have hmem_uv : (bind 0, bind 1) ∈ s :=
    hsplit.subset (List.mem_append_right _ (by simp [growerPendOutRule, mapEdge]))
  have hperm_t' : (s ++ [(bind 1, bind 2)]).Perm
                  (removeIndices s used ++ growerPendOutRule.rhs.map (mapEdge bind)) := by
    have h1 : (s ++ [(bind 1, bind 2)]).Perm
              ((removeIndices s used ++ [(bind 0, bind 1)]) ++ [(bind 1, bind 2)]) :=
      hsplit.symm.append (List.Perm.refl _)
    simpa [growerPendOutRule, mapEdge, List.append_assoc] using h1
  have hmt' : MultisetEq (s ++ [(bind 1, bind 2)]) t' := multisetEq_trans (perm_multisetEq hperm_t') hmeq
  refine ⟨mapState f s, f (bind 0), f (bind 1), f (bind 2),
          ⟨f, g, hbij, multisetEq_refl _⟩,
          fun heq => h01 (hbij.injective heq),
          fun heq => h12 (hbij.injective heq),
          fun heq => h02 (hbij.injective heq),
          List.mem_map.mpr ⟨(bind 0, bind 1), hmem_uv, rfl⟩,
          ?_, ?_⟩
  · rintro ⟨e', he', hve'⟩
    simp only [mapState, List.mem_map] at he'
    rcases he' with ⟨e, he, rfl⟩
    apply h2fr
    refine ⟨e, he, ?_⟩
    rcases hve' with h1 | h2
    · exact Or.inl (hbij.injective h1)
    · exact Or.inr (hbij.injective h2)
  · have hmf' := multisetEq_trans (mapState_multisetEq hbij hmt') hmf
    simpa [mapState, mapEdge, List.map_append] using hmf'

private theorem pendOut_stepIso_of_edge {s : State} {u v w : Nat}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (he : (u, v) ∈ s) (hw : ¬ IsActive s w) :
    StepIso growerPendOutRule s (s ++ [(v, w)]) := by
  rcases concreteStep_single_fresh growerPendOutRule rfl (by decide) (by decide) s u v w huv huw hvw he hw
    with ⟨idx, hlt, hget, hcs⟩
  refine ⟨_, hcs, iso_of_multisetEq (perm_multisetEq ?_)⟩
  have hp := removeIndices_cons_single_perm s idx (u, v) hlt hget
  simpa [growerPendOutRule, mapEdge, List.append_assoc] using hp.append (List.Perm.refl [(v, w)])

private theorem iso_of_same_support_sink_leaves {S1 S2 : State} {v w1 w2 : Nat}
    (hvw1 : v ≠ w1) (hvw2 : v ≠ w2)
    (hw1 : ¬ IsActive S1 w1) (hw2 : ¬ IsActive S2 w2)
    (hmeq : MultisetEq (S1 ++ [(v, w1)]) (S2 ++ [(v, w2)])) : Iso S1 S2 := by
  by_cases hww : w1 = w2
  · subst hww
    apply iso_of_multisetEq
    intro e
    have h := hmeq e
    simp only [List.count_append] at h; omega
  · let τ := transpNat w1 w2
    have hτbij : IsBij τ τ := transpNat_isBij w1 w2
    have hτv : τ v = v := by simp [τ, transpNat, beq_false_of_ne hvw1, beq_false_of_ne hvw2]
    have hτ1 : τ w1 = w2 := by simp [τ, transpNat]
    have hτ2 : τ w2 = w1 := by simp [τ, transpNat, beq_false_of_ne (Ne.symm hww)]
    have hS1_no1 : ∀ e ∈ S1, e.1 ≠ w1 ∧ e.2 ≠ w1 := fun e he =>
      ⟨fun h => hw1 ⟨e, he, Or.inl h⟩, fun h => hw1 ⟨e, he, Or.inr h⟩⟩
    have hS2_no2 : ∀ e ∈ S2, e.1 ≠ w2 ∧ e.2 ≠ w2 := fun e he =>
      ⟨fun h => hw2 ⟨e, he, Or.inl h⟩, fun h => hw2 ⟨e, he, Or.inr h⟩⟩
    have hS1_only2 : ∀ e ∈ S1, (e.1 = w2 ∨ e.2 = w2) → e = (v, w2) := by
      intro e he htouch
      have he' := (multisetEq_mem hmeq e).mp (List.mem_append_left _ he)
      rw [List.mem_append] at he'
      rcases he' with hS2 | hvw
      · rcases htouch with h1 | h2
        · exact absurd h1 (hS2_no2 e hS2).1
        · exact absurd h2 (hS2_no2 e hS2).2
      · simp at hvw; exact hvw
    have hS2_only1 : ∀ e ∈ S2, (e.1 = w1 ∨ e.2 = w1) → e = (v, w1) := by
      intro e he htouch
      have he' := (multisetEq_mem hmeq e).mpr (List.mem_append_left _ he)
      rw [List.mem_append] at he'
      rcases he' with hS1 | hvw
      · rcases htouch with h1 | h2
        · exact absurd h1 (hS1_no1 e hS1).1
        · exact absurd h2 (hS1_no1 e hS1).2
      · simp at hvw; exact hvw
    have hne_edges : (v, w1) ≠ (v, w2) := fun h => hww (congrArg Prod.snd h)
    have hS1_cnt2 : S1.count (v, w2) = 1 := by
      have h := hmeq (v, w2)
      have h0 : S2.count (v, w2) = 0 := List.count_eq_zero.mpr (fun hm => (hS2_no2 _ hm).2 rfl)
      simp only [List.count_append, h0, List.count_cons, List.count_nil,
                 beq_self_eq_true, beq_false_of_ne hne_edges, Bool.false_eq_true, ↓reduceIte] at h
      omega
    have hS2_cnt1 : S2.count (v, w1) = 1 := by
      have h := hmeq (v, w1)
      have h0 : S1.count (v, w1) = 0 := List.count_eq_zero.mpr (fun hm => (hS1_no1 _ hm).2 rfl)
      simp only [List.count_append, h0, List.count_cons, List.count_nil,
                 beq_self_eq_true, beq_false_of_ne (Ne.symm hne_edges), Bool.false_eq_true, ↓reduceIte] at h
      omega
    refine ⟨τ, τ, hτbij, ?_⟩
    intro e
    rw [mapState_count hτbij S1 e]
    by_cases he1 : e = (v, w1)
    · subst he1
      have hme : mapEdge τ (v, w1) = (v, w2) := by simp [mapEdge, hτv, hτ1]
      rw [hme, hS1_cnt2, hS2_cnt1]
    · by_cases he2 : e = (v, w2)
      · subst he2
        have hme : mapEdge τ (v, w2) = (v, w1) := by simp [mapEdge, hτv, hτ2]
        have h01 : S1.count (v, w1) = 0 := List.count_eq_zero.mpr (fun hm => (hS1_no1 _ hm).2 rfl)
        have h02 : S2.count (v, w2) = 0 := List.count_eq_zero.mpr (fun hm => (hS2_no2 _ hm).2 rfl)
        rw [hme, h01, h02]
      · by_cases htouch : e.1 = w1 ∨ e.2 = w1 ∨ e.1 = w2 ∨ e.2 = w2
        · have hnot2 : e ∉ S2 := by
            intro hm
            rcases htouch with h1 | h2 | h3 | h4
            · exact he1 (hS2_only1 e hm (Or.inl h1))
            · exact he1 (hS2_only1 e hm (Or.inr h2))
            · exact (hS2_no2 e hm).1 h3
            · exact (hS2_no2 e hm).2 h4
          have hnot1 : mapEdge τ e ∉ S1 := by
            intro hm
            have ht' : (mapEdge τ e).1 = w1 ∨ (mapEdge τ e).2 = w1 ∨
                       (mapEdge τ e).1 = w2 ∨ (mapEdge τ e).2 = w2 := by
              simp only [mapEdge]
              rcases htouch with h1 | h2 | h3 | h4
              · exact Or.inr (Or.inr (Or.inl (by rw [h1, hτ1])))
              · exact Or.inr (Or.inr (Or.inr (by rw [h2, hτ1])))
              · exact Or.inl (by rw [h3, hτ2])
              · exact Or.inr (Or.inl (by rw [h4, hτ2]))
            rcases ht' with h1 | h2 | h3 | h4
            · exact (hS1_no1 _ hm).1 h1
            · exact (hS1_no1 _ hm).2 h2
            · have hme_eq := hS1_only2 _ hm (Or.inl h3)
              have he_is : e = (v, w1) := by
                have c1 : τ (τ e.1) = τ v := congrArg τ (congrArg Prod.fst hme_eq)
                have c2 : τ (τ e.2) = τ w2 := congrArg τ (congrArg Prod.snd hme_eq)
                rw [hτbij.1, hτv] at c1; rw [hτbij.1, hτ2] at c2
                exact Prod.ext c1 c2
              exact he1 he_is
            · have hme_eq := hS1_only2 _ hm (Or.inr h4)
              have he_is : e = (v, w1) := by
                have c1 : τ (τ e.1) = τ v := congrArg τ (congrArg Prod.fst hme_eq)
                have c2 : τ (τ e.2) = τ w2 := congrArg τ (congrArg Prod.snd hme_eq)
                rw [hτbij.1, hτv] at c1; rw [hτbij.1, hτ2] at c2
                exact Prod.ext c1 c2
              exact he1 he_is
          rw [List.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]
        · have h1 : e.1 ≠ w1 := fun h => htouch (Or.inl h)
          have h2 : e.2 ≠ w1 := fun h => htouch (Or.inr (Or.inl h))
          have h3 : e.1 ≠ w2 := fun h => htouch (Or.inr (Or.inr (Or.inl h)))
          have h4 : e.2 ≠ w2 := fun h => htouch (Or.inr (Or.inr (Or.inr h)))
          have hfix : mapEdge τ e = e := by
            rcases e with ⟨a, b⟩
            simp [mapEdge, τ, transpNat, beq_false_of_ne h1, beq_false_of_ne h2,
                  beq_false_of_ne h3, beq_false_of_ne h4]
          rw [hfix]
          have h := hmeq e
          simp only [List.count_append, List.count_cons, List.count_nil,
                     beq_false_of_ne (Ne.symm he1), beq_false_of_ne (Ne.symm he2),
                     Bool.false_eq_true, ↓reduceIte] at h
          omega

theorem grower_pend_out_fmin_globally_injective :
    IsSemanticD1 growerPendOutRule ∧
    (∀ s1 s2 T, IsFMinImage growerPendOutRule s1 T → IsFMinImage growerPendOutRule s2 T → Iso s1 s2) ∧
    (∀ s1 s2 W, ¬ ValidR1Collision growerPendOutRule .minSucc s1 s2 W) := by
  have hsem : IsSemanticD1 growerPendOutRule :=
    checkGloballySemanticD1_sound growerPendOutRule (by decide)
  have hinj : ∀ s1 s2 T, IsFMinImage growerPendOutRule s1 T → IsFMinImage growerPendOutRule s2 T → Iso s1 s2 := by
    intro s1 s2 T hf1 hf2
    rcases pendOut_stepIso_unpack hf1.2.1 with ⟨S1', u1, v1, w1, hi1, huv1, hvw1, _, he1, hw1, hm1⟩
    rcases pendOut_stepIso_unpack hf2.2.1 with ⟨S2', u2, v2, w2, hi2, huv2, hvw2, _, he2, hw2, hm2⟩
    by_cases hv : v1 = v2
    · subst hv
      have h12 := multisetEq_trans hm1 (multisetEq_symm hm2)
      exact hi1.trans ((iso_of_same_support_sink_leaves hvw1 hvw2 hw1 hw2 h12).trans hi2.symm)
    · exfalso
      cases Nat.lt_or_gt_of_ne hv with
      | inl hlt =>
        -- `v1 < v2`: `v1 ≠ w2` (since `(v1, w1) ∈ T` and `¬ IsActive S2' w2`), so `(u1, v1) ∈ S2'`!
        have hv1_ne_w2 : v1 ≠ w2 := by
          intro heq; subst heq
          have hmT : (v1, w1) ∈ T := (multisetEq_mem hm1 _).mp (List.mem_append_right _ List.mem_cons_self)
          have hm2' := (multisetEq_mem hm2 _).mpr hmT
          rw [List.mem_append] at hm2'
          rcases hm2' with hS2 | hsing
          · exact hw2 ⟨(v1, w1), hS2, Or.inl rfl⟩
          · simp at hsing; exact hv hsing.1
        have he1_T : (u1, v1) ∈ T := (multisetEq_mem hm1 _).mp (List.mem_append_left _ he1)
        have he1_S2 : (u1, v1) ∈ S2' :=
          mem_of_multisetEq_append_singleton_ne hm2 he1_T (fun h => hv1_ne_w2 (congrArg Prod.snd h))
        have hu1_ne_w2 : u1 ≠ w2 := fun h => hw2 ⟨(u1, v1), he1_S2, Or.inl h⟩
        have hstep := stepIso_of_iso_left hi2.symm
          (pendOut_stepIso_of_edge huv1 hu1_ne_w2 hv1_ne_w2 he1_S2 hw2)
        have ⟨hle, hne⟩ := edge_lt_of_fst_lt (b1 := w2) (b2 := w2) hlt
        exact not_fmin_of_smaller_step hf2 hm2 hstep hle hne
      | inr hgt =>
        have hv2_ne_w1 : v2 ≠ w1 := by
          intro heq; subst heq
          have hmT : (v2, w2) ∈ T := (multisetEq_mem hm2 _).mp (List.mem_append_right _ List.mem_cons_self)
          have hm1' := (multisetEq_mem hm1 _).mpr hmT
          rw [List.mem_append] at hm1'
          rcases hm1' with hS1 | hsing
          · exact hw1 ⟨(v2, w2), hS1, Or.inl rfl⟩
          · simp at hsing; exact hv hsing.1.symm
        have he2_T : (u2, v2) ∈ T := (multisetEq_mem hm2 _).mp (List.mem_append_left _ he2)
        have he2_S1 : (u2, v2) ∈ S1' :=
          mem_of_multisetEq_append_singleton_ne hm1 he2_T (fun h => hv2_ne_w1 (congrArg Prod.snd h))
        have hu2_ne_w1 : u2 ≠ w1 := fun h => hw1 ⟨(u2, v2), he2_S1, Or.inl h⟩
        have hstep := stepIso_of_iso_left hi1.symm
          (pendOut_stepIso_of_edge huv2 hu2_ne_w1 hv2_ne_w1 he2_S1 hw1)
        have ⟨hle, hne⟩ := edge_lt_of_fst_lt (b1 := w1) (b2 := w1) hgt
        exact not_fmin_of_smaller_step hf1 hm1 hstep hle hne
  exact ⟨hsem, hinj, fun s1 s2 W hcol =>
    let ⟨hne, hf1, hf2⟩ := isFMinImage_of_validR1Collision hcol
    hne (hinj s1 s2 W hf1 hf2)⟩

/-! ### 8. Proof 5: `growerPendInRule` (`{(0,1)} → {(0,1), (2,0)}`) — Fresh Source-Leaf Grower -/

private theorem pendIn_stepIso_unpack {s T : State} (h : StepIso growerPendInRule s T) :
    ∃ (S' : State) (v u w : Nat),
      Iso s S' ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧
      (v, u) ∈ S' ∧ ¬ IsActive S' w ∧ MultisetEq (S' ++ [(w, v)]) T := by
  rcases h with ⟨t', ⟨used, bind, hlen, hnd, hlt, hmatch, hinj, hfresh, hmeq⟩, ⟨f, g, hbij, hmf⟩⟩
  have hsplit := concreteStep_lhs_split hlen hnd hlt hmatch
  have h01 : bind 0 ≠ bind 1 := fun heq => by have := hinj 0 (by decide) 1 (by decide) heq; cases this
  have h02 : bind 0 ≠ bind 2 := fun heq => by have := hinj 0 (by decide) 2 (by decide) heq; cases this
  have h12 : bind 1 ≠ bind 2 := fun heq => by have := hinj 1 (by decide) 2 (by decide) heq; cases this
  have h2fr : ¬ IsActive s (bind 2) := hfresh 2 (by decide)
  have hmem_vu : (bind 0, bind 1) ∈ s :=
    hsplit.subset (List.mem_append_right _ (by simp [growerPendInRule, mapEdge]))
  have hperm_t' : (s ++ [(bind 2, bind 0)]).Perm
                  (removeIndices s used ++ growerPendInRule.rhs.map (mapEdge bind)) := by
    have h1 : (s ++ [(bind 2, bind 0)]).Perm
              ((removeIndices s used ++ [(bind 0, bind 1)]) ++ [(bind 2, bind 0)]) :=
      hsplit.symm.append (List.Perm.refl _)
    simpa [growerPendInRule, mapEdge, List.append_assoc] using h1
  have hmt' : MultisetEq (s ++ [(bind 2, bind 0)]) t' := multisetEq_trans (perm_multisetEq hperm_t') hmeq
  refine ⟨mapState f s, f (bind 0), f (bind 1), f (bind 2),
          ⟨f, g, hbij, multisetEq_refl _⟩,
          fun heq => h01 (hbij.injective heq),
          fun heq => h02 (hbij.injective heq),
          fun heq => h12 (hbij.injective heq),
          List.mem_map.mpr ⟨(bind 0, bind 1), hmem_vu, rfl⟩,
          ?_, ?_⟩
  · rintro ⟨e', he', hve'⟩
    simp only [mapState, List.mem_map] at he'
    rcases he' with ⟨e, he, rfl⟩
    apply h2fr
    refine ⟨e, he, ?_⟩
    rcases hve' with h1 | h2
    · exact Or.inl (hbij.injective h1)
    · exact Or.inr (hbij.injective h2)
  · have hmf' := multisetEq_trans (mapState_multisetEq hbij hmt') hmf
    simpa [mapState, mapEdge, List.map_append] using hmf'

private theorem pendIn_stepIso_of_edge {s : State} {v u w : Nat}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (he : (v, u) ∈ s) (hw : ¬ IsActive s w) :
    StepIso growerPendInRule s (s ++ [(w, v)]) := by
  rcases concreteStep_single_fresh growerPendInRule rfl (by decide) (by decide) s v u w hvu hvw huw he hw
    with ⟨idx, hlt, hget, hcs⟩
  refine ⟨_, hcs, iso_of_multisetEq (perm_multisetEq ?_)⟩
  have hp := removeIndices_cons_single_perm s idx (v, u) hlt hget
  simpa [growerPendInRule, mapEdge, List.append_assoc] using hp.append (List.Perm.refl [(w, v)])

private theorem iso_of_same_support_source_leaves {S1 S2 : State} {v w1 w2 : Nat}
    (hvw1 : v ≠ w1) (hvw2 : v ≠ w2)
    (hw1 : ¬ IsActive S1 w1) (hw2 : ¬ IsActive S2 w2)
    (hmeq : MultisetEq (S1 ++ [(w1, v)]) (S2 ++ [(w2, v)])) : Iso S1 S2 := by
  by_cases hww : w1 = w2
  · subst hww
    apply iso_of_multisetEq
    intro e
    have h := hmeq e
    simp only [List.count_append] at h; omega
  · let τ := transpNat w1 w2
    have hτbij : IsBij τ τ := transpNat_isBij w1 w2
    have hτv : τ v = v := by simp [τ, transpNat, beq_false_of_ne hvw1, beq_false_of_ne hvw2]
    have hτ1 : τ w1 = w2 := by simp [τ, transpNat]
    have hτ2 : τ w2 = w1 := by simp [τ, transpNat, beq_false_of_ne (Ne.symm hww)]
    have hS1_no1 : ∀ e ∈ S1, e.1 ≠ w1 ∧ e.2 ≠ w1 := fun e he =>
      ⟨fun h => hw1 ⟨e, he, Or.inl h⟩, fun h => hw1 ⟨e, he, Or.inr h⟩⟩
    have hS2_no2 : ∀ e ∈ S2, e.1 ≠ w2 ∧ e.2 ≠ w2 := fun e he =>
      ⟨fun h => hw2 ⟨e, he, Or.inl h⟩, fun h => hw2 ⟨e, he, Or.inr h⟩⟩
    have hS1_only2 : ∀ e ∈ S1, (e.1 = w2 ∨ e.2 = w2) → e = (w2, v) := by
      intro e he htouch
      have he' := (multisetEq_mem hmeq e).mp (List.mem_append_left _ he)
      rw [List.mem_append] at he'
      rcases he' with hS2 | hvw
      · rcases htouch with h1 | h2
        · exact absurd h1 (hS2_no2 e hS2).1
        · exact absurd h2 (hS2_no2 e hS2).2
      · simp at hvw; exact hvw
    have hS2_only1 : ∀ e ∈ S2, (e.1 = w1 ∨ e.2 = w1) → e = (w1, v) := by
      intro e he htouch
      have he' := (multisetEq_mem hmeq e).mpr (List.mem_append_left _ he)
      rw [List.mem_append] at he'
      rcases he' with hS1 | hvw
      · rcases htouch with h1 | h2
        · exact absurd h1 (hS1_no1 e hS1).1
        · exact absurd h2 (hS1_no1 e hS1).2
      · simp at hvw; exact hvw
    have hne_edges : (w1, v) ≠ (w2, v) := fun h => hww (congrArg Prod.fst h)
    have hS1_cnt2 : S1.count (w2, v) = 1 := by
      have h := hmeq (w2, v)
      have h0 : S2.count (w2, v) = 0 := List.count_eq_zero.mpr (fun hm => (hS2_no2 _ hm).1 rfl)
      simp only [List.count_append, h0, List.count_cons, List.count_nil,
                 beq_self_eq_true, beq_false_of_ne hne_edges, Bool.false_eq_true, ↓reduceIte] at h
      omega
    have hS2_cnt1 : S2.count (w1, v) = 1 := by
      have h := hmeq (w1, v)
      have h0 : S1.count (w1, v) = 0 := List.count_eq_zero.mpr (fun hm => (hS1_no1 _ hm).1 rfl)
      simp only [List.count_append, h0, List.count_cons, List.count_nil,
                 beq_self_eq_true, beq_false_of_ne (Ne.symm hne_edges), Bool.false_eq_true, ↓reduceIte] at h
      omega
    refine ⟨τ, τ, hτbij, ?_⟩
    intro e
    rw [mapState_count hτbij S1 e]
    by_cases he1 : e = (w1, v)
    · subst he1
      have hme : mapEdge τ (w1, v) = (w2, v) := by simp [mapEdge, hτv, hτ1]
      rw [hme, hS1_cnt2, hS2_cnt1]
    · by_cases he2 : e = (w2, v)
      · subst he2
        have hme : mapEdge τ (w2, v) = (w1, v) := by simp [mapEdge, hτv, hτ2]
        have h01 : S1.count (w1, v) = 0 := List.count_eq_zero.mpr (fun hm => (hS1_no1 _ hm).1 rfl)
        have h02 : S2.count (w2, v) = 0 := List.count_eq_zero.mpr (fun hm => (hS2_no2 _ hm).1 rfl)
        rw [hme, h01, h02]
      · by_cases htouch : e.1 = w1 ∨ e.2 = w1 ∨ e.1 = w2 ∨ e.2 = w2
        · have hnot2 : e ∉ S2 := by
            intro hm
            rcases htouch with h1 | h2 | h3 | h4
            · exact he1 (hS2_only1 e hm (Or.inl h1))
            · exact he1 (hS2_only1 e hm (Or.inr h2))
            · exact (hS2_no2 e hm).1 h3
            · exact (hS2_no2 e hm).2 h4
          have hnot1 : mapEdge τ e ∉ S1 := by
            intro hm
            have ht' : (mapEdge τ e).1 = w1 ∨ (mapEdge τ e).2 = w1 ∨
                       (mapEdge τ e).1 = w2 ∨ (mapEdge τ e).2 = w2 := by
              simp only [mapEdge]
              rcases htouch with h1 | h2 | h3 | h4
              · exact Or.inr (Or.inr (Or.inl (by rw [h1, hτ1])))
              · exact Or.inr (Or.inr (Or.inr (by rw [h2, hτ1])))
              · exact Or.inl (by rw [h3, hτ2])
              · exact Or.inr (Or.inl (by rw [h4, hτ2]))
            rcases ht' with h1 | h2 | h3 | h4
            · exact (hS1_no1 _ hm).1 h1
            · exact (hS1_no1 _ hm).2 h2
            · have hme_eq := hS1_only2 _ hm (Or.inl h3)
              have he_is : e = (w1, v) := by
                have c1 : τ (τ e.1) = τ w2 := congrArg τ (congrArg Prod.fst hme_eq)
                have c2 : τ (τ e.2) = τ v := congrArg τ (congrArg Prod.snd hme_eq)
                rw [hτbij.1, hτ2] at c1; rw [hτbij.1, hτv] at c2
                exact Prod.ext c1 c2
              exact he1 he_is
            · have hme_eq := hS1_only2 _ hm (Or.inr h4)
              have he_is : e = (w1, v) := by
                have c1 : τ (τ e.1) = τ w2 := congrArg τ (congrArg Prod.fst hme_eq)
                have c2 : τ (τ e.2) = τ v := congrArg τ (congrArg Prod.snd hme_eq)
                rw [hτbij.1, hτ2] at c1; rw [hτbij.1, hτv] at c2
                exact Prod.ext c1 c2
              exact he1 he_is
          rw [List.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]
        · have h1 : e.1 ≠ w1 := fun h => htouch (Or.inl h)
          have h2 : e.2 ≠ w1 := fun h => htouch (Or.inr (Or.inl h))
          have h3 : e.1 ≠ w2 := fun h => htouch (Or.inr (Or.inr (Or.inl h)))
          have h4 : e.2 ≠ w2 := fun h => htouch (Or.inr (Or.inr (Or.inr h)))
          have hfix : mapEdge τ e = e := by
            rcases e with ⟨a, b⟩
            simp [mapEdge, τ, transpNat, beq_false_of_ne h1, beq_false_of_ne h2,
                  beq_false_of_ne h3, beq_false_of_ne h4]
          rw [hfix]
          have h := hmeq e
          simp only [List.count_append, List.count_cons, List.count_nil,
                     beq_false_of_ne (Ne.symm he1), beq_false_of_ne (Ne.symm he2),
                     Bool.false_eq_true, ↓reduceIte] at h
          omega

theorem grower_pend_in_fmin_globally_injective :
    IsSemanticD1 growerPendInRule ∧
    (∀ s1 s2 T, IsFMinImage growerPendInRule s1 T → IsFMinImage growerPendInRule s2 T → Iso s1 s2) ∧
    (∀ s1 s2 W, ¬ ValidR1Collision growerPendInRule .minSucc s1 s2 W) := by
  have hsem : IsSemanticD1 growerPendInRule :=
    checkGloballySemanticD1_sound growerPendInRule (by decide)
  have hinj : ∀ s1 s2 T, IsFMinImage growerPendInRule s1 T → IsFMinImage growerPendInRule s2 T → Iso s1 s2 := by
    intro s1 s2 T hf1 hf2
    rcases pendIn_stepIso_unpack hf1.2.1 with ⟨S1', v1, u1, w1, hi1, hvu1, hvw1, _, he1, hw1, hm1⟩
    rcases pendIn_stepIso_unpack hf2.2.1 with ⟨S2', v2, u2, w2, hi2, hvu2, hvw2, _, he2, hw2, hm2⟩
    by_cases hv : v1 = v2
    · subst hv
      have h12 := multisetEq_trans hm1 (multisetEq_symm hm2)
      exact hi1.trans ((iso_of_same_support_source_leaves hvw1 hvw2 hw1 hw2 h12).trans hi2.symm)
    · exfalso
      cases Nat.lt_or_gt_of_ne hv with
      | inl hlt =>
        -- `v1 < v2`: `v1 ≠ w2` (since `(w1, v1) ∈ T` and `¬ IsActive S2' w2`), so `(v1, u1) ∈ S2'`!
        have hv1_ne_w2 : v1 ≠ w2 := by
          intro heq; subst heq
          have hmT : (w1, v1) ∈ T := (multisetEq_mem hm1 _).mp (List.mem_append_right _ List.mem_cons_self)
          have hm2' := (multisetEq_mem hm2 _).mpr hmT
          rw [List.mem_append] at hm2'
          rcases hm2' with hS2 | hsing
          · exact hw2 ⟨(w1, v1), hS2, Or.inr rfl⟩
          · simp at hsing; exact hv hsing.2
        have he1_T : (v1, u1) ∈ T := (multisetEq_mem hm1 _).mp (List.mem_append_left _ he1)
        have he1_S2 : (v1, u1) ∈ S2' :=
          mem_of_multisetEq_append_singleton_ne hm2 he1_T (fun h => hv1_ne_w2 (congrArg Prod.fst h))
        have hu1_ne_w2 : u1 ≠ w2 := fun h => hw2 ⟨(v1, u1), he1_S2, Or.inr h⟩
        have hstep := stepIso_of_iso_left hi2.symm
          (pendIn_stepIso_of_edge hvu1 hv1_ne_w2 hu1_ne_w2 he1_S2 hw2)
        have ⟨hle, hne⟩ := edge_lt_of_fst_eq_snd_lt (a := w2) hlt
        exact not_fmin_of_smaller_step hf2 hm2 hstep hle hne
      | inr hgt =>
        have hv2_ne_w1 : v2 ≠ w1 := by
          intro heq; subst heq
          have hmT : (w2, v2) ∈ T := (multisetEq_mem hm2 _).mp (List.mem_append_right _ List.mem_cons_self)
          have hm1' := (multisetEq_mem hm1 _).mpr hmT
          rw [List.mem_append] at hm1'
          rcases hm1' with hS1 | hsing
          · exact hw1 ⟨(w2, v2), hS1, Or.inr rfl⟩
          · simp at hsing; exact hv hsing.2.symm
        have he2_T : (v2, u2) ∈ T := (multisetEq_mem hm2 _).mp (List.mem_append_left _ he2)
        have he2_S1 : (v2, u2) ∈ S1' :=
          mem_of_multisetEq_append_singleton_ne hm1 he2_T (fun h => hv2_ne_w1 (congrArg Prod.fst h))
        have hu2_ne_w1 : u2 ≠ w1 := fun h => hw1 ⟨(v2, u2), he2_S1, Or.inr h⟩
        have hstep := stepIso_of_iso_left hi1.symm
          (pendIn_stepIso_of_edge hvu2 hv2_ne_w1 hu2_ne_w1 he2_S1 hw1)
        have ⟨hle, hne⟩ := edge_lt_of_fst_eq_snd_lt (a := w1) hgt
        exact not_fmin_of_smaller_step hf1 hm1 hstep hle hne
  exact ⟨hsem, hinj, fun s1 s2 W hcol =>
    let ⟨hne, hf1, hf2⟩ := isFMinImage_of_validR1Collision hcol
    hne (hinj s1 s2 W hf1 hf2)⟩

/-! ### 9. Unified Q5 Min-Coherence of Growth Theorem (All Five 1→2 Growers!) -/

theorem q5_all_five_growers_fmin_globally_injective :
    q5Growers5.length = 5 ∧
    ∀ entry ∈ q5Growers5,
      IsSemanticD1 entry.2 ∧
      (∀ s1 s2 T, IsFMinImage entry.2 s1 T → IsFMinImage entry.2 s2 T → Iso s1 s2) ∧
      (∀ s1 s2 W, ¬ ValidR1Collision entry.2 .minSucc s1 s2 W) := by
  refine ⟨rfl, ?_⟩
  intro entry hmem
  unfold q5Growers5 at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact grower_loop_head_fmin_globally_injective
  · exact grower_loop_tail_fmin_globally_injective
  · exact grower_double_edge_fmin_globally_injective
  · exact grower_pend_out_fmin_globally_injective
  · exact grower_pend_in_fmin_globally_injective

/-- Non-vacuity witness: every one of the five growers admits an explicit `(s, T)` pair
    satisfying `IsFMinImage r s T` (verified via `checkIsCanonical_sound`,
    `checkStepIso_sound`, and `checkPolicyAllSucc_sound`). -/
private def checkFMinWitness (r : Rule) (s T : State) (sw : StepWitness) : Bool :=
  checkIsCanonical T &&
  checkStepWitness r s T sw &&
  checkPolicyAllSucc r .minSucc s T []

private theorem checkFMinWitness_sound (r : Rule) (s T : State) (sw : StepWitness)
    (h : checkFMinWitness r s T sw = true) : IsFMinImage r s T := by
  unfold checkFMinWitness at h
  simp only [Bool.and_eq_true] at h
  exact ⟨checkIsCanonical_sound T h.1.1,
         checkStepWitness_sound r s T sw h.1.2,
         checkPolicyAllSucc_sound r .minSucc s T [] h.2⟩

theorem q5_growers_fmin_nonvacuous :
    ∀ entry ∈ q5Growers5, ∃ s T, IsFMinImage entry.2 s T := by
  intro entry hmem
  unfold q5Growers5 at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[(0, 1)], [(0, 0), (1, 0)],
      checkFMinWitness_sound growerLoopHeadRule [(0, 1)] [(0, 0), (1, 0)]
        { used := [0], bindTbl := [(0, 0), (1, 1)], perm := [1, 0], inv := [1, 0] } (by decide)⟩
  · exact ⟨[(0, 1)], [(0, 0), (0, 1)],
      checkFMinWitness_sound growerLoopTailRule [(0, 1)] [(0, 0), (0, 1)]
        { used := [0], bindTbl := [(0, 0), (1, 1)], perm := [0, 1], inv := [0, 1] } (by decide)⟩
  · exact ⟨[(0, 1)], [(0, 1), (0, 1)],
      checkFMinWitness_sound growerDoubleEdgeRule [(0, 1)] [(0, 1), (0, 1)]
        { used := [0], bindTbl := [(0, 0), (1, 1)], perm := [0, 1], inv := [0, 1] } (by decide)⟩
  · exact ⟨[(0, 1)], [(0, 1), (1, 2)],
      checkFMinWitness_sound growerPendOutRule [(0, 1)] [(0, 1), (1, 2)]
        { used := [0], bindTbl := [(0, 0), (1, 1), (2, 2)], perm := [0, 1, 2], inv := [0, 1, 2] } (by decide)⟩
  · exact ⟨[(0, 1)], [(0, 1), (1, 2)],
      checkFMinWitness_sound growerPendInRule [(0, 1)] [(0, 1), (1, 2)]
        { used := [0], bindTbl := [(0, 0), (1, 1), (2, 2)], perm := [1, 2, 0], inv := [2, 0, 1] } (by decide)⟩

end DiscreteJacobian
