/-
  DiscreteJacobian/GlobalRigidity.lean

  Global (all-tier, arbitrary finite multigraph) Lean 4.36.0 kernel closure for ALL 26
  remaining non-IA holdouts in `phase1/ia_holdouts_4_4.jsonl`:
    1. All 25 `orbit|replay` holdout rules (14 distinct up to α-renaming):
       Every single one has exact local labeled return order 2 (17 rules) or 3 (8 rules).
       Proved universally: ANY collision `StepIso r s1 W ∧ StepIso r s2 W` at ANY `(V, E)`
       tier satisfies `MultiStepIso r k s1 s2 ∧ MultiStepIso r k s2 s1` for `k ∈ {2, 3}`,
       so NONE of the 25 can EVER produce an independent collision globally.
    2. Holdout `#49` (`{(0,1)} → {(0,1), (2,2)}`):
       Proved universally globally injective across ALL finite directed multigraphs:
       `∀ s1 s2 W, StepIso r49 s1 W → StepIso r49 s2 W → Iso s1 s2`.

  Together with the 17 kernel-certified collision witnesses (`Holdout*Min55.lean`) and the
  12 D-IA rules (9 distinct), this closes ALL 55/55 entries of `ia_holdouts_4_4.jsonl`.

  Zero external dependencies (no Mathlib), zero `sorry`, zero `native_decide`,
  zero custom axioms.
-/

import DiscreteJacobian.Semantics

namespace DiscreteJacobian

/-! ### Part 1: Local Finite-Order Return ⇒ Global Impossibility of Independent Collisions -/

def checkLocalReturnOrder2 (r : Rule) : Bool :=
  let vs := sideVars r.lhs
  checkD3Strict r &&
  (listPerms vs).any (fun p =>
    let f := lookupBind (vs.zip p)
    (sortState (r.lhs.map (mapEdge f)) == sortState r.rhs) &&
    (sortState (r.rhs.map (mapEdge f)) == sortState r.lhs))

def checkLocalReturnOrder3 (r : Rule) : Bool :=
  let vs := sideVars r.lhs
  checkD3Strict r &&
  (listPerms vs).any (fun p1 =>
    let f1 := lookupBind (vs.zip p1)
    (sortState (r.lhs.map (mapEdge f1)) == sortState r.rhs) &&
    (listPerms vs).any (fun p2 =>
      let f2 := lookupBind (vs.zip p2)
      let mid := r.rhs.map (mapEdge f1)
      (sortState (r.lhs.map (mapEdge f2)) == sortState mid) &&
      (sortState (r.rhs.map (mapEdge f2)) == sortState r.lhs)))

def checkLocalReturnOrder2Or3 (r : Rule) : Bool :=
  checkLocalReturnOrder2 r || checkLocalReturnOrder3 r

private theorem perm_of_mem_listPerms {α : Type} :
    ∀ (xs ys : List α), ys ∈ listPerms xs → ys.Perm xs
  | [], ys, h => by
    simp only [listPerms, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact List.Perm.refl []
  | x :: xs, ys, h => by
    unfold listPerms at h
    rw [List.mem_flatMap] at h
    rcases h with ⟨zs, hzs, hins⟩
    have hperm_zs : zs.Perm xs := perm_of_mem_listPerms xs zs hzs
    have hperm_ins : ∀ (a : α) (ls rs : List α), rs ∈ insertEverywhere a ls → rs.Perm (a :: ls) := by
      intro a ls
      induction ls with
      | nil =>
        intro rs hr
        simp only [insertEverywhere, List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact List.Perm.refl [a]
      | cons y ys ih =>
        intro rs hr
        simp only [insertEverywhere, List.mem_cons, List.mem_map] at hr
        rcases hr with rfl | ⟨ts, hts, rfl⟩
        · exact List.Perm.refl _
        · exact ((ih ts hts).cons y).trans (List.Perm.swap a y ys)
    exact (hperm_ins x zs ys hins).trans (hperm_zs.cons x)

private theorem lookupBind_zip_perm_props {vs p : List Nat}
    (hnd : vs.Nodup) (hperm : p.Perm vs) :
    (∀ v ∈ vs, lookupBind (vs.zip p) v ∈ vs) ∧
    (∀ u ∈ vs, ∀ v ∈ vs, lookupBind (vs.zip p) u = lookupBind (vs.zip p) v → u = v) := by
  have hlen : vs.length = p.length := hperm.length_eq.symm
  have hp_nd : p.Nodup := hperm.nodup_iff.mpr hnd
  have hval : ∀ (xs ys : List Nat), xs.Nodup → (hlen_xy : xs.length = ys.length) →
      ∀ (i : Nat) (hi : i < xs.length),
        lookupBind (xs.zip ys) (xs[i]'hi) = ys[i]'(by omega) := by
    intro xs
    induction xs with
    | nil => intro ys _ _ i hi; simp at hi
    | cons x xs ih =>
      intro ys hnd_x hlen_x i hi
      cases ys with
      | nil => simp at hlen_x
      | cons y ys =>
        rw [List.nodup_cons] at hnd_x
        cases i with
        | zero => simp [lookupBind]
        | succ k =>
          have hk : k < xs.length := by simp at hi; omega
          have hne : x ≠ xs[k]'hk := fun heq => hnd_x.1 (heq ▸ List.getElem_mem hk)
          simp only [List.zip_cons_cons, List.getElem_cons_succ, lookupBind, List.find?_cons,
                     beq_false_of_ne hne]
          exact ih ys hnd_x.2 (by simp at hlen_x; omega) k hk
  constructor
  · intro v hv
    rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
    rw [hval vs p hnd hlen i hi]
    exact hperm.subset (List.getElem_mem (by omega))
  · intro u hu v hv heq
    rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hv with ⟨j, hj, rfl⟩
    rw [hval vs p hnd hlen i hi, hval vs p hnd hlen j hj] at heq
    have hij : i = j := by
      have : ∀ {xs : List Nat}, xs.Nodup → ∀ {a b : Nat} (ha : a < xs.length) (hb : b < xs.length),
          xs[a]'ha = xs[b]'hb → a = b := by
        intro xs
        induction xs with
        | nil => intro _ _ _ ha; simp at ha
        | cons x xs ih =>
          intro hnd' a b ha hb hget
          rw [List.nodup_cons] at hnd'
          cases a with
          | zero =>
            cases b with
            | zero => rfl
            | succ b' =>
              have hb' : b' < xs.length := by simp at hb; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hget
              exact absurd (hget ▸ List.getElem_mem hb') hnd'.1
          | succ a' =>
            cases b with
            | zero =>
              have ha' : a' < xs.length := by simp at ha; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hget
              exact absurd (hget.symm ▸ List.getElem_mem ha') hnd'.1
            | succ b' =>
              have ha' : a' < xs.length := by simp at ha; omega
              have hb' : b' < xs.length := by simp at hb; omega
              simp only [List.getElem_cons_succ] at hget
              exact congrArg Nat.succ (ih hnd'.2 ha' hb' hget)
      exact this hp_nd (by omega) (by omega) heq
    subst hij; rfl

private theorem concreteStep_of_local_perm {r : Rule} (hd3 : IsD3Strict r)
    (keep A : State) (bind : Nat → Nat)
    (hinj : ∀ u ∈ ruleAllVars r, ∀ v ∈ ruleAllVars r, bind u = bind v → u = v)
    (p : List Nat) (hp : p ∈ listPerms (sideVars r.lhs))
    (hmatchA : sortState (r.lhs.map (mapEdge (lookupBind ((sideVars r.lhs).zip p)))) = sortState A) :
    ConcreteStep r (keep ++ A.map (mapEdge bind))
      (keep ++ (r.rhs.map (mapEdge (lookupBind ((sideVars r.lhs).zip p)))).map (mapEdge bind)) := by
  let vs := sideVars r.lhs
  let f := lookupBind (vs.zip p)
  have hvs_nd : vs.Nodup := dedupSorted_nodup _ (sortBy_sorted _)
  have ⟨hf_sub, hf_inj⟩ := lookupBind_zip_perm_props hvs_nd (perm_of_mem_listPerms vs p hp)
  have hall_eq : ∀ v, v ∈ ruleAllVars r ↔ v ∈ vs := by
    intro v
    rw [mem_ruleAllVars]
    constructor
    · rintro (hl | hr)
      · exact hl
      · by_cases hmem : v ∈ vs
        · exact hmem
        · exfalso
          have hfr : v ∈ ruleFreshVars r := (mem_ruleFreshVars r v).mpr ⟨hr, hmem⟩
          rw [hd3.2.2] at hfr; cases hfr
    · intro hl; exact Or.inl hl
  have hpermA : (r.lhs.map (mapEdge f)).Perm A :=
    multisetEq_perm ((sortState_eq_iff_multisetEq _ _).mp hmatchA)
  have hpermAb : ((r.lhs.map (mapEdge f)).map (mapEdge bind)).Perm (A.map (mapEdge bind)) :=
    hpermA.map (mapEdge bind)
  rcases perm_exists_index_bij hpermAb with ⟨σ, σinv, hσ1, _⟩
  let bind' := fun v => bind (f v)
  let used := (List.range r.lhs.length).map (fun k => keep.length + σ k)
  have hlenA : A.length = r.lhs.length := by simpa using hpermA.length_eq.symm
  have hlen_lhs_b : ((r.lhs.map (mapEdge f)).map (mapEdge bind)).length = r.lhs.length := by simp
  have hlen_Ab : (A.map (mapEdge bind)).length = r.lhs.length := by simp [hlenA]
  have hused_len : used.length = r.lhs.length := by simp [used]
  have hused_nd : used.Nodup := by
    have hnd_r : (List.range r.lhs.length).Nodup := List.nodup_range
    have hinj_s : ∀ a ∈ List.range r.lhs.length, ∀ b ∈ List.range r.lhs.length,
        keep.length + σ a = keep.length + σ b → a = b := by
      intro a ha b hb heq
      have hσeq : σ a = σ b := by omega
      have ha' : a < ((r.lhs.map (mapEdge f)).map (mapEdge bind)).length := by
        rw [hlen_lhs_b]; exact List.mem_range.mp ha
      have hb' : b < ((r.lhs.map (mapEdge f)).map (mapEdge bind)).length := by
        rw [hlen_lhs_b]; exact List.mem_range.mp hb
      have := congrArg σinv hσeq
      rw [(hσ1 a ha').2.1, (hσ1 b hb').2.1] at this
      exact this
    suffices ∀ xs : List Nat, xs.Nodup → (∀ a ∈ xs, a ∈ List.range r.lhs.length) →
        (xs.map (fun k => keep.length + σ k)).Nodup from
      this (List.range r.lhs.length) hnd_r (fun _ h => h)
    intro xs
    induction xs with
    | nil => intro _ _; exact List.nodup_nil
    | cons a as ih =>
      intro hnd' hsub'
      rw [List.nodup_cons] at hnd'
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd'.2 (fun b hb => hsub' b (List.mem_cons_of_mem a hb))⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨b, hb, hba⟩
      have heq := hinj_s b (hsub' b (List.mem_cons_of_mem a hb)) a (hsub' a List.mem_cons_self) hba
      subst heq; exact hnd'.1 hb
  have hused_bnd : ∀ i ∈ used, keep.length ≤ i ∧ i < (keep ++ A.map (mapEdge bind)).length := by
    intro i hi
    rw [List.mem_map] at hi
    rcases hi with ⟨k, hk, rfl⟩
    have hklt : k < ((r.lhs.map (mapEdge f)).map (mapEdge bind)).length := by
      rw [hlen_lhs_b]; exact List.mem_range.mp hk
    have hσlt := (hσ1 k hklt).1
    rw [List.length_append]
    omega
  have hused_match : ∀ (k idx : Nat) (pat : Edge), used[k]? = some idx → r.lhs[k]? = some pat →
      (keep ++ A.map (mapEdge bind))[idx]? = some (mapEdge bind' pat) := by
    intro k idx pat huidx hpat
    have hklt : k < r.lhs.length := by
      cases Nat.lt_or_ge k r.lhs.length with
      | inl h => exact h
      | inr h => rw [List.getElem?_eq_none h] at hpat; cases hpat
    have hk_used : used[k]? = some (keep.length + σ k) := by
      simp [used, hklt]
    rw [hk_used, Option.some.injEq] at huidx
    subst huidx
    have hklt' : k < ((r.lhs.map (mapEdge f)).map (mapEdge bind)).length := by rw [hlen_lhs_b]; exact hklt
    have hσlt := (hσ1 k hklt').1
    have hget_app : (keep ++ A.map (mapEdge bind))[keep.length + σ k]? = (A.map (mapEdge bind))[σ k]? := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _)]
      congr 1; omega
    rw [hget_app, (hσ1 k hklt').2.2]
    rw [List.getElem?_map, List.getElem?_map, hpat]
    rfl
  have hkeep_eq : removeIndices (keep ++ A.map (mapEdge bind)) used = keep :=
    removeIndices_append_all_suffix keep (A.map (mapEdge bind)) used
      (by rw [hused_len, hlen_Ab]) hused_nd hused_bnd
  refine ⟨used, bind', hused_len, hused_nd, fun i hi => (hused_bnd i hi).2, hused_match, ?_, ?_, ?_⟩
  · intro u hu v hv heq
    have hu' := (hall_eq u).mp hu
    have hv' := (hall_eq v).mp hv
    exact hf_inj u hu' v hv' (hinj (f u) ((hall_eq _).mpr (hf_sub u hu'))
      (f v) ((hall_eq _).mpr (hf_sub v hv')) heq)
  · intro v hv; rw [hd3.2.2] at hv; cases hv
  · rw [hkeep_eq]
    have hrhs_eq : r.rhs.map (mapEdge bind') = (r.rhs.map (mapEdge f)).map (mapEdge bind) := by
      rw [List.map_map]; rfl
    rw [hrhs_eq]
    exact multisetEq_refl _

theorem local_return_order2_sound (r : Rule) (h : checkLocalReturnOrder2 r = true) :
    ∀ s t, StepIso r s t → StepIso r t s := by
  unfold checkLocalReturnOrder2 at h
  simp only [Bool.and_eq_true, checkD3Strict_iff, List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨hd3, p, hp, hLR, hRL⟩
  intro s t ⟨t', ⟨used, bind, hlen, hnd, hlt, hmatch, hinj, _, hmeq⟩, hiso⟩
  let keep := removeIndices s used
  have hcs := concreteStep_of_local_perm hd3 keep r.rhs bind hinj p hp hLR
  have hret_iso : Iso (keep ++ (r.rhs.map (mapEdge (lookupBind ((sideVars r.lhs).zip p)))).map (mapEdge bind)) s := by
    have hpermRL : (r.rhs.map (mapEdge (lookupBind ((sideVars r.lhs).zip p)))).Perm r.lhs :=
      multisetEq_perm ((sortState_eq_iff_multisetEq _ _).mp hRL)
    have h1 : (keep ++ (r.rhs.map (mapEdge (lookupBind ((sideVars r.lhs).zip p)))).map (mapEdge bind)).Perm
              (keep ++ r.lhs.map (mapEdge bind)) :=
      (List.Perm.refl keep).append (hpermRL.map (mapEdge bind))
    exact iso_of_multisetEq (perm_multisetEq (h1.trans (concreteStep_lhs_split hlen hnd hlt hmatch)))
  have ht_iso : Iso (keep ++ r.rhs.map (mapEdge bind)) t := (iso_of_multisetEq hmeq).trans hiso
  exact stepIso_of_iso_left ht_iso ⟨_, hcs, hret_iso⟩

theorem local_return_order3_sound (r : Rule) (h : checkLocalReturnOrder3 r = true) :
    ∀ s t, StepIso r s t → MultiStepIso r 2 t s := by
  unfold checkLocalReturnOrder3 at h
  simp only [Bool.and_eq_true, checkD3Strict_iff, List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨hd3, p1, hp1, hLR1, p2, hp2, hLmid, hRL2⟩
  intro s t ⟨t', ⟨used, bind, hlen, hnd, hlt, hmatch, hinj, _, hmeq⟩, hiso⟩
  let keep := removeIndices s used
  let mid := r.rhs.map (mapEdge (lookupBind ((sideVars r.lhs).zip p1)))
  have hcs1 := concreteStep_of_local_perm hd3 keep r.rhs bind hinj p1 hp1 hLR1
  have hcs2 := concreteStep_of_local_perm hd3 keep mid bind hinj p2 hp2 hLmid
  have hret_iso : Iso (keep ++ (r.rhs.map (mapEdge (lookupBind ((sideVars r.lhs).zip p2)))).map (mapEdge bind)) s := by
    have hpermRL : (r.rhs.map (mapEdge (lookupBind ((sideVars r.lhs).zip p2)))).Perm r.lhs :=
      multisetEq_perm ((sortState_eq_iff_multisetEq _ _).mp hRL2)
    have h1 : (keep ++ (r.rhs.map (mapEdge (lookupBind ((sideVars r.lhs).zip p2)))).map (mapEdge bind)).Perm
              (keep ++ r.lhs.map (mapEdge bind)) :=
      (List.Perm.refl keep).append (hpermRL.map (mapEdge bind))
    exact iso_of_multisetEq (perm_multisetEq (h1.trans (concreteStep_lhs_split hlen hnd hlt hmatch)))
  have ht_iso : Iso (keep ++ r.rhs.map (mapEdge bind)) t := (iso_of_multisetEq hmeq).trans hiso
  have hs1 : StepIso r t (keep ++ mid.map (mapEdge bind)) :=
    stepIso_of_iso_left ht_iso ⟨_, hcs1, Iso.refl _⟩
  have hs2 : StepIso r (keep ++ mid.map (mapEdge bind)) s := ⟨_, hcs2, hret_iso⟩
  exact MultiStepIso.succ hs1 (MultiStepIso.succ hs2 (MultiStepIso.zero s s (Iso.refl s)))

/-- UNIVERSAL GLOBAL RIGIDITY THEOREM FOR FINITE-ORDER LOCAL RETURN RULES:
    If `checkLocalReturnOrder2Or3 r = true`, then across ALL finite directed multigraphs
    (every `(V, E)` tier without bound), ANY one-step collision `StepIso r s1 W ∧ StepIso r s2 W`
    implies `s1` and `s2` are mutually reachable in `k ∈ {2, 3}` steps — hence `r` can NEVER
    admit an independent collision at any scale. -/
theorem globally_no_independent_collision_of_local_return (r : Rule)
    (h : checkLocalReturnOrder2Or3 r = true) :
    ∀ s1 s2 W, StepIso r s1 W → StepIso r s2 W →
      (∃ k, 1 ≤ k ∧ k ≤ 3 ∧ MultiStepIso r k s1 s2 ∧ MultiStepIso r k s2 s1) ∧
      ¬ UnconditionallyIndependent r s1 s2 := by
  unfold checkLocalReturnOrder2Or3 at h
  simp only [Bool.or_eq_true] at h
  intro s1 s2 W hs1 hs2
  rcases h with h2 | h3
  · have hb1 := local_return_order2_sound r h2 s1 W hs1
    have hb2 := local_return_order2_sound r h2 s2 W hs2
    have h12 : MultiStepIso r 2 s1 s2 :=
      MultiStepIso.succ hs1 (MultiStepIso.succ hb2 (MultiStepIso.zero s2 s2 (Iso.refl s2)))
    have h21 : MultiStepIso r 2 s2 s1 :=
      MultiStepIso.succ hs2 (MultiStepIso.succ hb1 (MultiStepIso.zero s1 s1 (Iso.refl s1)))
    exact ⟨⟨2, by omega, by omega, h12, h21⟩, fun hind => (hind 2 (by omega)).1 h12⟩
  · have hb1 := local_return_order3_sound r h3 s1 W hs1
    have hb2 := local_return_order3_sound r h3 s2 W hs2
    have h12 : MultiStepIso r 3 s1 s2 := MultiStepIso.succ hs1 hb2
    have h21 : MultiStepIso r 3 s2 s1 := MultiStepIso.succ hs2 hb1
    exact ⟨⟨3, by omega, by omega, h12, h21⟩, fun hind => (hind 3 (by omega)).1 h12⟩

/-- All 25 `orbit|replay` holdout rules from `phase1/ia_holdouts_4_4.jsonl` (0-indexed). -/
def orbitReplayHoldouts25 : List (Nat × Rule) := [
  (10, { lhs := [(0, 0), (1, 2)], rhs := [(0, 0), (2, 1)] }),
  (12, { lhs := [(0, 0), (1, 2)], rhs := [(0, 2), (1, 1)] }),
  (13, { lhs := [(0, 0), (1, 2)], rhs := [(1, 0), (2, 2)] }),
  (16, { lhs := [(0, 0), (1, 0)], rhs := [(0, 1), (1, 1)] }),
  (18, { lhs := [(0, 0), (1, 2)], rhs := [(0, 1), (2, 2)] }),
  (19, { lhs := [(0, 1), (0, 1)], rhs := [(1, 0), (1, 0)] }),
  (20, { lhs := [(0, 0), (1, 2)], rhs := [(1, 1), (2, 0)] }),
  (25, { lhs := [(0, 0), (0, 1)], rhs := [(1, 0), (1, 1)] }),
  (28, { lhs := [(0, 1), (1, 1)], rhs := [(0, 0), (1, 0)] }),
  (31, { lhs := [(0, 1)],         rhs := [(1, 0)] }),
  (34, { lhs := [(0, 1), (1, 2)], rhs := [(0, 2), (2, 1)] }),
  (35, { lhs := [(0, 1), (1, 2)], rhs := [(0, 2), (1, 0)] }),
  (36, { lhs := [(0, 1), (1, 2)], rhs := [(1, 0), (2, 1)] }),
  (37, { lhs := [(0, 1), (1, 2)], rhs := [(1, 2), (2, 0)] }),
  (38, { lhs := [(0, 1), (2, 0)], rhs := [(0, 2), (1, 0)] }),
  (39, { lhs := [(0, 1), (1, 2)], rhs := [(0, 1), (2, 0)] }),
  (40, { lhs := [(0, 1), (2, 0)], rhs := [(0, 2), (2, 1)] }),
  (41, { lhs := [(0, 1), (2, 0)], rhs := [(1, 0), (2, 1)] }),
  (42, { lhs := [(0, 1), (2, 0)], rhs := [(1, 2), (2, 0)] }),
  (43, { lhs := [(0, 1), (2, 2)], rhs := [(1, 0), (2, 2)] }),
  (44, { lhs := [(0, 1), (2, 2)], rhs := [(0, 0), (1, 2)] }),
  (45, { lhs := [(0, 1), (2, 2)], rhs := [(1, 1), (2, 0)] }),
  (46, { lhs := [(0, 1), (2, 2)], rhs := [(0, 2), (1, 1)] }),
  (47, { lhs := [(0, 1), (2, 0)], rhs := [(0, 1), (1, 2)] }),
  (48, { lhs := [(0, 1), (2, 2)], rhs := [(0, 0), (2, 1)] })
]

theorem all_25_orbit_replay_holdouts_globally_no_independent_collision :
    orbitReplayHoldouts25.length = 25 ∧
    ∀ entry ∈ orbitReplayHoldouts25,
      IsSemanticD1 entry.2 ∧
      ∀ s1 s2 W, StepIso entry.2 s1 W → StepIso entry.2 s2 W →
        (∃ k, 1 ≤ k ∧ k ≤ 3 ∧ MultiStepIso entry.2 k s1 s2 ∧ MultiStepIso entry.2 k s2 s1) ∧
        ¬ UnconditionallyIndependent entry.2 s1 s2 := by
  refine ⟨rfl, ?_⟩
  have hall : (orbitReplayHoldouts25.all (fun e =>
      checkGloballySemanticD1 e.2 && checkLocalReturnOrder2Or3 e.2)) = true := by decide
  simp only [List.all_eq_true, Bool.and_eq_true] at hall
  intro entry hmem
  have ⟨hsem, hret⟩ := hall entry hmem
  exact ⟨checkGloballySemanticD1_sound entry.2 hsem,
         globally_no_independent_collision_of_local_return entry.2 hret⟩

/-! ### Part 2: Holdout `#49` (`{(0,1)} → {(0,1), (2,2)}`) Global Injectivity Across ALL States -/

def holdout49Rule : Rule := { lhs := [(0, 1)], rhs := [(0, 1), (2, 2)] }

def transpNat (u v x : Nat) : Nat :=
  if x == u then v else if x == v then u else x

theorem transpNat_isBij (u v : Nat) : IsBij (transpNat u v) (transpNat u v) := by
  have hinv : ∀ x, transpNat u v (transpNat u v x) = x := by
    intro x
    unfold transpNat
    by_cases hxu : x = u
    · subst hxu
      by_cases huv : x = v
      · subst huv; simp
      · simp [beq_false_of_ne (Ne.symm huv)]
    · by_cases hxv : x = v
      · subst hxv; simp [beq_false_of_ne hxu]
      · simp [beq_false_of_ne hxu, beq_false_of_ne hxv]
  exact ⟨hinv, hinv⟩

private theorem holdout49_concreteStep_shape {s t : State} (h : ConcreteStep holdout49Rule s t) :
    ∃ c, ¬ IsActive s c ∧ MultisetEq (s ++ [(c, c)]) t := by
  rcases h with ⟨used, bind, hlen, hnd, hlt, hmatch, _, hfresh, hmeq⟩
  have hsplit := concreteStep_lhs_split hlen hnd hlt hmatch
  have h2fresh : 2 ∈ ruleFreshVars holdout49Rule := by decide
  refine ⟨bind 2, hfresh 2 h2fresh, ?_⟩
  have hperm : (s ++ [(bind 2, bind 2)]).Perm
               (removeIndices s used ++ holdout49Rule.rhs.map (mapEdge bind)) := by
    have h1 : (s ++ [(bind 2, bind 2)]).Perm
              ((removeIndices s used ++ [(bind 0, bind 1)]) ++ [(bind 2, bind 2)]) :=
      hsplit.symm.append (List.Perm.refl _)
    simpa [holdout49Rule, mapEdge, List.append_assoc] using h1
  exact multisetEq_trans (perm_multisetEq hperm) hmeq

/-- UNIVERSAL GLOBAL INJECTIVITY THEOREM FOR HOLDOUT `#49`:
    For EVERY triple of finite directed multigraphs `s1, s2, W` (at ANY `(V, E)` tier),
    `StepIso holdout49Rule s1 W ∧ StepIso holdout49Rule s2 W → Iso s1 s2`. -/
theorem holdout_49_globally_injective :
    IsSemanticD1 holdout49Rule ∧
    ∀ s1 s2 W, StepIso holdout49Rule s1 W → StepIso holdout49Rule s2 W → Iso s1 s2 := by
  refine ⟨checkGloballySemanticD1_sound holdout49Rule (by decide), ?_⟩
  intro s1 s2 W ⟨t1, hcs1, hi1⟩ ⟨t2, hcs2, hi2⟩
  rcases holdout49_concreteStep_shape hcs1 with ⟨c1, hc1_not, hm1⟩
  rcases holdout49_concreteStep_shape hcs2 with ⟨c2, hc2_not, hm2⟩
  have hiso12 : Iso (s1 ++ [(c1, c1)]) (s2 ++ [(c2, c2)]) :=
    (iso_of_multisetEq hm1).trans (hi1.trans (hi2.symm.trans (iso_of_multisetEq (multisetEq_symm hm2))))
  rcases hiso12 with ⟨f, g, hbij, hmeq⟩
  let u := f c1
  have hmap_app : mapState f (s1 ++ [(c1, c1)]) = mapState f s1 ++ [(u, u)] := by
    unfold mapState; simp [mapEdge, u]
  rw [hmap_app] at hmeq
  by_cases huc : u = c2
  · rw [huc] at hmeq
    refine ⟨f, g, hbij, ?_⟩
    intro e
    have he := hmeq e
    simp only [List.count_append] at he
    omega
  · -- `u ≠ c2`: `u` is inactive in `mapState f s1`, so `(u, u)` is the unique edge touching `u` in `s2`!
    have hu_not_fs1 : ∀ e ∈ mapState f s1, e.1 ≠ u ∧ e.2 ≠ u := by
      intro e he
      simp only [mapState, List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩
      exact ⟨fun h1 => hc1_not ⟨e0, he0, Or.inl (hbij.injective h1)⟩,
             fun h2 => hc1_not ⟨e0, he0, Or.inr (hbij.injective h2)⟩⟩
    have hc2_not_s2 : ∀ e ∈ s2, e.1 ≠ c2 ∧ e.2 ≠ c2 := by
      intro e he
      exact ⟨fun h1 => hc2_not ⟨e, he, Or.inl h1⟩, fun h2 => hc2_not ⟨e, he, Or.inr h2⟩⟩
    have hs2_only_uu : ∀ e ∈ s2, (e.1 = u ∨ e.2 = u) → e = (u, u) := by
      intro e he htouch
      have he_lhs : e ∈ mapState f s1 ++ [(u, u)] :=
        (multisetEq_mem hmeq e).mpr (List.mem_append_left _ he)
      rw [List.mem_append] at he_lhs
      rcases he_lhs with hfs1 | huu
      · have hne := hu_not_fs1 e hfs1
        rcases htouch with h1 | h2
        · exact absurd h1 hne.1
        · exact absurd h2 hne.2
      · simp at huu; exact huu
    have hs2_cnt_uu : s2.count (u, u) = 1 := by
      have he := hmeq (u, u)
      have h0 : (mapState f s1).count (u, u) = 0 :=
        List.count_eq_zero.mpr (fun hm => (hu_not_fs1 (u, u) hm).1 rfl)
      have hne_pair : ((c2, c2) == (u, u)) = false :=
        beq_false_of_ne (fun h => huc (congrArg Prod.fst h).symm)
      simp only [List.count_append, h0, List.count_cons, List.count_nil, beq_self_eq_true,
                 hne_pair, Bool.false_eq_true, ↓reduceIte] at he
      omega
    -- Apply transposition `τ = transpNat u c2` to `mapState f s1`!
    let τ := transpNat u c2
    have hτbij : IsBij τ τ := transpNat_isBij u c2
    have hτu : τ u = c2 := by simp [τ, transpNat]
    have hτc2 : τ c2 = u := by simp [τ, transpNat, beq_false_of_ne (Ne.symm huc)]
    -- Show `MultisetEq (mapState τ s2 ++ [(u, u)]) (s2 ++ [(c2, c2)])`
    have hτs2_eq : MultisetEq (mapState τ s2 ++ [(u, u)]) (s2 ++ [(c2, c2)]) := by
      intro e
      rw [List.count_append, List.count_append, mapState_count hτbij s2 e]
      by_cases heu : e = (u, u)
      · subst heu
        have h1 : mapEdge τ (u, u) = (c2, c2) := by simp [mapEdge, hτu]
        have h2 : s2.count (c2, c2) = 0 :=
          List.count_eq_zero.mpr (fun hm => (hc2_not_s2 (c2, c2) hm).1 rfl)
        have hne_pair : ((c2, c2) == (u, u)) = false :=
          beq_false_of_ne (fun h => huc (congrArg Prod.fst h).symm)
        rw [h1, h2, hs2_cnt_uu]
        simp [List.count_cons, List.count_nil, hne_pair]
      · by_cases hec : e = (c2, c2)
        · subst hec
          have h1 : mapEdge τ (c2, c2) = (u, u) := by simp [mapEdge, hτc2]
          have h2 : s2.count (c2, c2) = 0 :=
            List.count_eq_zero.mpr (fun hm => (hc2_not_s2 (c2, c2) hm).1 rfl)
          have hne_pair : ((u, u) == (c2, c2)) = false :=
            beq_false_of_ne (fun h => huc (congrArg Prod.fst h))
          rw [h1, h2, hs2_cnt_uu]
          simp [List.count_cons, List.count_nil, hne_pair]
        · have hfix : s2.count (mapEdge τ e) = s2.count e := by
            by_cases htouch : e.1 = u ∨ e.2 = u ∨ e.1 = c2 ∨ e.2 = c2
            · -- Neither `e` nor `mapEdge τ e` can be in `s2`!
              have hnot1 : e ∉ s2 := by
                intro hm
                rcases htouch with h1 | h2 | h3 | h4
                · exact heu (hs2_only_uu e hm (Or.inl h1))
                · exact heu (hs2_only_uu e hm (Or.inr h2))
                · exact (hc2_not_s2 e hm).1 h3
                · exact (hc2_not_s2 e hm).2 h4
              have hnot2 : mapEdge τ e ∉ s2 := by
                intro hm
                have hτ_touch : (mapEdge τ e).1 = u ∨ (mapEdge τ e).2 = u ∨
                                (mapEdge τ e).1 = c2 ∨ (mapEdge τ e).2 = c2 := by
                  simp only [mapEdge]
                  rcases htouch with h1 | h2 | h3 | h4
                  · exact Or.inr (Or.inr (Or.inl (by rw [h1, hτu])))
                  · exact Or.inr (Or.inr (Or.inr (by rw [h2, hτu])))
                  · exact Or.inl (by rw [h3, hτc2])
                  · exact Or.inr (Or.inl (by rw [h4, hτc2]))
                rcases hτ_touch with h1 | h2 | h3 | h4
                · have hmeq_uu := hs2_only_uu (mapEdge τ e) hm (Or.inl h1)
                  have he_c2 : e = (c2, c2) := by
                    have h1' : τ (τ e.1) = τ u := congrArg τ (congrArg Prod.fst hmeq_uu)
                    have h2' : τ (τ e.2) = τ u := congrArg τ (congrArg Prod.snd hmeq_uu)
                    rw [hτbij.1, hτu] at h1' h2'
                    exact Prod.ext h1' h2'
                  exact hec he_c2
                · have hmeq_uu := hs2_only_uu (mapEdge τ e) hm (Or.inr h2)
                  have he_c2 : e = (c2, c2) := by
                    have h1' : τ (τ e.1) = τ u := congrArg τ (congrArg Prod.fst hmeq_uu)
                    have h2' : τ (τ e.2) = τ u := congrArg τ (congrArg Prod.snd hmeq_uu)
                    rw [hτbij.1, hτu] at h1' h2'
                    exact Prod.ext h1' h2'
                  exact hec he_c2
                · exact (hc2_not_s2 _ hm).1 h3
                · exact (hc2_not_s2 _ hm).2 h4
              rw [List.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]
            · have h1 : e.1 ≠ u := fun h => htouch (Or.inl h)
              have h2 : e.2 ≠ u := fun h => htouch (Or.inr (Or.inl h))
              have h3 : e.1 ≠ c2 := fun h => htouch (Or.inr (Or.inr (Or.inl h)))
              have h4 : e.2 ≠ c2 := fun h => htouch (Or.inr (Or.inr (Or.inr h)))
              have hmeq_e : mapEdge τ e = e := by
                rcases e with ⟨a, b⟩
                simp [mapEdge, τ, transpNat, beq_false_of_ne h1, beq_false_of_ne h2,
                      beq_false_of_ne h3, beq_false_of_ne h4]
              rw [hmeq_e]
          have hne1 : ((u, u) == e) = false := beq_false_of_ne (Ne.symm heu)
          have hne2 : ((c2, c2) == e) = false := beq_false_of_ne (Ne.symm hec)
          simp only [hfix, List.count_cons, List.count_nil, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
    have hτ_all := mapState_multisetEq hτbij hmeq
    have hτ_lhs : mapState τ (mapState f s1 ++ [(u, u)]) = mapState (fun x => τ (f x)) s1 ++ [(c2, c2)] := by
      unfold mapState; simp [List.map_append, List.map_map, mapEdge, hτu]
    have hτ_rhs : mapState τ (s2 ++ [(c2, c2)]) = mapState τ s2 ++ [(u, u)] := by
      unfold mapState; simp [List.map_append, mapEdge, hτc2]
    rw [hτ_lhs, hτ_rhs] at hτ_all
    have hcomb := multisetEq_trans hτ_all hτs2_eq
    refine ⟨fun x => τ (f x), fun y => g (τ y), hbij.comp hτbij, ?_⟩
    intro e
    have he := hcomb e
    simp only [List.count_append] at he
    omega

end DiscreteJacobian
