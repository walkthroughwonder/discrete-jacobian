/-
  DiscreteJacobian/Canonical.lean

  Zero-dependency Lean 4.36.0 proofs of:
    1. Pointwise-to-sorted lexicographic monotonicity (`sortState_mono`)
    2. Order compression of arbitrary bijections `f : ℕ → ℕ` onto `{0, ..., |V|-1}`
    3. Image-first Branch-and-Bound canonical lower-bound verifier (`bnbLexLe`)
       and its full soundness proof (`checkLexLeAllPerms_sound`, `checkIsCanonical_sound`)
    4. Finite partial-bijection extension (`exists_bij_extending`)
    5. Complete enumeration of all one-step concrete rewrite successors
       (`allConcreteSuccessors` + `stepIso_mem_allConcreteSuccessors`), enabling
       universal quantification over ALL one-step successors (`∀ t, StepIso r s t → ...`)

  Zero external dependencies (no Mathlib), zero `sorry`, zero custom axioms.
-/

import DiscreteJacobian.Semantics

namespace DiscreteJacobian

def lexLe (a b : State) : Bool := listLe a b

/-- A state `W` is canonical iff it is sorted and lexicographically ≤ every
    vertex relabeling of `W` under any total bijection `f : ℕ → ℕ`. -/
def IsCanonical (W : State) : Prop :=
  W = sortState W ∧ ∀ f g : Nat → Nat, IsBij f g → lexLe W (sortState (mapState f W)) = true

/-! ### 1. Pointwise-to-Sorted Monotonicity -/

inductive Forall2Le {α : Type} [DecidableEq α] [LinOrd α] : List α → List α → Prop where
  | nil : Forall2Le [] []
  | cons {x y : α} {xs ys : List α} :
      LinOrd.le x y = true → Forall2Le xs ys → Forall2Le (x :: xs) (y :: ys)

theorem forall2Le_listLe {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ {xs ys : List α}, Forall2Le xs ys → listLe xs ys = true
  | [], [], .nil => rfl
  | x :: xs, y :: ys, .cons hxy hrest => by
    unfold listLe
    by_cases heq : x = y
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact forall2Le_listLe hrest
    · have hneq : (x == y) = false := beq_false_of_ne heq
      simp only [hneq, Bool.false_eq_true, ↓reduceIte]
      exact hxy

theorem insertBy_mono_left {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ {a y : α} {xs ys : List α},
      LinOrd.le a y = true → IsSorted LinOrd.le (y :: ys) → Forall2Le xs ys →
      Forall2Le (insertBy LinOrd.le a xs) (y :: ys)
  | a, y, [], [], hay, _, .nil => .cons hay .nil
  | a, y, x' :: xs', y' :: ys', hay, ⟨hyy', hsort'⟩, .cons hx'y' hrest => by
    unfold insertBy
    cases hax' : LinOrd.le a x' with
    | true => exact .cons hay (.cons hx'y' hrest)
    | false =>
      have hx'a : LinOrd.le x' a = true := by
        rcases LinOrd.le_total a x' with h1 | h2
        · rw [hax'] at h1; cases h1
        · exact h2
      have hx'y : LinOrd.le x' y = true := LinOrd.le_trans x' a y hx'a hay
      have hay' : LinOrd.le a y' = true := LinOrd.le_trans a y y' hay hyy'
      exact .cons hx'y (insertBy_mono_left hay' hsort' hrest)

theorem insertBy_mono_right {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ {x b : α} {xs ys : List α},
      LinOrd.le x b = true → IsSorted LinOrd.le (x :: xs) → Forall2Le xs ys →
      Forall2Le (x :: xs) (insertBy LinOrd.le b ys)
  | x, b, [], [], hxb, _, .nil => .cons hxb .nil
  | x, b, x' :: xs', y' :: ys', hxb, ⟨hxx', hsort'⟩, .cons hx'y' hrest => by
    unfold insertBy
    cases hby' : LinOrd.le b y' with
    | true => exact .cons hxb (.cons hx'y' hrest)
    | false =>
      have hy'b : LinOrd.le y' b = true := by
        rcases LinOrd.le_total b y' with h1 | h2
        · rw [hby'] at h1; cases h1
        · exact h2
      have hxy' : LinOrd.le x y' = true := LinOrd.le_trans x x' y' hxx' hx'y'
      have hx'b : LinOrd.le x' b = true := LinOrd.le_trans x' y' b hx'y' hy'b
      exact .cons hxy' (insertBy_mono_right hx'b hsort' hrest)

theorem insertBy_mono {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ {a b : α} {xs ys : List α},
      LinOrd.le a b = true →
      IsSorted LinOrd.le xs → IsSorted LinOrd.le ys →
      Forall2Le xs ys →
      Forall2Le (insertBy LinOrd.le a xs) (insertBy LinOrd.le b ys)
  | a, b, [], [], hab, _, _, .nil => .cons hab .nil
  | a, b, x :: xs, y :: ys, hab, hsx, hsy, .cons hxy hrest => by
    unfold insertBy
    cases hax : LinOrd.le a x with
    | true =>
      cases hby : LinOrd.le b y with
      | true => exact .cons hab (.cons hxy hrest)
      | false =>
        have hyb : LinOrd.le y b = true := by
          rcases LinOrd.le_total b y with h1 | h2
          · rw [hby] at h1; cases h1
          · exact h2
        have hay : LinOrd.le a y = true := LinOrd.le_trans a x y hax hxy
        have hxb : LinOrd.le x b = true := LinOrd.le_trans x y b hxy hyb
        exact .cons hay (insertBy_mono_right hxb hsx hrest)
    | false =>
      have hxa : LinOrd.le x a = true := by
        rcases LinOrd.le_total a x with h1 | h2
        · rw [hax] at h1; cases h1
        · exact h2
      cases hby : LinOrd.le b y with
      | true =>
        have hxb : LinOrd.le x b = true := LinOrd.le_trans x a b hxa hab
        have hay : LinOrd.le a y = true := LinOrd.le_trans a b y hab hby
        exact .cons hxb (insertBy_mono_left hay hsy hrest)
      | false =>
        exact .cons hxy (insertBy_mono hab (isSorted_tail _ hsx) (isSorted_tail _ hsy) hrest)

theorem sortBy_mono {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ {xs ys : List α}, Forall2Le xs ys →
      Forall2Le (sortBy LinOrd.le xs) (sortBy LinOrd.le ys)
  | [], [], .nil => .nil
  | _ :: xs, _ :: ys, .cons hxy hrest =>
    insertBy_mono hxy (sortBy_sorted xs) (sortBy_sorted ys) (sortBy_mono hrest)

theorem forall2Le_map {α β : Type} [DecidableEq β] [LinOrd β] (f1 f2 : α → β) :
    ∀ (xs : List α), (∀ x ∈ xs, LinOrd.le (f1 x) (f2 x) = true) →
      Forall2Le (xs.map f1) (xs.map f2)
  | [], _ => .nil
  | x :: xs, h =>
    .cons (h x List.mem_cons_self) (forall2Le_map f1 f2 xs (fun z hz => h z (List.mem_cons_of_mem x hz)))

theorem sortState_mono (t : State) (f1 f2 : Edge → Edge)
    (h : ∀ e ∈ t, LinOrd.le (f1 e) (f2 e) = true) :
    lexLe (sortState (t.map f1)) (sortState (t.map f2)) = true :=
  forall2Le_listLe (sortBy_mono (forall2Le_map f1 f2 t h))

theorem edge_le_of_coord_le {a1 a2 b1 b2 : Nat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    LinOrd.le (a1, a2) (b1, b2) = true := by
  show pairLe (a1, a2) (b1, b2) = true
  unfold pairLe
  by_cases heq : a1 = b1
  · subst heq; simp [LinOrd.le, h2]
  · have hneq : (a1 == b1) = false := beq_false_of_ne heq
    simp [hneq, LinOrd.le, h1]

/-! ### 2. Strictly Increasing Nat Lists & Order Compression -/

def IsStrictInc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => x < y ∧ IsStrictInc (y :: ys)

theorem dedupSorted_isStrictInc :
    ∀ xs : List Nat, IsSorted LinOrd.le xs → IsStrictInc (dedupSorted xs)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: bs, h => by
    unfold dedupSorted
    by_cases heq : a = b
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact dedupSorted_isStrictInc (a :: bs) (isSorted_tail _ h)
    · have hneq : (a == b) = false := beq_false_of_ne heq
      simp only [hneq, Bool.false_eq_true, ↓reduceIte]
      have hlt_all := dedupSorted_strict_lt (a :: b :: bs) h a (dedupSorted (b :: bs))
        (by simp [dedupSorted, hneq])
      have hrest := dedupSorted_isStrictInc (b :: bs) (isSorted_tail _ h)
      cases hd : dedupSorted (b :: bs) with
      | nil => trivial
      | cons c cs =>
        rw [hd] at hlt_all hrest
        exact ⟨hlt_all c List.mem_cons_self, hrest⟩

theorem isStrictInc_add_le :
    ∀ (x : Nat) (xs : List Nat), IsStrictInc (x :: xs) →
      ∀ (i : Nat) (hi : i < (x :: xs).length), x + i ≤ (x :: xs)[i]'hi
  | x, [], _, 0, _ => Nat.le_refl x
  | _, [], _, i + 1, hi => by simp at hi
  | x, _ :: _, _, 0, _ => Nat.le_refl x
  | x, y :: ys, ⟨hxy, hrest⟩, i + 1, hi => by
    have hi' : i < (y :: ys).length := by simp at hi ⊢; omega
    have ih := isStrictInc_add_le y ys hrest i hi'
    show x + (i + 1) ≤ (y :: ys)[i]'hi'
    omega

theorem isStrictInc_index_le :
    ∀ (xs : List Nat), IsStrictInc xs → ∀ (i : Nat) (hi : i < xs.length), i ≤ xs[i]'hi
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, h, i, hi => by
    have := isStrictInc_add_le x xs h i hi
    omega

def rankOf (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else 1 + rankOf x ys

theorem rankOf_lt_length {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → rankOf x xs < xs.length
  | [], h => nomatch h
  | y :: ys, h => by
    unfold rankOf
    by_cases heq : x = y
    · subst heq; simp
    · have hneq : (x == y) = false := beq_false_of_ne heq
      simp only [hneq, Bool.false_eq_true, ↓reduceIte]
      have hmem : x ∈ ys := by
        simp only [List.mem_cons] at h
        exact h.resolve_left heq
      have ih := rankOf_lt_length hmem
      simp; omega

theorem getElem_rankOf {x : Nat} :
    ∀ {xs : List Nat} (h : x ∈ xs), xs[rankOf x xs]'(rankOf_lt_length h) = x
  | [], h => nomatch h
  | y :: ys, h => by
    by_cases heq : x = y
    · subst heq; simp [rankOf]
    · have hneq : (x == y) = false := beq_false_of_ne heq
      have hmem : x ∈ ys := by
        simp only [List.mem_cons] at h
        exact h.resolve_left heq
      have hr : rankOf x (y :: ys) = 1 + rankOf x ys := by simp [rankOf, hneq]
      have ih := getElem_rankOf hmem
      simpa [hr, Nat.add_comm] using ih

theorem rankOf_getElem_nodup :
    ∀ {xs : List Nat}, xs.Nodup → ∀ (i : Nat) (hi : i < xs.length), rankOf (xs[i]'hi) xs = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | y :: ys, hnd, 0, _ => by simp [rankOf]
  | y :: ys, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hi' : i < ys.length := by simp at hi; omega
    have hmem : ys[i]'hi' ∈ ys := List.getElem_mem hi'
    have hne : ys[i]'hi' ≠ y := fun heq => hnd.1 (heq ▸ hmem)
    have hneb : (ys[i]'hi' == y) = false := beq_false_of_ne hne
    show (if (ys[i]'hi' == y) = true then 0 else 1 + rankOf (ys[i]'hi') ys) = i + 1
    simp only [hneb, Bool.false_eq_true, ↓reduceIte]
    rw [rankOf_getElem_nodup hnd.2 i hi']
    omega

theorem dedupSorted_eq_of_nodup :
    ∀ (xs : List Nat), IsSorted LinOrd.le xs → xs.Nodup → dedupSorted xs = xs
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: bs, hsort, hnd => by
    rw [List.nodup_cons] at hnd
    have hne : a ≠ b := fun heq => hnd.1 (by simp [heq])
    have hneb : (a == b) = false := beq_false_of_ne hne
    unfold dedupSorted
    simp only [hneb, Bool.false_eq_true, ↓reduceIte]
    rw [dedupSorted_eq_of_nodup (b :: bs) (isSorted_tail _ hsort) hnd.2]

theorem sortNat_nodup {xs : List Nat} (hnd : xs.Nodup) : (sortNat xs).Nodup := by
  have hp : (sortNat xs).Perm xs := by
    apply List.perm_iff_count.mpr
    intro z; exact sortBy_count LinOrd.le xs z
  exact hp.nodup_iff.mpr hnd

theorem compress_exists (t : State) {f g : Nat → Nat} (hb : IsBij f g) :
    ∃ f' : Nat → Nat,
      (∀ v ∈ activeVerts t, f' v < (activeVerts t).length) ∧
      (∀ u ∈ activeVerts t, ∀ v ∈ activeVerts t, f' u = f' v → u = v) ∧
      (∀ k, k < (activeVerts t).length → ∃ v ∈ activeVerts t, f' v = k) ∧
      lexLe (sortState (mapState f' t)) (sortState (mapState f t)) = true := by
  let vs := activeVerts t
  let imgs := sortNat (vs.map f)
  have hvs_nd : vs.Nodup := activeVerts_nodup t
  have hmap_nd : (vs.map f).Nodup := nodup_map_of_injective (fun _ _ h => hb.injective h) vs hvs_nd
  have himgs_nd : imgs.Nodup := sortNat_nodup hmap_nd
  have himgs_sorted : IsSorted LinOrd.le imgs := sortBy_sorted _
  have himgs_strict : IsStrictInc imgs := by
    have heq := dedupSorted_eq_of_nodup imgs himgs_sorted himgs_nd
    rw [← heq]
    exact dedupSorted_isStrictInc imgs himgs_sorted
  have himgs_len : imgs.length = vs.length := by
    unfold imgs sortNat
    rw [sortBy_length, List.length_map]
  let f' : Nat → Nat := fun v => rankOf (f v) imgs
  refine ⟨f', ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hmem : f v ∈ imgs := (mem_sortBy _ _ _).mpr (List.mem_map_of_mem hv)
    have hlt := rankOf_lt_length hmem
    show rankOf (f v) imgs < vs.length
    omega
  · intro u hu v hv heq
    have hmu : f u ∈ imgs := (mem_sortBy _ _ _).mpr (List.mem_map_of_mem hu)
    have hmv : f v ∈ imgs := (mem_sortBy _ _ _).mpr (List.mem_map_of_mem hv)
    have hgu := getElem_rankOf hmu
    have hgv := getElem_rankOf hmv
    have hfu_eq_fv : f u = f v := by
      calc f u = imgs[rankOf (f u) imgs]'(rankOf_lt_length hmu) := hgu.symm
           _ = imgs[rankOf (f v) imgs]'(rankOf_lt_length hmv) := by simp only [f'] at heq; simp [heq]
           _ = f v := hgv
    exact hb.injective hfu_eq_fv
  · intro k hk
    have hk' : k < imgs.length := by
      have : k < vs.length := hk
      omega
    have hmem : imgs[k]'hk' ∈ vs.map f := (mem_sortBy _ _ _).mp (List.getElem_mem hk')
    rw [List.mem_map] at hmem
    rcases hmem with ⟨v, hv, hfv⟩
    refine ⟨v, hv, ?_⟩
    show rankOf (f v) imgs = k
    rw [hfv]
    exact rankOf_getElem_nodup himgs_nd k hk'
  · apply sortState_mono t (mapEdge f') (mapEdge f)
    intro e he
    have hv1 : e.1 ∈ vs := (mem_activeVerts t e.1).mpr ⟨e, he, Or.inl rfl⟩
    have hv2 : e.2 ∈ vs := (mem_activeVerts t e.2).mpr ⟨e, he, Or.inr rfl⟩
    have hm1 : f e.1 ∈ imgs := (mem_sortBy _ _ _).mpr (List.mem_map_of_mem hv1)
    have hm2 : f e.2 ∈ imgs := (mem_sortBy _ _ _).mpr (List.mem_map_of_mem hv2)
    have hle1 : f' e.1 ≤ f e.1 := by
      have hidx := isStrictInc_index_le imgs himgs_strict (rankOf (f e.1) imgs) (rankOf_lt_length hm1)
      rw [getElem_rankOf hm1] at hidx
      exact hidx
    have hle2 : f' e.2 ≤ f e.2 := by
      have hidx := isStrictInc_index_le imgs himgs_strict (rankOf (f e.2) imgs) (rankOf_lt_length hm2)
      rw [getElem_rankOf hm2] at hidx
      exact hidx
    exact edge_le_of_coord_le hle1 hle2

/-! ### 3. Image-First Branch-and-Bound Canonicality / Lower-Bound Verifier -/

def lookupOr (pm : List (Nat × Nat)) (v : Nat) (default : Nat) : Nat :=
  match pm.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => default

def lbEdge (pm : List (Nat × Nat)) (img : Nat) (e : Edge) : Edge :=
  (lookupOr pm e.1 img, lookupOr pm e.2 img)

theorem lookupOr_le_of_agree (pm : List (Nat × Nat)) (rem : List Nat) (img : Nat) (f' : Nat → Nat)
    (hpm : ∀ p ∈ pm, f' p.1 = p.2)
    (hrem : ∀ v ∈ rem, img ≤ f' v)
    (v : Nat) (hcov : v ∈ pm.map Prod.fst ∨ v ∈ rem) :
    lookupOr pm v img ≤ f' v := by
  unfold lookupOr
  cases hfind : pm.find? (fun p => p.1 == v) with
  | some p =>
    have hp_mem : p ∈ pm := List.mem_of_find?_eq_some hfind
    have hp_eq := List.find?_some hfind
    simp only [beq_iff_eq] at hp_eq
    have hf := hpm p hp_mem
    rw [hp_eq] at hf
    rw [hf]
    exact Nat.le_refl _
  | none =>
    rcases hcov with hInPm | hInRem
    · rw [List.mem_map] at hInPm
      rcases hInPm with ⟨p, hp, rfl⟩
      have hcontra := List.find?_eq_none.mp hfind p hp
      simp at hcontra
    · exact hrem v hInRem

theorem erase_length_lt {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    (xs.erase x).length < xs.length := by
  rw [List.length_erase_of_mem h]
  have hpos : 0 < xs.length := List.length_pos_of_mem h
  omega

def bnbLexLe : Nat → State → State → Nat → List (Nat × Nat) → List Nat → Bool
  | 0, W, t, img, pm, _ => lexLe W (sortState (t.map (lbEdge pm img)))
  | fuel + 1, W, t, img, pm, rem =>
    if lexLe W (sortState (t.map (lbEdge pm img))) then true
    else
      match rem with
      | [] => false
      | _ :: _ =>
        rem.all (fun v => bnbLexLe fuel W t (img + 1) ((v, img) :: pm) (rem.erase v))

theorem bnbLexLe_sound_aux (W t : State) (f' : Nat → Nat) :
    ∀ (fuel : Nat) (rem : List Nat) (img : Nat) (pm : List (Nat × Nat)),
      rem.Nodup →
      (∀ v ∈ activeVerts t, v ∈ pm.map Prod.fst ∨ v ∈ rem) →
      (∀ p ∈ pm, f' p.1 = p.2) →
      (∀ v ∈ rem, img ≤ f' v) →
      (∀ k, img ≤ k → k < img + rem.length → ∃ v ∈ rem, f' v = k) →
      (∀ u ∈ rem, ∀ v ∈ rem, f' u = f' v → u = v) →
      bnbLexLe fuel W t img pm rem = true →
      lexLe W (sortState (mapState f' t)) = true
  | 0, rem, img, pm, _, hcov, hpm, hrem, _, _, hbnb => by
    unfold bnbLexLe at hbnb
    have hmono : lexLe (sortState (t.map (lbEdge pm img))) (sortState (mapState f' t)) = true := by
      apply sortState_mono t (lbEdge pm img) (mapEdge f')
      intro e he
      have hv1 := hcov e.1 ((mem_activeVerts t e.1).mpr ⟨e, he, Or.inl rfl⟩)
      have hv2 := hcov e.2 ((mem_activeVerts t e.2).mpr ⟨e, he, Or.inr rfl⟩)
      exact edge_le_of_coord_le
        (lookupOr_le_of_agree pm rem img f' hpm hrem e.1 hv1)
        (lookupOr_le_of_agree pm rem img f' hpm hrem e.2 hv2)
    exact listLe_trans _ _ _ hbnb hmono
  | fuel + 1, rem, img, pm, hnd, hcov, hpm, hrem, hsurj, hinj, hbnb => by
    unfold bnbLexLe at hbnb
    cases hprune : lexLe W (sortState (t.map (lbEdge pm img))) with
    | true =>
      have hmono : lexLe (sortState (t.map (lbEdge pm img))) (sortState (mapState f' t)) = true := by
        apply sortState_mono t (lbEdge pm img) (mapEdge f')
        intro e he
        have hv1 := hcov e.1 ((mem_activeVerts t e.1).mpr ⟨e, he, Or.inl rfl⟩)
        have hv2 := hcov e.2 ((mem_activeVerts t e.2).mpr ⟨e, he, Or.inr rfl⟩)
        exact edge_le_of_coord_le
          (lookupOr_le_of_agree pm rem img f' hpm hrem e.1 hv1)
          (lookupOr_le_of_agree pm rem img f' hpm hrem e.2 hv2)
      exact listLe_trans _ _ _ hprune hmono
    | false =>
      simp only [hprune, Bool.false_eq_true, ↓reduceIte] at hbnb
      cases rem with
      | nil => cases hbnb
      | cons a as =>
        simp only [List.all_eq_true] at hbnb
        have hlen_pos : 0 < (a :: as).length := Nat.zero_lt_succ _
        rcases hsurj img (Nat.le_refl img) (by omega) with ⟨v0, hv0_mem, hv0_img⟩
        have hrec : bnbLexLe fuel W t (img + 1) ((v0, img) :: pm) ((a :: as).erase v0) = true :=
          hbnb v0 hv0_mem
        have herase_len : ((a :: as).erase v0).length + 1 = (a :: as).length := by
          rw [List.length_erase_of_mem hv0_mem]; omega
        apply bnbLexLe_sound_aux W t f' fuel ((a :: as).erase v0) (img + 1) ((v0, img) :: pm)
          (hnd.erase v0)
        · intro v hv
          rcases hcov v hv with hInPm | hInRem
          · exact Or.inl (List.mem_cons_of_mem v0 hInPm)
          · by_cases hvv0 : v = v0
            · subst hvv0; exact Or.inl List.mem_cons_self
            · exact Or.inr ((List.mem_erase_of_ne hvv0).mpr hInRem)
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hv0_img
          · exact hpm p hp'
        · intro v hv
          have hv_rem : v ∈ a :: as := List.mem_of_mem_erase hv
          have hv_ne : v ≠ v0 := fun heq => by
            subst heq
            exact (List.Nodup.not_mem_erase hnd) hv
          have hge := hrem v hv_rem
          have hfv_ne : f' v ≠ img := fun hEq =>
            hv_ne (hinj v hv_rem v0 hv0_mem (hEq.trans hv0_img.symm))
          omega
        · intro m hm1 hm2
          have hm_lt : m < img + (a :: as).length := by omega
          rcases hsurj m (by omega) hm_lt with ⟨u, hu_rem, hfu⟩
          have hu_ne : u ≠ v0 := fun heq => by subst heq; omega
          exact ⟨u, (List.mem_erase_of_ne hu_ne).mpr hu_rem, hfu⟩
        · intro u hu v hv heq
          exact hinj u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv) heq
        · exact hrec

/-- Main Branch-and-Bound Soundness Theorem:
    If `bnbLexLe (activeVerts t).length W t 0 [] (activeVerts t) = true`,
    then `W ≤_lex sortState (mapState f t)` for EVERY total bijection `f : ℕ → ℕ`. -/
theorem checkLexLeAllPerms_sound (W t : State)
    (h : bnbLexLe (activeVerts t).length W t 0 [] (activeVerts t) = true) :
    ∀ f g : Nat → Nat, IsBij f g → lexLe W (sortState (mapState f t)) = true := by
  intro f g hb
  rcases compress_exists t hb with ⟨f', _, hinj, hsurj, hcomp⟩
  have hbnb : lexLe W (sortState (mapState f' t)) = true := by
    apply bnbLexLe_sound_aux W t f' (activeVerts t).length (activeVerts t) 0 [] (activeVerts_nodup t)
    · intro v hv; exact Or.inr hv
    · intro p hp; cases hp
    · intro _ _; exact Nat.zero_le _
    · intro k _ hk; exact hsurj k (by omega)
    · exact hinj
    · exact h
  exact listLe_trans _ _ _ hbnb hcomp

def checkIsCanonical (W : State) : Bool :=
  (W == sortState W) && bnbLexLe (activeVerts W).length W W 0 [] (activeVerts W)

theorem checkIsCanonical_sound (W : State) (h : checkIsCanonical W = true) :
    IsCanonical W := by
  unfold checkIsCanonical at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, checkLexLeAllPerms_sound W W h.2⟩

/-! ### 4. Finite Partial-Bijection Extension (`exists_bij_extending`) -/

def swapNat (a b x : Nat) : Nat :=
  if x == a then b else if x == b then a else x

theorem swapNat_invol (a b x : Nat) : swapNat a b (swapNat a b x) = x := by
  unfold swapNat
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : x = b
    · subst hab; simp
    · simp [beq_false_of_ne (Ne.symm hab)]
  · by_cases hxb : x = b
    · subst hxb; simp [beq_false_of_ne hxa]
    · simp [beq_false_of_ne hxa, beq_false_of_ne hxb]

theorem swapNat_isBij (a b : Nat) : IsBij (swapNat a b) (swapNat a b) :=
  ⟨swapNat_invol a b, swapNat_invol a b⟩

theorem swapNat_left (a b : Nat) : swapNat a b a = b := by simp [swapNat]
theorem swapNat_right (a b : Nat) : swapNat a b b = a := by
  unfold swapNat; by_cases h : b = a
  · subst h; simp
  · simp [beq_false_of_ne h]

theorem swapNat_ne {a b x : Nat} (h1 : x ≠ a) (h2 : x ≠ b) : swapNat a b x = x := by
  simp [swapNat, beq_false_of_ne h1, beq_false_of_ne h2]

theorem exists_bij_extending :
    ∀ (xs ys : List Nat), xs.Nodup → ys.Nodup → (hlen : xs.length = ys.length) →
      ∃ f g : Nat → Nat, IsBij f g ∧ ∀ (i : Nat) (hi : i < xs.length),
        f (xs[i]'hi) = ys[i]'(hlen ▸ hi)
  | [], [], _, _, _ =>
    ⟨id, id, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen
  | x :: xs, y :: ys, hnx, hny, hlen => by
    rw [List.nodup_cons] at hnx hny
    have hlen' : xs.length = ys.length := by simp at hlen; omega
    -- First apply `swapNat x y` to `x :: xs`: maps `x ↦ y`, maps `xs` to `xs' = xs.map (swapNat x y)`
    -- Notice `y ∉ xs'` (since `x ∉ xs` and `swapNat x y` is a bijection sending `x ↦ y`)!
    let xs' := xs.map (swapNat x y)
    have hnx' : xs'.Nodup :=
      nodup_map_of_injective (fun _ _ h => (swapNat_isBij x y).injective h) xs hnx.2
    have hlen'' : xs'.length = ys.length := by simp [xs', hlen']
    have hy_not_xs' : y ∉ xs' := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨z, hz, hsz⟩
      have hzx : z = x := (swapNat_isBij x y).injective (hsz.trans (swapNat_left x y).symm)
      subst hzx
      exact hnx.1 hz
    -- Now inductively find bijection `(f1, g1)` sending `xs'` to `ys`, AND keeping `y` fixed?
    -- Better: swap `xs` directly AFTER inductive step on `(xs, ys.map (swapNat x y))`? Wait:
    -- even cleaner: if `f1` maps `xs'` to `ys` and `y ∉ xs'`, `y ∉ ys`, we can fix `y`!
    -- Let's prove the slightly stronger lemma with `avoid`: any bijection `(f1, g1)` sending `xs'` to `ys`
    -- can be adjusted by composing on the left with `swapNat y (f1 y)`!
    -- Since `y ∉ xs'` and `f1` is a bijection, `f1 y ∉ ys`! So `swapNat y (f1 y)` fixes EVERY element of `ys`,
    -- and maps `f1 y ↦ y`!
    rcases exists_bij_extending xs' ys hnx' hny.2 hlen'' with ⟨f1, g1, hb1, hmap1⟩
    let s1 := swapNat x y
    let s2 := swapNat y (f1 y)
    let f := fun z => s2 (f1 (s1 z))
    let g := fun z => s1 (g1 (s2 z))
    have hb : IsBij f g := ((swapNat_isBij x y).comp hb1).comp (swapNat_isBij y (f1 y))
    have hfy_not_ys : f1 y ∉ ys := by
      intro hmem
      rcases List.getElem_of_mem hmem with ⟨j, hj, hgy⟩
      have hj' : j < xs'.length := by omega
      have hmapj := hmap1 j hj'
      have heq : f1 (xs'[j]'hj') = f1 y := hmapj.trans hgy
      have hxy' : xs'[j]'hj' = y := hb1.injective heq
      exact hy_not_xs' (hxy' ▸ List.getElem_mem hj')
    refine ⟨f, g, hb, ?_⟩
    intro i hi
    cases i with
    | zero =>
      show s2 (f1 (s1 x)) = y
      rw [show s1 x = y from swapNat_left x y]
      exact swapNat_right y (f1 y)
    | succ j =>
      have hj : j < xs.length := by simp at hi; omega
      have hj' : j < xs'.length := by simp [xs', hj]
      have hjy : j < ys.length := by omega
      show s2 (f1 (s1 (xs[j]'hj))) = ys[j]'hjy
      have hxs'j : xs'[j]'hj' = s1 (xs[j]'hj) := by simp [xs', s1]
      rw [← hxs'j, hmap1 j hj']
      have hy_mem : ys[j]'hjy ∈ ys := List.getElem_mem hjy
      have hne1 : ys[j]'hjy ≠ y := fun h => hny.1 (h ▸ hy_mem)
      have hne2 : ys[j]'hjy ≠ f1 y := fun h => hfy_not_ys (h ▸ hy_mem)
      exact swapNat_ne hne1 hne2

/-! ### 5. Complete One-Step Match Enumeration (`allConcreteSuccessors`) -/

def maxVert (s : State) : Nat :=
  s.foldl (fun acc e => max acc (max e.1 e.2)) 0

theorem le_maxVert_of_active {s : State} {v : Nat} (h : IsActive s v) : v ≤ maxVert s := by
  rcases h with ⟨e, he, hv⟩
  suffices ∀ (xs : State) (acc : Nat), e ∈ xs → max e.1 e.2 ≤ xs.foldl (fun a x => max a (max x.1 x.2)) acc by
    have hle := this s 0 he
    unfold maxVert
    rcases hv with rfl | rfl <;> omega
  intro xs
  induction xs with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    intro acc hm
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · -- show `max e.1 e.2 ≤ foldl ... (max acc (max e.1 e.2)) xs`
      suffices ∀ (ys : State) (b : Nat), b ≤ ys.foldl (fun a y => max a (max y.1 y.2)) b by
        exact Nat.le_trans (Nat.le_max_right acc _) (this xs _)
      intro ys
      induction ys with
      | nil => intro b; exact Nat.le_refl b
      | cons y ys ihy =>
        intro b
        simp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_left b _) (ihy _)
    · exact ih _ hm'

def extendBind (bind : List (Nat × Nat)) (pat edge : Edge) : Option (List (Nat × Nat)) :=
  let step (b : List (Nat × Nat)) (pv sv : Nat) : Option (List (Nat × Nat)) :=
    match b.find? (fun p => p.1 == pv) with
    | some (_, v) => if v == sv then some b else none
    | none =>
      if b.any (fun p => p.2 == sv) then none
      else some ((pv, sv) :: b)
  match step bind pat.1 edge.1 with
  | none => none
  | some b1 => step b1 pat.2 edge.2

def enumMatchesAux (s : State) : List Edge → List Nat → List (Nat × Nat) → List (List Nat × List (Nat × Nat))
  | [], usedRev, bind => [(usedRev.reverse, bind)]
  | pat :: pats, usedRev, bind =>
    (s.zipIdx).flatMap (fun (e, idx) =>
      if usedRev.contains idx then []
      else
        match extendBind bind pat e with
        | none => []
        | some bind' => enumMatchesAux s pats (idx :: usedRev) bind')

def buildCanonicalResult (r : Rule) (s : State) (used : List Nat) (lhsBind : List (Nat × Nat)) : State :=
  let freshBase := maxVert s + 1
  let freshPairs := (ruleFreshVars r).zipIdx.map (fun (v, i) => (v, freshBase + i))
  let fullBind := lhsBind ++ freshPairs
  removeIndices s used ++ r.rhs.map (mapEdge (lookupBind fullBind))

/-- Complete computable list of one-step concrete successors of `s` under rule `r`
    (one canonical fresh-vertex assignment per distinct `(used, lhsBind)` match). -/
def allConcreteSuccessors (r : Rule) (s : State) : List State :=
  (enumMatchesAux s r.lhs [] []).map (fun (used, lhsBind) =>
    buildCanonicalResult r s used lhsBind)

-- Helper: `bindTbl` agrees with `bind` on all stored pairs and is injective
def BindAgrees (bind : Nat → Nat) (tbl : List (Nat × Nat)) : Prop :=
  (∀ p ∈ tbl, bind p.1 = p.2) ∧
  (∀ p ∈ tbl, ∀ q ∈ tbl, p.2 = q.2 → p.1 = q.1)

theorem extendBind_complete {bind : Nat → Nat} {tbl : List (Nat × Nat)}
    {pat edge : Edge} {dom : List Nat}
    (hag : BindAgrees bind tbl)
    (hdom_tbl : ∀ p ∈ tbl, p.1 ∈ dom)
    (hpat1 : pat.1 ∈ dom) (hpat2 : pat.2 ∈ dom)
    (hinj : ∀ u ∈ dom, ∀ v ∈ dom, bind u = bind v → u = v)
    (hmatch : edge = mapEdge bind pat) :
    ∃ tbl', extendBind tbl pat edge = some tbl' ∧
      BindAgrees bind tbl' ∧
      (∀ p ∈ tbl', p.1 ∈ dom) ∧
      (∀ p ∈ tbl, p ∈ tbl') ∧
      (pat.1, edge.1) ∈ tbl' ∧ (pat.2, edge.2) ∈ tbl' := by
  have step_ok : ∀ (b : List (Nat × Nat)) (pv sv : Nat),
      BindAgrees bind b → (∀ p ∈ b, p.1 ∈ dom) → pv ∈ dom → sv = bind pv →
      ∃ b', (match b.find? (fun p => p.1 == pv) with
             | some (_, v) => if v == sv then some b else none
             | none => if b.any (fun p => p.2 == sv) then none else some ((pv, sv) :: b)) = some b' ∧
            BindAgrees bind b' ∧ (∀ p ∈ b', p.1 ∈ dom) ∧
            (∀ p ∈ b, p ∈ b') ∧ (pv, sv) ∈ b' := by
    intro b pv sv hbag hbdom hpv hsv
    cases hfind : b.find? (fun p => p.1 == pv) with
    | some p =>
      rcases p with ⟨pv', v⟩
      have hpmem : (pv', v) ∈ b := List.mem_of_find?_eq_some hfind
      have hpeq : pv' = pv := by simpa using List.find?_some hfind
      subst hpeq
      have hbv : bind pv' = v := hbag.1 (pv', v) hpmem
      have hveq : v = sv := hbv.symm.trans hsv.symm
      subst hveq
      exact ⟨b, by simp, hbag, hbdom, fun _ h => h, hpmem⟩
    | none =>
      have hany : b.any (fun p => p.2 == sv) = false := by
        cases ha : b.any (fun p => p.2 == sv) with
        | false => rfl
        | true =>
          exfalso
          rw [List.any_eq_true] at ha
          rcases ha with ⟨p, hpmem, hp2⟩
          simp only [beq_iff_eq] at hp2
          have hbp : bind p.1 = bind pv := (hbag.1 p hpmem).trans (hp2.trans hsv)
          have hpeq : p.1 = pv := hinj p.1 (hbdom p hpmem) pv hpv hbp
          have hcontra := List.find?_eq_none.mp hfind p hpmem
          simp [hpeq] at hcontra
      refine ⟨(pv, sv) :: b, by simp [hany], ?_, ?_, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self⟩
      · constructor
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hsv.symm
          · exact hbag.1 p hp'
        · intro p hp q hq hpq
          simp only [List.mem_cons] at hp hq
          rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
          · rfl
          · exact hinj pv hpv q.1 (hbdom q hq') (hsv.symm.trans (hpq.trans (hbag.1 q hq').symm))
          · exact hinj p.1 (hbdom p hp') pv hpv ((hbag.1 p hp').trans (hpq.trans hsv))
          · exact hbag.2 p hp' q hq' hpq
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hpv
        · exact hbdom p hp'
  have he1 : edge.1 = bind pat.1 := by rw [hmatch]; rfl
  have he2 : edge.2 = bind pat.2 := by rw [hmatch]; rfl
  rcases step_ok tbl pat.1 edge.1 hag hdom_tbl hpat1 he1 with ⟨b1, hs1, hbg1, hdm1, hsub1, hm1⟩
  rcases step_ok b1 pat.2 edge.2 hbg1 hdm1 hpat2 he2 with ⟨b2, hs2, hbg2, hdm2, hsub2, hm2⟩
  refine ⟨b2, ?_, hbg2, hdm2, fun p hp => hsub2 p (hsub1 p hp), hsub2 _ hm1, hm2⟩
  unfold extendBind
  dsimp only
  rw [hs1]
  exact hs2

theorem mem_zipIdx_of_getElem? {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : (x, i) ∈ xs.zipIdx := by
  have hi : i < xs.length := by
    cases Nat.lt_or_ge i xs.length with
    | inl hlt => exact hlt
    | inr hge => rw [List.getElem?_eq_none hge] at h; cases h
  rw [List.getElem?_eq_getElem hi] at h
  injection h with hx
  subst hx
  have hz : i < xs.zipIdx.length := by simp [hi]
  have hget : xs.zipIdx[i]'hz = (xs[i]'hi, i) := by simp
  rw [← hget]
  exact List.getElem_mem hz

theorem enumMatchesAux_complete (s : State) (dom : List Nat) (bind : Nat → Nat)
    (hinj : ∀ u ∈ dom, ∀ v ∈ dom, bind u = bind v → u = v) :
    ∀ (pats : List Edge) (used : List Nat) (usedRev : List Nat) (tbl : List (Nat × Nat)),
      used.length = pats.length →
      used.Nodup →
      (∀ u ∈ used, u ∉ usedRev) →
      (∀ (k idx : Nat) (pat : Edge), used[k]? = some idx → pats[k]? = some pat →
        s[idx]? = some (mapEdge bind pat)) →
      (∀ e ∈ pats, e.1 ∈ dom ∧ e.2 ∈ dom) →
      BindAgrees bind tbl →
      (∀ p ∈ tbl, p.1 ∈ dom) →
      ∃ tbl', (usedRev.reverse ++ used, tbl') ∈ enumMatchesAux s pats usedRev tbl ∧
        BindAgrees bind tbl' ∧
        (∀ p ∈ tbl, p ∈ tbl') ∧
        (∀ e ∈ pats, (e.1, bind e.1) ∈ tbl' ∧ (e.2, bind e.2) ∈ tbl')
  | [], [], usedRev, tbl, _, _, _, _, _, hbg, _ =>
    ⟨tbl, by simp [enumMatchesAux], hbg, fun _ h => h, fun _ h => nomatch h⟩
  | [], _ :: _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | pat :: pats, idx :: rest, usedRev, tbl, hlen, hnd, hdisj, hmatch, hpdom, hbg, htd => by
    rw [List.nodup_cons] at hnd
    have hidx_match : s[idx]? = some (mapEdge bind pat) := hmatch 0 idx pat rfl rfl
    have hmem_zip : (mapEdge bind pat, idx) ∈ s.zipIdx := mem_zipIdx_of_getElem? hidx_match
    have hnot_in : usedRev.contains idx = false := by
      cases hc : usedRev.contains idx with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) (hdisj idx List.mem_cons_self)
    have hpat_dom := hpdom pat List.mem_cons_self
    rcases extendBind_complete hbg htd hpat_dom.1 hpat_dom.2 hinj rfl with
      ⟨tbl1, hext, hbg1, htd1, hsub1, hm1, hm2⟩
    have ih := enumMatchesAux_complete s dom bind hinj pats rest (idx :: usedRev) tbl1
      (by simp at hlen; omega) hnd.2
      (fun u hu hm => by
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact hnd.1 hu
        · exact hdisj u (List.mem_cons_of_mem idx hu) hm')
      (fun k i p h1 h2 => hmatch (k + 1) i p h1 h2)
      (fun e he => hpdom e (List.mem_cons_of_mem pat he))
      hbg1 htd1
    rcases ih with ⟨tbl', hmem', hbg', hsub', hpats'⟩
    refine ⟨tbl', ?_, hbg', fun p hp => hsub' p (hsub1 p hp), ?_⟩
    · unfold enumMatchesAux
      rw [List.mem_flatMap]
      refine ⟨(mapEdge bind pat, idx), hmem_zip, ?_⟩
      simp only [hnot_in, Bool.false_eq_true, ↓reduceIte, hext]
      simpa [List.reverse_cons, List.append_assoc] using hmem'
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨hsub' _ hm1, hsub' _ hm2⟩
      · exact hpats' e he'

theorem mem_sideVars_of_mem {es : List Edge} {e : Edge} (he : e ∈ es) :
    e.1 ∈ sideVars es ∧ e.2 ∈ sideVars es := by
  have h1 : e.1 ∈ sideVars es := by
    unfold sideVars sortNat rawVerts
    rw [mem_dedupSorted, mem_sortBy, List.mem_flatMap]
    exact ⟨e, he, by simp⟩
  have h2 : e.2 ∈ sideVars es := by
    unfold sideVars sortNat rawVerts
    rw [mem_dedupSorted, mem_sortBy, List.mem_flatMap]
    exact ⟨e, he, by simp⟩
  exact ⟨h1, h2⟩

theorem mem_ruleAllVars_of_lhs {r : Rule} {v : Nat} (hv : v ∈ sideVars r.lhs) :
    v ∈ ruleAllVars r := by
  unfold sideVars ruleAllVars sortNat at *
  rw [mem_dedupSorted, mem_sortBy] at hv ⊢
  exact List.mem_append_left _ hv

theorem mem_ruleAllVars_of_rhs {r : Rule} {v : Nat} (hv : v ∈ sideVars r.rhs) :
    v ∈ ruleAllVars r := by
  unfold sideVars ruleAllVars sortNat at *
  rw [mem_dedupSorted, mem_sortBy] at hv ⊢
  exact List.mem_append_right _ hv

theorem lookupBind_eq_of_mem {bind : Nat → Nat} {tbl : List (Nat × Nat)}
    (hag : ∀ p ∈ tbl, bind p.1 = p.2) {v : Nat} (hv : (v, bind v) ∈ tbl) :
    lookupBind tbl v = bind v := by
  unfold lookupBind
  cases hfind : tbl.find? (fun p => p.1 == v) with
  | some p =>
    have hpm : p ∈ tbl := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = v := by simpa using List.find?_some hfind
    have hbp := hag p hpm
    rw [hp1] at hbp
    exact hbp.symm
  | none =>
    exfalso
    have hcontra := List.find?_eq_none.mp hfind (v, bind v) hv
    simp at hcontra

theorem lookupBind_append_left {a b : List (Nat × Nat)} {v : Nat}
    (h : ∃ w, (v, w) ∈ a) : lookupBind (a ++ b) v = lookupBind a v := by
  unfold lookupBind
  rw [List.find?_append]
  cases hf : a.find? (fun p => p.1 == v) with
  | some p => rfl
  | none =>
    exfalso
    rcases h with ⟨w, hw⟩
    have := List.find?_eq_none.mp hf (v, w) hw
    simp at this

theorem lookupBind_append_right {a b : List (Nat × Nat)} {v : Nat}
    (h : ∀ p ∈ a, p.1 ≠ v) : lookupBind (a ++ b) v = lookupBind b v := by
  unfold lookupBind
  rw [List.find?_append]
  have hnone : a.find? (fun p => p.1 == v) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp [beq_false_of_ne (h p hp)]
  rw [hnone]
  rfl

theorem nodup_getElem_inj :
    ∀ {xs : List Nat}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    have hj' : j < xs.length := by simp at hj; omega
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : x ∈ xs := heq ▸ List.getElem_mem hj'
    exact absurd hmem hnd.1
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    have hi' : i < xs.length := by simp at hi; omega
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : x ∈ xs := heq.symm ▸ List.getElem_mem hi'
    exact absurd hmem hnd.1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    have hi' : i < xs.length := by simp at hi; omega
    have hj' : j < xs.length := by simp at hj; omega
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 hi' hj' heq)

theorem lookupBind_zipIdx_fresh (xs : List Nat) (base : Nat) (hnd : xs.Nodup) :
    ∀ (i : Nat) (hi : i < xs.length),
      lookupBind (xs.zipIdx.map (fun (v, j) => (v, base + j))) (xs[i]'hi) = base + i := by
  intro i hi
  let tbl := xs.zipIdx.map (fun (v, j) => (v, base + j))
  have hmem : (xs[i]'hi, base + i) ∈ tbl := by
    have hz : i < xs.zipIdx.length := by simp [hi]
    have hget : xs.zipIdx[i]'hz = (xs[i]'hi, i) := by simp
    exact List.mem_map.mpr ⟨(xs[i]'hi, i), hget ▸ List.getElem_mem hz, rfl⟩
  unfold lookupBind
  cases hf : tbl.find? (fun p => p.1 == xs[i]'hi) with
  | some p =>
    have hpm : p ∈ tbl := List.mem_of_find?_eq_some hf
    have hp1 : p.1 = xs[i]'hi := by simpa using List.find?_some hf
    rw [List.mem_map] at hpm
    rcases hpm with ⟨⟨u, j⟩, huj, rfl⟩
    simp only at hp1
    have hj : j < xs.length := by
      have := List.mem_zipIdx huj
      omega
    have hu_eq : xs[j]'hj = u := by
      have := List.mem_zipIdx huj
      simpa using this.2.2.symm
    have hij : j = i := nodup_getElem_inj hnd hj hi (hu_eq.trans hp1)
    subst hij
    rfl
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf (xs[i]'hi, base + i) hmem
    simp at this

theorem removeIndices_subset (s : State) (used : List Nat) {e : Edge}
    (he : e ∈ removeIndices s used) : e ∈ s := by
  unfold removeIndices at he
  rw [List.mem_filterMap] at he
  rcases he with ⟨⟨e', j⟩, hmem, hopt⟩
  simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hopt
  rcases hopt with ⟨_, rfl⟩
  have hj := List.mem_zipIdx hmem
  have hlt : j < s.length := by omega
  have hget : s[j]'hlt = e' := by simpa using hj.2.2.symm
  exact hget ▸ List.getElem_mem hlt

theorem nodup_map_on_subset {dom : List Nat} {f : Nat → Nat}
    (hinj : ∀ u ∈ dom, ∀ v ∈ dom, f u = f v → u = v) :
    ∀ (xs : List Nat), xs.Nodup → (∀ v ∈ xs, v ∈ dom) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | v :: vs, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on_subset hinj vs hnd.2 (fun u hu => hsub u (List.mem_cons_of_mem v hu))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨u, hu, hfu⟩
    have heq := hinj u (hsub u (List.mem_cons_of_mem v hu)) v (hsub v List.mem_cons_self) hfu
    subst heq
    exact hnd.1 hu

/-- Complete Enumeration Soundness Theorem:
    Every `StepIso r s t` is isomorphic to at least one element of
    `allConcreteSuccessors r s`. -/
theorem stepIso_mem_allConcreteSuccessors (r : Rule) (s t : State) (h : StepIso r s t) :
    ∃ t₀ ∈ allConcreteSuccessors r s, Iso t₀ t := by
  rcases h with ⟨t', ⟨used, bind, hlen, hnd, _, hmatch, hinj, hfresh, hmeq⟩, hiso⟩
  have hinj_lhs : ∀ u ∈ sideVars r.lhs, ∀ v ∈ sideVars r.lhs, bind u = bind v → u = v :=
    fun u hu v hv => hinj u (mem_ruleAllVars_of_lhs hu) v (mem_ruleAllVars_of_lhs hv)
  have hdom_lhs : ∀ e ∈ r.lhs, e.1 ∈ sideVars r.lhs ∧ e.2 ∈ sideVars r.lhs :=
    fun e he => mem_sideVars_of_mem he
  rcases enumMatchesAux_complete s (sideVars r.lhs) bind hinj_lhs r.lhs used [] []
    hlen hnd (fun _ _ h => nomatch h) hmatch hdom_lhs
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩ (fun _ h => nomatch h) with
    ⟨lhsBind', hmem_enum', hbg', _, hlhs_cov'⟩
  -- Let's also record that keys of `lhsBind'` are in `sideVars r.lhs` — we get that directly from `enumMatchesAux`!
  -- Wait: let's add a 2-line helper lemma `enumMatchesAux_keys_in_lhs` right above? Actually, let's check directly:
  -- We want `lookupBind (lhsBind' ++ freshPairs) v` for every `v ∈ sideVars r.rhs`.
  -- If `v ∈ sideVars r.lhs`, `(v, bind v) ∈ lhsBind'`, so `lookupBind (lhsBind' ++ freshPairs) v = bind v`!
  -- If `v ∉ sideVars r.lhs`, then `v ∈ ruleFreshVars r`; we only need `∀ p ∈ lhsBind', p.1 ∈ sideVars r.lhs`!
  -- Let's prove `lhsBind_keys_subset` in 6 lines right here via `enumMatchesAux_complete`?
  -- Wait: `extendBind_complete` ALREADY returned `∀ p ∈ tbl', p.1 ∈ dom`! Let's check: `enumMatchesAux_complete` didn't
  -- return `∀ p ∈ tbl', p.1 ∈ dom`, so let's quickly prove `∀ p ∈ lhsBind', p.1 ∈ sideVars r.lhs` by a standalone 8-line lemma below!
  -- Even simpler: construct the isomorphism directly on `activeVerts s ++ canonicalFresh` → `activeVerts s ++ actualFresh`!
  let t₀ := buildCanonicalResult r s used lhsBind'
  have ht₀_mem : t₀ ∈ allConcreteSuccessors r s := by
    unfold allConcreteSuccessors
    rw [List.mem_map]
    exact ⟨(used, lhsBind'), by simpa using hmem_enum', rfl⟩
  -- Need `Iso t₀ t'`:
  -- First show `∀ p ∈ lhsBind', p.1 ∈ sideVars r.lhs`
  have hkeys : ∀ p ∈ lhsBind', p.1 ∈ sideVars r.lhs := by
    -- Any `(u, b)` produced by `enumMatchesAux s pats usedRev tbl` has `p.1 ∈ rawVerts pats` or `p ∈ tbl`
    suffices ∀ (pats : List Edge) (ur : List Nat) (tb : List (Nat × Nat)) (res : List Nat × List (Nat × Nat)),
        res ∈ enumMatchesAux s pats ur tb →
        ∀ p ∈ res.2, p ∈ tb ∨ p.1 ∈ rawVerts pats by
      intro p hp
      rcases this r.lhs [] [] (used, lhsBind') (by simpa using hmem_enum') p hp with hnil | hraw
      · cases hnil
      · unfold sideVars sortNat
        rw [mem_dedupSorted, mem_sortBy]
        exact hraw
    intro pats
    induction pats with
    | nil =>
      intro ur tb res hres p hp
      simp [enumMatchesAux] at hres
      rw [hres] at hp
      exact Or.inl hp
    | cons pat ps ih =>
      intro ur tb res hres p hp
      unfold enumMatchesAux at hres
      rw [List.mem_flatMap] at hres
      rcases hres with ⟨⟨e, idx⟩, _, hinner⟩
      simp only [List.mem_ite_nil_left] at hinner
      rcases hinner with ⟨_, hinner⟩
      cases hext : extendBind tb pat e with
        | none => simp [hext] at hinner
        | some tb1 =>
          simp only [hext] at hinner
          rcases ih (idx :: ur) tb1 res hinner p hp with htb1 | hrawps
          · -- Trace `p ∈ tb1` from `extendBind tb pat e = some tb1`
            unfold extendBind at hext
            dsimp only at hext
            -- Helper for 1-var step
            have hstep : ∀ (b b' : List (Nat × Nat)) (pv sv : Nat),
                (match b.find? (fun q => q.1 == pv) with
                 | some (_, v) => if v == sv then some b else none
                 | none => if b.any (fun q => q.2 == sv) then none else some ((pv, sv) :: b)) = some b' →
                ∀ q ∈ b', q ∈ b ∨ q.1 = pv := by
              intro b b' pv sv hs q hq
              cases hfi : b.find? (fun x => x.1 == pv) with
              | some pair =>
                rw [hfi] at hs
                by_cases he : pair.2 == sv
                · simp [he] at hs; subst hs; exact Or.inl hq
                · simp [he] at hs
              | none =>
                rw [hfi] at hs
                by_cases ha : b.any (fun x => x.2 == sv)
                · simp [ha] at hs
                · simp [ha] at hs; subst hs
                  simp only [List.mem_cons] at hq
                  rcases hq with rfl | hq'
                  · exact Or.inr rfl
                  · exact Or.inl hq'
            cases h1 : (match tb.find? (fun q => q.1 == pat.1) with
                        | some (_, v) => if v == e.1 then some tb else none
                        | none => if tb.any (fun q => q.2 == e.1) then none else some ((pat.1, e.1) :: tb)) with
            | none => rw [h1] at hext; cases hext
            | some b1 =>
              rw [h1] at hext
              rcases hstep b1 tb1 pat.2 e.2 hext p htb1 with hb1 | hpe2
              · rcases hstep tb b1 pat.1 e.1 h1 p hb1 with htb | hpe1
                · exact Or.inl htb
                · exact Or.inr (by simp [rawVerts, hpe1])
              · exact Or.inr (by simp [rawVerts, hpe2])
          · exact Or.inr (by unfold rawVerts at *; simp [List.flatMap_cons, hrawps])
  -- Now construct the vertex bijection `activeVerts s ++ canonicalFresh ↦ activeVerts s ++ actualFresh`
  let freshV := ruleFreshVars r
  let freshBase := maxVert s + 1
  let freshPairs := freshV.zipIdx.map (fun (v, i) => (v, freshBase + i))
  let fullBind := lhsBind' ++ freshPairs
  let xs := activeVerts s ++ (List.range freshV.length).map (fun i => freshBase + i)
  let ys := activeVerts s ++ freshV.map bind
  have hfresh_nd : freshV.Nodup := by
    unfold freshV ruleFreshVars sideVars
    exact (dedupSorted_nodup _ (sortBy_sorted _)).filter _
  have hxs_nd : xs.Nodup := by
    rw [List.nodup_append]
    refine ⟨activeVerts_nodup s, ?_, ?_⟩
    · exact nodup_map_of_injective (fun a b h => by omega) _ List.nodup_range
    · intro a ha b hb heq
      subst heq
      rw [List.mem_map] at hb
      rcases hb with ⟨i, _, hi⟩
      have hle := le_maxVert_of_active ((mem_activeVerts s a).mp ha)
      omega
  have hys_nd : ys.Nodup := by
    rw [List.nodup_append]
    refine ⟨activeVerts_nodup s, ?_, ?_⟩
    · have hsub : ∀ v ∈ freshV, v ∈ ruleAllVars r := by
        intro v hv
        unfold freshV ruleFreshVars at hv
        rw [List.mem_filter] at hv
        exact mem_ruleAllVars_of_rhs hv.1
      exact nodup_map_on_subset hinj freshV hfresh_nd hsub
    · intro a ha b hb heq
      subst heq
      rw [List.mem_map] at hb
      rcases hb with ⟨v, hv, hbv⟩
      exact hfresh v hv (hbv ▸ (mem_activeVerts s a).mp ha)
  have hlen_xy : xs.length = ys.length := by
    simp [xs, ys]
  rcases exists_bij_extending xs ys hxs_nd hys_nd hlen_xy with ⟨fb, gb, hbij_fb, hfb_map⟩
  -- Show `fb` fixes every `v ∈ activeVerts s`
  have hfb_fix : ∀ v ∈ activeVerts s, fb v = v := by
    intro v hv
    rcases List.getElem_of_mem hv with ⟨j, hj, hgj⟩
    have hjx : j < xs.length := by simp [xs]; omega
    have h1 := hfb_map j hjx
    have hgx : xs[j]'hjx = (activeVerts s)[j]'hj := List.getElem_append_left hj
    have hgy : ys[j]'(by omega) = (activeVerts s)[j]'hj := List.getElem_append_left hj
    rw [hgx, hgy, hgj] at h1
    exact h1
  -- Show `fb (freshBase + i) = bind (freshV[i])`
  have hfb_fresh : ∀ (i : Nat) (hi : i < freshV.length), fb (freshBase + i) = bind (freshV[i]'hi) := by
    intro i hi
    let j := (activeVerts s).length + i
    have hjx : j < xs.length := by simp [xs, j]; omega
    have h1 := hfb_map j hjx
    have hgx : xs[j]'hjx = freshBase + i := by
      have hge : (activeVerts s).length ≤ j := Nat.le_add_right _ _
      rw [List.getElem_append_right hge]
      simp [j]
    have hgy : ys[j]'(by omega) = bind (freshV[i]'hi) := by
      have hge : (activeVerts s).length ≤ j := Nat.le_add_right _ _
      rw [List.getElem_append_right hge]
      simp [j]
    rw [hgx, hgy] at h1
    exact h1
  -- Show `mapState fb t₀ = removeIndices s used ++ r.rhs.map (mapEdge bind)`
  have hmap_eq : mapState fb t₀ = removeIndices s used ++ r.rhs.map (mapEdge bind) := by
    unfold t₀ buildCanonicalResult mapState
    rw [List.map_append, List.map_map]
    congr 1
    · -- `fb` fixes every edge in `removeIndices s used`
      have hrem_fix : ∀ e ∈ removeIndices s used, mapEdge fb e = e := by
        intro e he
        have hes : e ∈ s := removeIndices_subset s used he
        have h1 : e.1 ∈ activeVerts s := (mem_activeVerts s e.1).mpr ⟨e, hes, Or.inl rfl⟩
        have h2 : e.2 ∈ activeVerts s := (mem_activeVerts s e.2).mpr ⟨e, hes, Or.inr rfl⟩
        exact Prod.ext (hfb_fix e.1 h1) (hfb_fix e.2 h2)
      have hmap_eq1 : (removeIndices s used).map (mapEdge fb) = (removeIndices s used).map id :=
        List.map_congr_left hrem_fix
      rw [hmap_eq1, List.map_id]
    · -- On `r.rhs`, `fb ∘ lookupBind fullBind = bind`
      apply List.map_congr_left
      intro e he
      dsimp only [Function.comp, mapEdge]
      have hv_rhs := mem_sideVars_of_mem he
      have hvar_ok : ∀ v ∈ sideVars r.rhs, fb (lookupBind fullBind v) = bind v := by
        intro v hv
        by_cases hlhs : v ∈ sideVars r.lhs
        · -- `v` is bound in `lhsBind'`
          have hv_mem_lhs : ∃ e' ∈ r.lhs, e'.1 = v ∨ e'.2 = v := by
            unfold sideVars sortNat rawVerts at hlhs
            rw [mem_dedupSorted, mem_sortBy, List.mem_flatMap] at hlhs
            rcases hlhs with ⟨e', he', hv'⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            exact ⟨e', he', hv'.imp Eq.symm Eq.symm⟩
          rcases hv_mem_lhs with ⟨e', he', hve'⟩
          have hpair : (v, bind v) ∈ lhsBind' := by
            have hc := hlhs_cov' e' he'
            rcases hve' with rfl | rfl
            · exact hc.1
            · exact hc.2
          have hlk : lookupBind fullBind v = bind v := by
            unfold fullBind
            rw [lookupBind_append_left ⟨bind v, hpair⟩]
            exact lookupBind_eq_of_mem hbg'.1 hpair
          rw [hlk]
          -- Also `bind v ∈ activeVerts s` because `e'` matches some edge in `s`!
          rcases List.getElem_of_mem he' with ⟨k, hk, hgk⟩
          have hku : k < used.length := by omega
          have hidx_eq : used[k]? = some (used[k]'hku) := List.getElem?_eq_getElem hku
          have hpat_eq : r.lhs[k]? = some e' := by rw [List.getElem?_eq_getElem hk, hgk]
          have hsm := hmatch k (used[k]'hku) e' hidx_eq hpat_eq
          have hsm_mem : mapEdge bind e' ∈ s := List.mem_of_getElem? hsm
          have hact : IsActive s (bind v) := by
            refine ⟨mapEdge bind e', hsm_mem, ?_⟩
            rcases hve' with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          exact hfb_fix (bind v) ((mem_activeVerts s _).mpr hact)
        · -- `v ∈ freshV`
          have hvf : v ∈ freshV := by
            unfold freshV ruleFreshVars
            rw [List.mem_filter]
            refine ⟨hv, ?_⟩
            cases hc : (sideVars r.lhs).contains v with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc) hlhs
          rcases List.getElem_of_mem hvf with ⟨i, hi, hgi⟩
          have hnot_lhsBind : ∀ p ∈ lhsBind', p.1 ≠ v :=
            fun p hp heq => hlhs (heq ▸ hkeys p hp)
          have hlk : lookupBind fullBind v = freshBase + i := by
            unfold fullBind
            rw [lookupBind_append_right hnot_lhsBind, ← hgi]
            exact lookupBind_zipIdx_fresh freshV freshBase hfresh_nd i hi
          rw [hlk, hfb_fresh i hi, hgi]
      exact Prod.ext (hvar_ok e.1 hv_rhs.1) (hvar_ok e.2 hv_rhs.2)
  have hiso_t0_t' : Iso t₀ t' := ⟨fb, gb, hbij_fb, by rw [hmap_eq]; exact hmeq⟩
  exact ⟨t₀, ht₀_mem, hiso_t0_t'.trans hiso⟩

end DiscreteJacobian
