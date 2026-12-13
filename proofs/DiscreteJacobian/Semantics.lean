/-
  DiscreteJacobian/Semantics.lean

  Zero-dependency Lean 4.36.0 kernel semantics for the Discrete Jacobian program:
    - Finite directed multigraphs (multiset of ordered pairs over ℕ)
    - Canonical sorting and exact multiset equivalence
    - Total vertex-bijection graph isomorphism (`Iso`)
    - Machine-checked isomorphism invariants (`degProfile`, `wl1Profile`)
      for O(1) kernel refutation of non-isomorphic states
    - Exact Wolfram-model / DPO injective-matching multiset rewrite semantics
      (`ConcreteStep`, `StepIso`, `MultiStepIso`, `IsSyntacticD1`)

  Zero external dependencies (no Mathlib), zero `sorry`, zero custom axioms.
-/

namespace DiscreteJacobian

abbrev Edge := Nat × Nat
abbrev State := List Edge

/-! ### 1. Generic Decidable Linear Orders & Canonical Insertion Sort -/

class LinOrd (α : Type) [DecidableEq α] where
  le : α → α → Bool
  le_refl : ∀ x, le x x = true
  le_trans : ∀ x y z, le x y = true → le y z = true → le x z = true
  le_total : ∀ x y, le x y = true ∨ le y x = true
  le_antisymm : ∀ x y, le x y = true → le y x = true → x = y

def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

def IsSorted {α : Type} (le : α → α → Bool) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => le x y = true ∧ IsSorted le (y :: ys)

theorem insertBy_countP {α : Type} (le : α → α → Bool) (p : α → Bool) (x : α) :
    ∀ xs : List α, (insertBy le x xs).countP p = (if p x then 1 else 0) + xs.countP p
  | [] => by simp [insertBy]
  | y :: ys => by
    unfold insertBy
    cases h : le x y with
    | true => simp [List.countP_cons]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      rw [insertBy_countP le p x ys]
      omega

theorem sortBy_countP {α : Type} (le : α → α → Bool) (p : α → Bool) :
    ∀ xs : List α, (sortBy le xs).countP p = xs.countP p
  | [] => rfl
  | x :: xs => by
    simp only [sortBy, List.countP_cons]
    rw [insertBy_countP, sortBy_countP]
    omega

theorem sortBy_count {α : Type} [BEq α] (le : α → α → Bool) (xs : List α) (z : α) :
    (sortBy le xs).count z = xs.count z := by
  simpa [List.count_eq_countP] using sortBy_countP le (fun a => a == z) xs

theorem sortBy_length {α : Type} (le : α → α → Bool) (xs : List α) :
    (sortBy le xs).length = xs.length := by
  have h := sortBy_countP le (fun _ => true) xs
  simpa [List.countP_true] using h

theorem mem_insertBy {α : Type} (le : α → α → Bool) (x y : α) :
    ∀ xs : List α, y ∈ insertBy le x xs ↔ y = x ∨ y ∈ xs
  | [] => by simp [insertBy]
  | z :: zs => by
    unfold insertBy
    cases le x z with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_insertBy le x y zs]
      constructor
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)

theorem mem_sortBy {α : Type} (le : α → α → Bool) (y : α) :
    ∀ xs : List α, y ∈ sortBy le xs ↔ y ∈ xs
  | [] => by simp [sortBy]
  | x :: xs => by
    simp only [sortBy, mem_insertBy, mem_sortBy le y xs, List.mem_cons]

theorem insertBy_sorted {α : Type} [DecidableEq α] [LinOrd α] (x : α) :
    ∀ xs : List α, IsSorted LinOrd.le xs → IsSorted LinOrd.le (insertBy LinOrd.le x xs)
  | [], _ => trivial
  | [y], _ => by
    unfold insertBy
    cases h : LinOrd.le x y with
    | true => exact ⟨h, trivial⟩
    | false =>
      have hyx : LinOrd.le y x = true := by
        rcases LinOrd.le_total x y with h1 | h2
        · rw [h] at h1; cases h1
        · exact h2
      exact ⟨hyx, trivial⟩
  | y :: z :: zs, ⟨hyz, hrest⟩ => by
    unfold insertBy
    cases hxy : LinOrd.le x y with
    | true => exact ⟨hxy, hyz, hrest⟩
    | false =>
      have hyx : LinOrd.le y x = true := by
        rcases LinOrd.le_total x y with h1 | h2
        · rw [hxy] at h1; cases h1
        · exact h2
      have ih := insertBy_sorted x (z :: zs) hrest
      unfold insertBy at ih ⊢
      cases hxz : LinOrd.le x z with
      | true =>
        simp only [hxz] at ih ⊢
        exact ⟨hyx, ih⟩
      | false =>
        simp only [hxz] at ih ⊢
        exact ⟨hyz, ih⟩

theorem sortBy_sorted {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ xs : List α, IsSorted LinOrd.le (sortBy LinOrd.le xs)
  | [] => trivial
  | x :: xs => insertBy_sorted x (sortBy LinOrd.le xs) (sortBy_sorted xs)

theorem isSorted_head_le_all {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ (x : α) (xs : List α), IsSorted LinOrd.le (x :: xs) → ∀ y ∈ xs, LinOrd.le x y = true
  | _, [], _, _, h => nomatch h
  | x, z :: zs, ⟨hxz, hrest⟩, y, hy => by
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hmem
    · exact hxz
    · exact LinOrd.le_trans x z y hxz (isSorted_head_le_all z zs hrest y hmem)

theorem isSorted_tail {α : Type} (le : α → α → Bool) {x : α} {xs : List α} :
    IsSorted le (x :: xs) → IsSorted le xs := by
  cases xs with
  | nil => intro _; trivial
  | cons y ys => intro h; exact h.2

theorem sorted_eq_of_count_eq {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ (xs ys : List α), IsSorted LinOrd.le xs → IsSorted LinOrd.le ys →
      (∀ z, xs.count z = ys.count z) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by
    have hy := h y
    simp at hy
  | x :: xs, [], _, _, h => by
    have hx := h x
    simp at hx
  | x :: xs, y :: ys, hxs, hys, h => by
    have hx_in_y : x ∈ y :: ys := by
      have hcnt : (y :: ys).count x > 0 := by
        rw [← h x]; simp
      exact List.count_pos_iff.mp hcnt
    have hy_in_x : y ∈ x :: xs := by
      have hcnt : (x :: xs).count y > 0 := by
        rw [h y]; simp
      exact List.count_pos_iff.mp hcnt
    have hxy : LinOrd.le x y = true := by
      simp only [List.mem_cons] at hy_in_x
      rcases hy_in_x with rfl | hmem
      · exact LinOrd.le_refl _
      · exact isSorted_head_le_all x xs hxs y hmem
    have hyx : LinOrd.le y x = true := by
      simp only [List.mem_cons] at hx_in_y
      rcases hx_in_y with rfl | hmem
      · exact LinOrd.le_refl _
      · exact isSorted_head_le_all y ys hys x hmem
    have heq : x = y := LinOrd.le_antisymm x y hxy hyx
    subst heq
    congr 1
    apply sorted_eq_of_count_eq xs ys (isSorted_tail _ hxs) (isSorted_tail _ hys)
    intro z
    have hz := h z
    simp only [List.count_cons] at hz
    omega

theorem sortBy_eq_iff_count_eq {α : Type} [DecidableEq α] [LinOrd α] (xs ys : List α) :
    sortBy LinOrd.le xs = sortBy LinOrd.le ys ↔ ∀ z, xs.count z = ys.count z := by
  constructor
  · intro heq z
    rw [← sortBy_count LinOrd.le xs z, ← sortBy_count LinOrd.le ys z, heq]
  · intro hcnt
    apply sorted_eq_of_count_eq _ _ (sortBy_sorted xs) (sortBy_sorted ys)
    intro z
    rw [sortBy_count, sortBy_count]
    exact hcnt z

/-! ### 2. Concrete LinOrd Instances (Nat, Pairs, Lists) -/

instance : LinOrd Nat where
  le a b := decide (a ≤ b)
  le_refl a := by simp
  le_trans a b c h1 h2 := by
    simp only [decide_eq_true_eq] at *
    omega
  le_total a b := by
    simp only [decide_eq_true_eq]
    omega
  le_antisymm a b h1 h2 := by
    simp only [decide_eq_true_eq] at *
    omega

def pairLe {α β : Type} [DecidableEq α] [LinOrd α] [DecidableEq β] [LinOrd β]
    (x y : α × β) : Bool :=
  if x.1 == y.1 then LinOrd.le x.2 y.2 else LinOrd.le x.1 y.1

instance {α β : Type} [DecidableEq α] [LinOrd α] [DecidableEq β] [LinOrd β] :
    LinOrd (α × β) where
  le := pairLe
  le_refl x := by simp [pairLe, LinOrd.le_refl]
  le_trans x y z h1 h2 := by
    unfold pairLe at *
    by_cases hxy : x.1 = y.1
    · simp only [hxy, beq_self_eq_true, ↓reduceIte] at h1
      by_cases hyz : y.1 = z.1
      · simp only [hyz, beq_self_eq_true, ↓reduceIte] at h2
        have hxz : x.1 = z.1 := hxy.trans hyz
        simp only [hxz, beq_self_eq_true, ↓reduceIte]
        exact LinOrd.le_trans x.2 y.2 z.2 h1 h2
      · have hyzb : (y.1 == z.1) = false := beq_false_of_ne hyz
        have hxz_ne : x.1 ≠ z.1 := by rw [hxy]; exact hyz
        have hxzb : (x.1 == z.1) = false := beq_false_of_ne hxz_ne
        simp only [hyzb, Bool.false_eq_true, ↓reduceIte] at h2
        simp only [hxzb, Bool.false_eq_true, ↓reduceIte]
        rw [hxy]
        exact h2
    · have hxyb : (x.1 == y.1) = false := beq_false_of_ne hxy
      simp only [hxyb, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hyz : y.1 = z.1
      · have hxz_ne : x.1 ≠ z.1 := by rw [← hyz]; exact hxy
        have hxzb : (x.1 == z.1) = false := beq_false_of_ne hxz_ne
        simp only [hxzb, Bool.false_eq_true, ↓reduceIte]
        rw [← hyz]
        exact h1
      · have hyzb : (y.1 == z.1) = false := beq_false_of_ne hyz
        simp only [hyzb, Bool.false_eq_true, ↓reduceIte] at h2
        have hxz_le : LinOrd.le x.1 z.1 = true := LinOrd.le_trans x.1 y.1 z.1 h1 h2
        by_cases hxz : x.1 = z.1
        · exfalso
          have hyx : LinOrd.le y.1 x.1 = true := by rw [hxz]; exact h2
          exact hxy (LinOrd.le_antisymm x.1 y.1 h1 hyx)
        · have hxzb : (x.1 == z.1) = false := beq_false_of_ne hxz
          simp only [hxzb, Bool.false_eq_true, ↓reduceIte]
          exact hxz_le
  le_total x y := by
    unfold pairLe
    by_cases hxy : x.1 = y.1
    · have hyx : y.1 = x.1 := hxy.symm
      simp only [hxy, beq_self_eq_true, ↓reduceIte]
      exact LinOrd.le_total x.2 y.2
    · have h1 : (x.1 == y.1) = false := beq_false_of_ne hxy
      have h2 : (y.1 == x.1) = false := beq_false_of_ne (Ne.symm hxy)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact LinOrd.le_total x.1 y.1
  le_antisymm x y h1 h2 := by
    unfold pairLe at h1 h2
    by_cases hxy : x.1 = y.1
    · have hyx : y.1 = x.1 := hxy.symm
      simp only [hxy, beq_self_eq_true, ↓reduceIte] at h1
      simp only [hyx, beq_self_eq_true, ↓reduceIte] at h2
      exact Prod.ext hxy (LinOrd.le_antisymm x.2 y.2 h1 h2)
    · have h1b : (x.1 == y.1) = false := beq_false_of_ne hxy
      have h2b : (y.1 == x.1) = false := beq_false_of_ne (Ne.symm hxy)
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h2
      exact absurd (LinOrd.le_antisymm x.1 y.1 h1 h2) hxy

def listLe {α : Type} [DecidableEq α] [LinOrd α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x == y then listLe xs ys else LinOrd.le x y

theorem listLe_refl {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ xs : List α, listLe xs xs = true
  | [] => rfl
  | x :: xs => by simp [listLe, listLe_refl xs]

theorem listLe_trans {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ (xs ys zs : List α), listLe xs ys = true → listLe ys zs = true → listLe xs zs = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    unfold listLe at *
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hyz : x = z
      · subst hyz
        simp only [beq_self_eq_true, ↓reduceIte] at h2 ⊢
        exact listLe_trans xs ys zs h1 h2
      · have hyzb : (x == z) = false := beq_false_of_ne hyz
        simp only [hyzb, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        exact h2
    · have hxyb : (x == y) = false := beq_false_of_ne hxy
      simp only [hxyb, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hyz : y = z
      · subst hyz
        simp only [hxyb, Bool.false_eq_true, ↓reduceIte]
        exact h1
      · have hyzb : (y == z) = false := beq_false_of_ne hyz
        simp only [hyzb, Bool.false_eq_true, ↓reduceIte] at h2
        have hxz_le := LinOrd.le_trans x y z h1 h2
        by_cases hxz : x = z
        · subst hxz
          exact absurd (LinOrd.le_antisymm x y h1 h2) hxy
        · have hxzb : (x == z) = false := beq_false_of_ne hxz
          simp only [hxzb, Bool.false_eq_true, ↓reduceIte]
          exact hxz_le

theorem listLe_total {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ (xs ys : List α), listLe xs ys = true ∨ listLe ys xs = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | x :: xs, y :: ys => by
    unfold listLe
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte]
      exact listLe_total xs ys
    · have h1 : (x == y) = false := beq_false_of_ne hxy
      have h2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact LinOrd.le_total x y

theorem listLe_antisymm {α : Type} [DecidableEq α] [LinOrd α] :
    ∀ (xs ys : List α), listLe xs ys = true → listLe ys xs = true → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, h2 => by cases h2
  | _ :: _, [], h1, _ => by cases h1
  | x :: xs, y :: ys, h1, h2 => by
    unfold listLe at h1 h2
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte] at h1 h2
      exact congrArg (List.cons x) (listLe_antisymm xs ys h1 h2)
    · have h1b : (x == y) = false := beq_false_of_ne hxy
      have h2b : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h2
      exact absurd (LinOrd.le_antisymm x y h1 h2) hxy

instance {α : Type} [DecidableEq α] [LinOrd α] : LinOrd (List α) where
  le := listLe
  le_refl := listLe_refl
  le_trans := listLe_trans
  le_total := listLe_total
  le_antisymm := listLe_antisymm

/-! ### 3. States, Multiset Equivalence, and Graph Isomorphism -/

def sortState (s : State) : State := sortBy LinOrd.le s
def sortNat (xs : List Nat) : List Nat := sortBy LinOrd.le xs

def MultisetEq (s t : State) : Prop := ∀ e : Edge, s.count e = t.count e

theorem multisetEq_refl (s : State) : MultisetEq s s := fun _ => rfl
theorem multisetEq_symm {s t : State} (h : MultisetEq s t) : MultisetEq t s :=
  fun e => (h e).symm
theorem multisetEq_trans {s t u : State} (h1 : MultisetEq s t) (h2 : MultisetEq t u) :
    MultisetEq s u := fun e => (h1 e).trans (h2 e)

theorem sortState_eq_iff_multisetEq (s t : State) :
    sortState s = sortState t ↔ MultisetEq s t :=
  sortBy_eq_iff_count_eq s t

theorem multisetEq_countP {s t : State} (h : MultisetEq s t) (p : Edge → Bool) :
    s.countP p = t.countP p := by
  have hs : sortState s = sortState t := (sortState_eq_iff_multisetEq s t).mpr h
  rw [← sortBy_countP LinOrd.le p s, ← sortBy_countP LinOrd.le p t]
  exact congrArg (List.countP p) hs

theorem multisetEq_mem {s t : State} (h : MultisetEq s t) (e : Edge) :
    e ∈ s ↔ e ∈ t := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, h e]

def IsBij (f g : Nat → Nat) : Prop :=
  (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)

theorem IsBij.injective {f g : Nat → Nat} (h : IsBij f g) {x y : Nat} (heq : f x = f y) :
    x = y := by
  have := congrArg g heq
  rw [h.1 x, h.1 y] at this
  exact this

theorem IsBij.beq_eq {f g : Nat → Nat} (h : IsBij f g) (x y : Nat) :
    (f x == f y) = (x == y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hfx : f x ≠ f y := fun hf => hxy (h.injective hf)
    rw [beq_false_of_ne hfx, beq_false_of_ne hxy]

theorem IsBij.symm {f g : Nat → Nat} (h : IsBij f g) : IsBij g f := ⟨h.2, h.1⟩

theorem IsBij.comp {f1 g1 f2 g2 : Nat → Nat} (h1 : IsBij f1 g1) (h2 : IsBij f2 g2) :
    IsBij (fun x => f2 (f1 x)) (fun y => g1 (g2 y)) := by
  constructor
  · intro x; dsimp only; rw [h2.1, h1.1]
  · intro y; dsimp only; rw [h1.2, h2.2]

def mapEdge (f : Nat → Nat) (e : Edge) : Edge := (f e.1, f e.2)
def mapState (f : Nat → Nat) (s : State) : State := s.map (mapEdge f)

theorem mapState_id (s : State) : mapState id s = s := by
  unfold mapState
  induction s with
  | nil => rfl
  | cons a as ih => simp [mapEdge, ih]

theorem mapState_comp (f1 f2 : Nat → Nat) (s : State) :
    mapState (fun x => f2 (f1 x)) s = mapState f2 (mapState f1 s) := by
  unfold mapState
  induction s with
  | nil => rfl
  | cons a as ih => simp [mapEdge, ih]

theorem mapEdge_beq {f g : Nat → Nat} (h : IsBij f g) (a e : Edge) :
    (mapEdge f a == e) = (a == mapEdge g e) := by
  rcases a with ⟨a1, a2⟩
  rcases e with ⟨e1, e2⟩
  by_cases h1 : f a1 = e1 ∧ f a2 = e2
  · have h2 : a1 = g e1 ∧ a2 = g e2 := ⟨by rw [← h1.1, h.1], by rw [← h1.2, h.1]⟩
    have hl : mapEdge f (a1, a2) = (e1, e2) := Prod.ext h1.1 h1.2
    have hr : (a1, a2) = mapEdge g (e1, e2) := Prod.ext h2.1 h2.2
    rw [hl, hr, beq_self_eq_true, beq_self_eq_true]
  · have hnl : mapEdge f (a1, a2) ≠ (e1, e2) := fun heq => by
      simp [mapEdge] at heq; exact h1 heq
    have hnr : (a1, a2) ≠ mapEdge g (e1, e2) := fun heq => by
      simp [mapEdge] at heq
      exact h1 ⟨by rw [heq.1, h.2], by rw [heq.2, h.2]⟩
    rw [beq_false_of_ne hnl, beq_false_of_ne hnr]

theorem mapState_count {f g : Nat → Nat} (h : IsBij f g) (s : State) (e : Edge) :
    (mapState f s).count e = s.count (mapEdge g e) := by
  unfold mapState
  induction s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.count_cons, ih, mapEdge_beq h a e]

theorem mapState_multisetEq {f g : Nat → Nat} (h : IsBij f g) {s t : State}
    (hst : MultisetEq s t) : MultisetEq (mapState f s) (mapState f t) := by
  intro e
  rw [mapState_count h s e, mapState_count h t e, hst]

/-- Two finite directed multigraphs are isomorphic iff there exists a vertex
    bijection `f : ℕ → ℕ` (with inverse `g`) preserving edge multiplicities. -/
def Iso (s t : State) : Prop :=
  ∃ f g : Nat → Nat, IsBij f g ∧ MultisetEq (mapState f s) t

theorem Iso.refl (s : State) : Iso s s :=
  ⟨id, id, ⟨fun _ => rfl, fun _ => rfl⟩, by rw [mapState_id]; exact multisetEq_refl s⟩

theorem Iso.symm {s t : State} (h : Iso s t) : Iso t s := by
  rcases h with ⟨f, g, hbij, hmeq⟩
  refine ⟨g, f, hbij.symm, ?_⟩
  intro e
  rw [mapState_count hbij.symm t e, ← hmeq (mapEdge f e), mapState_count hbij s (mapEdge f e)]
  have : mapEdge g (mapEdge f e) = e := by
    cases e; simp [mapEdge, hbij.1]
  rw [this]

theorem Iso.trans {s t u : State} (h1 : Iso s t) (h2 : Iso t u) : Iso s u := by
  rcases h1 with ⟨f1, g1, hb1, hm1⟩
  rcases h2 with ⟨f2, g2, hb2, hm2⟩
  refine ⟨fun x => f2 (f1 x), fun y => g1 (g2 y), hb1.comp hb2, ?_⟩
  rw [mapState_comp]
  exact multisetEq_trans (mapState_multisetEq hb2 hm1) hm2

theorem iso_of_multisetEq {s t : State} (h : MultisetEq s t) : Iso s t :=
  ⟨id, id, ⟨fun _ => rfl, fun _ => rfl⟩, by rw [mapState_id]; exact h⟩

/-! ### 4. Finite Permutation Tables → Total Bijections on ℕ -/

def applyPerm (perm : List Nat) (x : Nat) : Nat :=
  match perm[x]? with
  | some y => y
  | none => x

def checkBijection (perm inv : List Nat) : Bool :=
  perm.length == inv.length &&
  (List.range perm.length).all (fun i =>
    let y := applyPerm perm i
    let z := applyPerm inv i
    y < perm.length && applyPerm inv y == i &&
    z < perm.length && applyPerm perm z == i)

theorem applyPerm_ge {perm : List Nat} {x : Nat} (hx : perm.length ≤ x) :
    applyPerm perm x = x := by
  unfold applyPerm
  have hnone : perm[x]? = none := List.getElem?_eq_none hx
  rw [hnone]

theorem checkBijection_sound (perm inv : List Nat) (h : checkBijection perm inv = true) :
    IsBij (applyPerm perm) (applyPerm inv) := by
  unfold checkBijection at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
             decide_eq_true_eq] at h
  rcases h with ⟨hlen, hall⟩
  constructor
  · intro x
    by_cases hx : x < perm.length
    · exact (hall x hx).1.1.2
    · have hge : perm.length ≤ x := Nat.le_of_not_lt hx
      rw [applyPerm_ge hge, applyPerm_ge (by omega)]
  · intro y
    by_cases hy : y < perm.length
    · exact (hall y hy).2
    · have hge : perm.length ≤ y := Nat.le_of_not_lt hy
      have hge_inv : inv.length ≤ y := by omega
      rw [applyPerm_ge hge_inv, applyPerm_ge hge]

theorem iso_of_perm (perm inv : List Nat) (s t : State)
    (hbij : checkBijection perm inv = true)
    (heq : sortState (mapState (applyPerm perm) s) = sortState t) :
    Iso s t :=
  ⟨applyPerm perm, applyPerm inv, checkBijection_sound perm inv hbij,
   (sortState_eq_iff_multisetEq _ _).mp heq⟩

/-! ### 5. Active Vertices, Degree Profile, and WL-1 Invariants -/

def dedupSorted : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: ys => if x == y then dedupSorted (y :: ys) else x :: dedupSorted (y :: ys)

theorem mem_dedupSorted (z : Nat) :
    ∀ xs : List Nat, z ∈ dedupSorted xs ↔ z ∈ xs
  | [] => by simp [dedupSorted]
  | [x] => by simp [dedupSorted]
  | x :: y :: ys => by
    unfold dedupSorted
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte, mem_dedupSorted z (x :: ys), List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with rfl | h'; exact Or.inl rfl; exact h'
    · have hxyb : (x == y) = false := beq_false_of_ne hxy
      simp only [hxyb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedupSorted z (y :: ys)]

theorem dedupSorted_strict_lt :
    ∀ xs : List Nat, IsSorted LinOrd.le xs →
      ∀ x ys, dedupSorted xs = x :: ys → ∀ z ∈ ys, x < z
  | [], _, _, _, h => by simp [dedupSorted] at h
  | [a], _, x, ys, h => by
    simp [dedupSorted] at h
    rcases h with ⟨rfl, rfl⟩
    intro z hz; cases hz
  | a :: b :: bs, ⟨hab, hrest⟩, x, ys, h => by
    unfold dedupSorted at h
    by_cases heq : a = b
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at h
      exact dedupSorted_strict_lt (a :: bs) hrest x ys h
    · have hneq : (a == b) = false := beq_false_of_ne heq
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      intro z hz
      have hz_mem : z ∈ b :: bs := (mem_dedupSorted z (b :: bs)).mp hz
      have hab_le : a ≤ b := by
        simpa [LinOrd.le] using hab
      have hab_lt : a < b := Nat.lt_of_le_of_ne hab_le heq
      simp only [List.mem_cons] at hz_mem
      rcases hz_mem with rfl | hmem
      · exact hab_lt
      · have hbz : b ≤ z := by
          have := isSorted_head_le_all b bs hrest z hmem
          simpa [LinOrd.le] using this
        omega

theorem dedupSorted_nodup :
    ∀ xs : List Nat, IsSorted LinOrd.le xs → (dedupSorted xs).Nodup
  | [], _ => List.nodup_nil
  | [a], _ => by simp [dedupSorted]
  | a :: b :: bs, h => by
    unfold dedupSorted
    by_cases heq : a = b
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact dedupSorted_nodup (a :: bs) (isSorted_tail _ h)
    · have hneq : (a == b) = false := beq_false_of_ne heq
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, dedupSorted_nodup (b :: bs) (isSorted_tail _ h)⟩
      intro hmem
      have hlt := dedupSorted_strict_lt (a :: b :: bs) h a (dedupSorted (b :: bs))
        (by simp [dedupSorted, hneq]) a hmem
      omega

theorem nodup_map_of_injective {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ xs : List α, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_injective hinj xs h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have hxy : y = x := hinj y x hfy
    subst hxy
    exact h.1 hy

def rawVerts (s : State) : List Nat :=
  s.flatMap fun e => [e.1, e.2]

def activeVerts (s : State) : List Nat :=
  dedupSorted (sortNat (rawVerts s))

def IsActive (s : State) (v : Nat) : Prop :=
  ∃ e ∈ s, e.1 = v ∨ e.2 = v

theorem mem_activeVerts (s : State) (v : Nat) :
    v ∈ activeVerts s ↔ IsActive s v := by
  unfold activeVerts sortNat rawVerts IsActive
  rw [mem_dedupSorted, mem_sortBy, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    exact ⟨e, he, hv.imp Eq.symm Eq.symm⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, he, by simp [hv.imp Eq.symm Eq.symm]⟩

theorem activeVerts_nodup (s : State) : (activeVerts s).Nodup :=
  dedupSorted_nodup _ (sortBy_sorted _)

theorem nodup_count_eq_of_mem_iff {α : Type} [DecidableEq α]
    {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) :
    ∀ a, xs.count a = ys.count a := by
  intro a
  by_cases ha : a ∈ xs
  · have ha' : a ∈ ys := (hiff a).mp ha
    simp [List.Nodup.count hx, List.Nodup.count hy, ha, ha']
  · have ha' : a ∉ ys := fun h => ha ((hiff a).mpr h)
    simp [List.Nodup.count hx, List.Nodup.count hy, ha, ha']

abbrev DegTriple := Nat × Nat × Nat

def outdeg (s : State) (v : Nat) : Nat := s.countP (fun e => e.1 == v)
def indeg (s : State) (v : Nat) : Nat := s.countP (fun e => e.2 == v)
def selfLoops (s : State) (v : Nat) : Nat := s.countP (fun e => e.1 == v && e.2 == v)
def degTriple (s : State) (v : Nat) : DegTriple := (outdeg s v, indeg s v, selfLoops s v)

def degProfile (s : State) : List DegTriple :=
  sortBy LinOrd.le ((activeVerts s).map (degTriple s))

theorem degTriple_multisetEq {s t : State} (h : MultisetEq s t) (v : Nat) :
    degTriple s v = degTriple t v := by
  unfold degTriple outdeg indeg selfLoops
  rw [multisetEq_countP h, multisetEq_countP h, multisetEq_countP h]

theorem degTriple_mapState {f g : Nat → Nat} (hb : IsBij f g) (s : State) (v : Nat) :
    degTriple (mapState f s) (f v) = degTriple s v := by
  unfold degTriple outdeg indeg selfLoops mapState
  simp only [List.countP_map]
  have h1 : ((fun e : Edge => e.1 == f v) ∘ mapEdge f) = (fun e : Edge => e.1 == v) := by
    funext e; exact hb.beq_eq e.1 v
  have h2 : ((fun e : Edge => e.2 == f v) ∘ mapEdge f) = (fun e : Edge => e.2 == v) := by
    funext e; exact hb.beq_eq e.2 v
  have h3 : ((fun e : Edge => e.1 == f v && e.2 == f v) ∘ mapEdge f) =
            (fun e : Edge => e.1 == v && e.2 == v) := by
    funext e; dsimp only [Function.comp, mapEdge]; rw [hb.beq_eq e.1 v, hb.beq_eq e.2 v]
  rw [h1, h2, h3]

theorem activeVerts_mapState_perm {f g : Nat → Nat} (hb : IsBij f g) (s : State) :
    ((activeVerts s).map f).Perm (activeVerts (mapState f s)) := by
  apply List.perm_iff_count.mpr
  apply nodup_count_eq_of_mem_iff
  · exact nodup_map_of_injective (fun _ _ h => hb.injective h) _ (activeVerts_nodup s)
  · exact activeVerts_nodup (mapState f s)
  · intro u
    rw [List.mem_map, mem_activeVerts]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_activeVerts] at hv
      rcases hv with ⟨e, he, hve⟩
      refine ⟨mapEdge f e, List.mem_map_of_mem he, ?_⟩
      rcases hve with h1 | h2
      · exact Or.inl (by simp [mapEdge, h1])
      · exact Or.inr (by simp [mapEdge, h2])
    · rintro ⟨e', he', hue⟩
      simp only [mapState, List.mem_map] at he'
      rcases he' with ⟨e, he, rfl⟩
      refine ⟨g u, ?_, hb.2 u⟩
      rw [mem_activeVerts]
      refine ⟨e, he, ?_⟩
      rcases hue with h1 | h2
      · exact Or.inl (by simp [mapEdge] at h1; rw [← h1, hb.1])
      · exact Or.inr (by simp [mapEdge] at h2; rw [← h2, hb.1])

theorem iso_degProfile_eq {s t : State} (h : Iso s t) : degProfile s = degProfile t := by
  rcases h with ⟨f, g, hb, hm⟩
  unfold degProfile
  rw [sortBy_eq_iff_count_eq]
  have h1 : (activeVerts s).map (degTriple s) =
            ((activeVerts s).map f).map (degTriple (mapState f s)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    exact (degTriple_mapState hb s v).symm
  have h2 : ((activeVerts s).map f).Perm (activeVerts (mapState f s)) :=
    activeVerts_mapState_perm hb s
  have h3 : (activeVerts (mapState f s)).Perm (activeVerts t) := by
    apply List.perm_iff_count.mpr
    apply nodup_count_eq_of_mem_iff (activeVerts_nodup _) (activeVerts_nodup _)
    intro v
    rw [mem_activeVerts, mem_activeVerts]
    constructor
    · rintro ⟨e, he, hv⟩; exact ⟨e, (multisetEq_mem hm e).mp he, hv⟩
    · rintro ⟨e, he, hv⟩; exact ⟨e, (multisetEq_mem hm e).mpr he, hv⟩
  have h4 : (((activeVerts s).map f).map (degTriple (mapState f s))).Perm
            ((activeVerts t).map (degTriple (mapState f s))) :=
    (h2.trans h3).map _
  have h5 : (activeVerts t).map (degTriple (mapState f s)) = (activeVerts t).map (degTriple t) := by
    apply List.map_congr_left
    intro v _
    exact degTriple_multisetEq hm v
  rw [h1, ← h5]
  intro z
  exact @List.Perm.count_eq _ instBEqOfDecidableEq _ _ h4 z

theorem not_iso_of_degProfile_ne {s t : State} (h : (degProfile s != degProfile t) = true) :
    ¬ Iso s t := by
  intro hiso
  have heq := iso_degProfile_eq hiso
  simp [heq] at h

/-! ### 5b. 1-Hop Weisfeiler–Lehman (WL-1) Signature Invariant -/

abbrev WL1Tag := DegTriple × List DegTriple × List DegTriple

def outNbrDegs (s : State) (v : Nat) : List DegTriple :=
  sortBy LinOrd.le ((s.filter (fun e => e.1 == v)).map (fun e => degTriple s e.2))

def inNbrDegs (s : State) (v : Nat) : List DegTriple :=
  sortBy LinOrd.le ((s.filter (fun e => e.2 == v)).map (fun e => degTriple s e.1))

def wl1Tag (s : State) (v : Nat) : WL1Tag :=
  (degTriple s v, outNbrDegs s v, inNbrDegs s v)

def wl1Profile (s : State) : List WL1Tag :=
  sortBy LinOrd.le ((activeVerts s).map (wl1Tag s))

theorem outNbrDegs_multisetEq {s t : State} (h : MultisetEq s t) (v : Nat) :
    outNbrDegs s v = outNbrDegs t v := by
  unfold outNbrDegs
  have hp : s.Perm t := List.perm_iff_count.mpr h
  have hf : (s.filter (fun e => e.1 == v)).Perm (t.filter (fun e => e.1 == v)) := hp.filter _
  have hm : ((s.filter (fun e => e.1 == v)).map (fun e => degTriple s e.2)) =
            ((s.filter (fun e => e.1 == v)).map (fun e => degTriple t e.2)) := by
    apply List.map_congr_left; intro e _; exact degTriple_multisetEq h e.2
  rw [hm, sortBy_eq_iff_count_eq]
  exact fun z => (hf.map (fun e => degTriple t e.2)).count_eq z

theorem inNbrDegs_multisetEq {s t : State} (h : MultisetEq s t) (v : Nat) :
    inNbrDegs s v = inNbrDegs t v := by
  unfold inNbrDegs
  have hp : s.Perm t := List.perm_iff_count.mpr h
  have hf : (s.filter (fun e => e.2 == v)).Perm (t.filter (fun e => e.2 == v)) := hp.filter _
  have hm : ((s.filter (fun e => e.2 == v)).map (fun e => degTriple s e.1)) =
            ((s.filter (fun e => e.2 == v)).map (fun e => degTriple t e.1)) := by
    apply List.map_congr_left; intro e _; exact degTriple_multisetEq h e.1
  rw [hm, sortBy_eq_iff_count_eq]
  exact fun z => (hf.map (fun e => degTriple t e.1)).count_eq z

theorem wl1Tag_multisetEq {s t : State} (h : MultisetEq s t) (v : Nat) :
    wl1Tag s v = wl1Tag t v := by
  unfold wl1Tag
  rw [degTriple_multisetEq h v, outNbrDegs_multisetEq h v, inNbrDegs_multisetEq h v]

theorem outNbrDegs_mapState {f g : Nat → Nat} (hb : IsBij f g) (s : State) (v : Nat) :
    outNbrDegs (mapState f s) (f v) = outNbrDegs s v := by
  unfold outNbrDegs mapState
  rw [List.filter_map, List.map_map]
  have hfilt : ((fun e : Edge => e.1 == f v) ∘ mapEdge f) = (fun e : Edge => e.1 == v) := by
    funext e; exact hb.beq_eq e.1 v
  have hcomp : ((fun e : Edge => degTriple (s.map (mapEdge f)) e.2) ∘ mapEdge f) =
               (fun e : Edge => degTriple s e.2) := by
    funext e; exact degTriple_mapState hb s e.2
  rw [hfilt, hcomp]

theorem inNbrDegs_mapState {f g : Nat → Nat} (hb : IsBij f g) (s : State) (v : Nat) :
    inNbrDegs (mapState f s) (f v) = inNbrDegs s v := by
  unfold inNbrDegs mapState
  rw [List.filter_map, List.map_map]
  have hfilt : ((fun e : Edge => e.2 == f v) ∘ mapEdge f) = (fun e : Edge => e.2 == v) := by
    funext e; exact hb.beq_eq e.2 v
  have hcomp : ((fun e : Edge => degTriple (s.map (mapEdge f)) e.1) ∘ mapEdge f) =
               (fun e : Edge => degTriple s e.1) := by
    funext e; exact degTriple_mapState hb s e.1
  rw [hfilt, hcomp]

theorem wl1Tag_mapState {f g : Nat → Nat} (hb : IsBij f g) (s : State) (v : Nat) :
    wl1Tag (mapState f s) (f v) = wl1Tag s v := by
  unfold wl1Tag
  rw [degTriple_mapState hb s v, outNbrDegs_mapState hb s v, inNbrDegs_mapState hb s v]

theorem iso_wl1Profile_eq {s t : State} (h : Iso s t) : wl1Profile s = wl1Profile t := by
  rcases h with ⟨f, g, hb, hm⟩
  unfold wl1Profile
  rw [sortBy_eq_iff_count_eq]
  have h1 : (activeVerts s).map (wl1Tag s) =
            ((activeVerts s).map f).map (wl1Tag (mapState f s)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    exact (wl1Tag_mapState hb s v).symm
  have h2 := activeVerts_mapState_perm hb s
  have h3 : (activeVerts (mapState f s)).Perm (activeVerts t) := by
    apply List.perm_iff_count.mpr
    apply nodup_count_eq_of_mem_iff (activeVerts_nodup _) (activeVerts_nodup _)
    intro v
    rw [mem_activeVerts, mem_activeVerts]
    constructor
    · rintro ⟨e, he, hv⟩; exact ⟨e, (multisetEq_mem hm e).mp he, hv⟩
    · rintro ⟨e, he, hv⟩; exact ⟨e, (multisetEq_mem hm e).mpr he, hv⟩
  have h4 := (h2.trans h3).map (wl1Tag (mapState f s))
  have h5 : (activeVerts t).map (wl1Tag (mapState f s)) = (activeVerts t).map (wl1Tag t) := by
    apply List.map_congr_left
    intro v _
    exact wl1Tag_multisetEq hm v
  rw [h1, ← h5]
  intro z
  exact @List.Perm.count_eq _ instBEqOfDecidableEq _ _ h4 z

theorem not_iso_of_wl1Profile_ne {s t : State} (h : (wl1Profile s != wl1Profile t) = true) :
    ¬ Iso s t := by
  intro hiso
  have heq := iso_wl1Profile_eq hiso
  simp [heq] at h

/-! ### 6. Wolfram-Model / DPO Injective-Matching Multiset Rewrite Semantics -/

structure Rule where
  lhs : List Edge
  rhs : List Edge
  deriving Repr, DecidableEq

def sideVars (es : List Edge) : List Nat :=
  dedupSorted (sortNat (rawVerts es))

def ruleAllVars (r : Rule) : List Nat :=
  dedupSorted (sortNat (rawVerts r.lhs ++ rawVerts r.rhs))

def ruleFreshVars (r : Rule) : List Nat :=
  (sideVars r.rhs).filter (fun v => !(sideVars r.lhs).contains v)

/-- Syntactic D1 invertibility (`DEFINITIONS.md`): every LHS pattern variable
    remains addressable on the RHS (`vars(LHS) ⊆ vars(RHS)`). -/
def IsSyntacticD1 (r : Rule) : Prop :=
  ∀ v ∈ sideVars r.lhs, v ∈ sideVars r.rhs

def checkSyntacticD1 (r : Rule) : Bool :=
  (sideVars r.lhs).all (fun v => (sideVars r.rhs).contains v)

theorem checkSyntacticD1_iff (r : Rule) : checkSyntacticD1 r = true ↔ IsSyntacticD1 r := by
  unfold checkSyntacticD1 IsSyntacticD1
  simp [List.all_eq_true]

def removeIndices (s : State) (used : List Nat) : State :=
  (s.zipIdx).filterMap (fun (e, j) => if used.contains j then none else some e)

/-- One concrete Wolfram-model / DPO multiset rewrite application:
    - `used` picks distinct edge indices in `s` matching `r.lhs`
    - `bind` is injective on all pattern variables `vars(LHS) ∪ vars(RHS)`
    - every fresh RHS variable binds to a vertex not active in `s`
    - the resulting edge multiset equals `removeIndices s used ++ r.rhs.map (mapEdge bind)`. -/
def ConcreteStep (r : Rule) (s t : State) : Prop :=
  ∃ (used : List Nat) (bind : Nat → Nat),
    used.length = r.lhs.length ∧
    used.Nodup ∧
    (∀ i ∈ used, i < s.length) ∧
    (∀ (k idx : Nat) (pat : Edge), used[k]? = some idx → r.lhs[k]? = some pat →
      s[idx]? = some (mapEdge bind pat)) ∧
    (∀ u ∈ ruleAllVars r, ∀ v ∈ ruleAllVars r, bind u = bind v → u = v) ∧
    (∀ v ∈ ruleFreshVars r, ¬ IsActive s (bind v)) ∧
    MultisetEq (removeIndices s used ++ r.rhs.map (mapEdge bind)) t

/-- One-step rewriting modulo isomorphism (`[s] → [t]`). -/
def StepIso (r : Rule) (s t : State) : Prop :=
  ∃ t', ConcreteStep r s t' ∧ Iso t' t

/-- Exact `k`-step rewriting modulo isomorphism. -/
inductive MultiStepIso (r : Rule) : Nat → State → State → Prop where
  | zero (s t : State) : Iso s t → MultiStepIso r 0 s t
  | succ {k : Nat} {s m t : State} : StepIso r s m → MultiStepIso r k m t → MultiStepIso r (k + 1) s t

/-! ### 7. Decidable Witness Checker for `ConcreteStep` and `StepIso` -/

def lookupBind (bindTbl : List (Nat × Nat)) (v : Nat) : Nat :=
  match bindTbl.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => v

def listNodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupBool xs

theorem not_mem_of_contains_false {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (h : xs.contains x = false) : x ∉ xs := by
  intro hmem
  have ht : xs.contains x = true := List.contains_iff_mem.mpr hmem
  rw [h] at ht
  cases ht

theorem listNodupBool_sound : ∀ xs : List Nat, listNodupBool xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold listNodupBool at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨not_mem_of_contains_false h.1, listNodupBool_sound xs h.2⟩

def checkConcreteStep (r : Rule) (s t : State) (used : List Nat) (bindTbl : List (Nat × Nat)) : Bool :=
  let f := lookupBind bindTbl
  let allV := ruleAllVars r
  let freshV := ruleFreshVars r
  let activeS := activeVerts s
  (used.length == r.lhs.length) &&
  listNodupBool used &&
  used.all (fun i => decide (i < s.length)) &&
  (List.range r.lhs.length).all (fun k =>
    match used[k]?, r.lhs[k]? with
    | some idx, some pat => s[idx]? == some (mapEdge f pat)
    | _, _ => false) &&
  allV.all (fun u => allV.all (fun v =>
    !(f u == f v) || (u == v))) &&
  freshV.all (fun v => !(activeS.contains (f v))) &&
  (sortState (removeIndices s used ++ r.rhs.map (mapEdge f)) == sortState t)

theorem checkConcreteStep_sound (r : Rule) (s t : State) (used : List Nat)
    (bindTbl : List (Nat × Nat))
    (h : checkConcreteStep r s t used bindTbl = true) :
    ConcreteStep r s t := by
  unfold checkConcreteStep at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
             List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hlen, hnodup⟩, hlt⟩, hmatch⟩, hinj⟩, hfresh⟩, hmeq⟩
  refine ⟨used, lookupBind bindTbl, hlen, listNodupBool_sound used hnodup, hlt, ?_, ?_, ?_, ?_⟩
  · intro k idx pat huidx hpat
    have hk : k < r.lhs.length := by
      cases Nat.lt_or_ge k r.lhs.length with
      | inl hlt => exact hlt
      | inr hge =>
        have hnone : r.lhs[k]? = none := List.getElem?_eq_none hge
        rw [hnone] at hpat; cases hpat
    have hm := hmatch k hk
    rw [huidx, hpat] at hm
    simpa using hm
  · intro u hu v hv heq
    rcases hinj u hu v hv with hne | heq'
    · exact absurd heq hne
    · exact heq'
  · intro v hv hact
    exact not_mem_of_contains_false (hfresh v hv) ((mem_activeVerts s _).mpr hact)
  · exact (sortState_eq_iff_multisetEq _ _).mp hmeq

def checkStepIso (r : Rule) (s t : State) (used : List Nat)
    (bindTbl : List (Nat × Nat)) (perm inv : List Nat) : Bool :=
  let t' := removeIndices s used ++ r.rhs.map (mapEdge (lookupBind bindTbl))
  checkConcreteStep r s t' used bindTbl &&
  checkBijection perm inv &&
  (sortState (mapState (applyPerm perm) t') == sortState t)

theorem checkStepIso_sound (r : Rule) (s t : State) (used : List Nat)
    (bindTbl : List (Nat × Nat)) (perm inv : List Nat)
    (h : checkStepIso r s t used bindTbl perm inv = true) :
    StepIso r s t := by
  unfold checkStepIso at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hstep, hbij⟩, heq⟩
  exact ⟨_, checkConcreteStep_sound r s _ used bindTbl hstep,
         iso_of_perm perm inv _ t hbij heq⟩

/-! ### 8. Structural Invariants, Isomorphism Transport, D3, Global Semantic D1, & Unconditional Independence -/

theorem multisetEq_perm {s t : State} (h : MultisetEq s t) : s.Perm t :=
  List.perm_iff_count.mpr h

theorem perm_multisetEq {s t : State} (h : s.Perm t) : MultisetEq s t :=
  List.perm_iff_count.mp h

theorem iso_length_eq {s t : State} (h : Iso s t) : s.length = t.length := by
  rcases h with ⟨f, _, _, hm⟩
  have hp := (multisetEq_perm hm).length_eq
  simpa [mapState] using hp

theorem iso_activeVerts_length_eq {s t : State} (h : Iso s t) :
    (activeVerts s).length = (activeVerts t).length := by
  rcases h with ⟨f, g, hb, hm⟩
  have h1 := (activeVerts_mapState_perm hb s).length_eq
  have h2 : (activeVerts (mapState f s)).Perm (activeVerts t) := by
    apply List.perm_iff_count.mpr
    apply nodup_count_eq_of_mem_iff (activeVerts_nodup _) (activeVerts_nodup _)
    intro v
    rw [mem_activeVerts, mem_activeVerts]
    constructor
    · rintro ⟨e, he, hv⟩; exact ⟨e, (multisetEq_mem hm e).mp he, hv⟩
    · rintro ⟨e, he, hv⟩; exact ⟨e, (multisetEq_mem hm e).mpr he, hv⟩
  have h3 := h2.length_eq
  rw [List.length_map] at h1
  omega

theorem list_filter_split_perm {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs
  | [] => List.Perm.refl []
  | x :: xs => by
    have ih := list_filter_split_perm p xs
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons x)

theorem zipIdx_nodup_aux {α : Type} : ∀ (xs : List α) (base : Nat), (xs.zipIdx base).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, base => by
    simp only [List.zipIdx_cons, List.nodup_cons]
    refine ⟨?_, zipIdx_nodup_aux xs (base + 1)⟩
    intro hm
    have := List.mem_zipIdx hm
    omega

theorem zipIdx_nodup {α : Type} (xs : List α) : xs.zipIdx.Nodup :=
  zipIdx_nodup_aux xs 0

theorem mem_zipIdx_iff {α : Type} (xs : List α) (e : α) (i : Nat) :
    (e, i) ∈ xs.zipIdx ↔ i < xs.length ∧ xs[i]? = some e := by
  constructor
  · intro h
    have hmem := List.mem_zipIdx h
    have hlt : i < xs.length := by omega
    refine ⟨hlt, ?_⟩
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    simpa using hmem.2.2.symm
  · rintro ⟨hlt, hget⟩
    have hz : i < xs.zipIdx.length := by simp [hlt]
    have h1 : xs.zipIdx[i]'hz = (xs[i]'hlt, i) := by simp
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    rw [← hget, ← h1]
    exact List.getElem_mem hz

theorem removeIndices_eq_filter_map (s : State) (used : List Nat) :
    removeIndices s used = ((s.zipIdx).filter (fun p => !used.contains p.2)).map Prod.fst := by
  unfold removeIndices
  generalize s.zipIdx = zs
  induction zs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨e, j⟩
    simp only [List.filterMap_cons, List.filter_cons]
    cases h : used.contains j with
    | true => simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact ih
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons]; exact congrArg (List.cons e) ih

theorem removeIndices_perm_split (s : State) (used : List Nat)
    (hnd : used.Nodup) (hlt : ∀ i ∈ used, i < s.length) :
    (removeIndices s used ++ used.filterMap (fun i => s[i]?)).Perm s := by
  have hsplit := list_filter_split_perm (fun p : Edge × Nat => !used.contains p.2) s.zipIdx
  have h1 : ((s.zipIdx).filter (fun p => !(!used.contains p.2))) =
            (s.zipIdx).filter (fun p => used.contains p.2) := by
    congr 1; funext p; simp
  rw [h1] at hsplit
  have hmap := hsplit.map Prod.fst
  rw [List.map_append, ← removeIndices_eq_filter_map] at hmap
  have hzip_fst : (s.zipIdx).map Prod.fst = s := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  rw [hzip_fst] at hmap
  -- Show `((s.zipIdx).filter (fun p => used.contains p.2))` is a permutation of `used.filterMap (fun i => s[i]?.map (·, i))`
  let lhsPairs := (s.zipIdx).filter (fun p => used.contains p.2)
  let rhsPairs := used.filterMap (fun i => s[i]?.map (fun e => (e, i)))
  have hl_nd : lhsPairs.Nodup := (zipIdx_nodup s).filter _
  have hr_nd : rhsPairs.Nodup := by
    suffices ∀ (us : List Nat), us.Nodup → (us.filterMap (fun i => s[i]?.map (fun e => (e, i)))).Nodup from
      this used hnd
    intro us
    induction us with
    | nil => intro _; exact List.nodup_nil
    | cons u us ih =>
      intro hnd_u
      rw [List.nodup_cons] at hnd_u
      cases hget : s[u]? with
      | none =>
        simp only [List.filterMap_cons, hget, Option.map_none]
        exact ih hnd_u.2
      | some e =>
        simp only [List.filterMap_cons, hget, Option.map_some, List.nodup_cons]
        refine ⟨?_, ih hnd_u.2⟩
        intro hm
        rw [List.mem_filterMap] at hm
        rcases hm with ⟨v, hv, hopt⟩
        cases hgv : s[v]? with
        | none => simp [hgv] at hopt
        | some ev =>
          simp only [hgv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hopt
          rcases hopt with ⟨_, heq⟩
          subst heq
          exact hnd_u.1 hv
  have hpair_perm : lhsPairs.Perm rhsPairs := by
    apply List.perm_iff_count.mpr
    apply nodup_count_eq_of_mem_iff hl_nd hr_nd
    intro ⟨e, i⟩
    simp only [lhsPairs, rhsPairs, List.mem_filter, List.contains_iff_mem, mem_zipIdx_iff, List.mem_filterMap]
    constructor
    · rintro ⟨⟨_, hget⟩, hiu⟩
      exact ⟨i, hiu, by simp [hget]⟩
    · rintro ⟨j, hju, hopt⟩
      cases hgj : s[j]? with
      | none => simp [hgj] at hopt
      | some ej =>
        simp only [hgj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hopt
        rcases hopt with ⟨rfl, rfl⟩
        exact ⟨⟨hlt j hju, hgj⟩, hju⟩
  have hr_fst : rhsPairs.map Prod.fst = used.filterMap (fun i => s[i]?) := by
    unfold rhsPairs
    clear hl_nd hr_nd hpair_perm hlt hnd hmap hsplit h1
    induction used with
    | nil => rfl
    | cons u us ih =>
      cases hget : s[u]? with
      | none => simp [hget, ih]
      | some e => simp [hget, ih]
  have hfst_perm : (lhsPairs.map Prod.fst).Perm (used.filterMap (fun i => s[i]?)) := by
    rw [← hr_fst]; exact hpair_perm.map Prod.fst
  exact ((List.Perm.refl _).append hfst_perm.symm).trans hmap

theorem filterMap_match_eq (s : State) (used : List Nat) (lhs : List Edge) (bind : Nat → Nat)
    (hlen : used.length = lhs.length)
    (hmatch : ∀ (k idx : Nat) (pat : Edge), used[k]? = some idx → lhs[k]? = some pat →
      s[idx]? = some (mapEdge bind pat)) :
    used.filterMap (fun i => s[i]?) = lhs.map (mapEdge bind) := by
  induction used generalizing lhs with
  | nil =>
    cases lhs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons idx us ih =>
    cases lhs with
    | nil => simp at hlen
    | cons pat pats =>
      have h0 : s[idx]? = some (mapEdge bind pat) := hmatch 0 idx pat rfl rfl
      simp only [List.filterMap_cons, h0, List.map_cons]
      congr 1
      exact ih pats (by simp at hlen; omega) (fun k j p hj hp => hmatch (k + 1) j p hj hp)

theorem concreteStep_lhs_split {r : Rule} {s : State} {used : List Nat} {bind : Nat → Nat}
    (hlen : used.length = r.lhs.length) (hnd : used.Nodup) (hlt : ∀ i ∈ used, i < s.length)
    (hmatch : ∀ (k idx : Nat) (pat : Edge), used[k]? = some idx → r.lhs[k]? = some pat →
      s[idx]? = some (mapEdge bind pat)) :
    (removeIndices s used ++ r.lhs.map (mapEdge bind)).Perm s := by
  rw [← filterMap_match_eq s used r.lhs bind hlen hmatch]
  exact removeIndices_perm_split s used hnd hlt

theorem concreteStep_length {r : Rule} {s t : State} (h : ConcreteStep r s t) :
    t.length + r.lhs.length = s.length + r.rhs.length := by
  rcases h with ⟨used, bind, hlen, hnd, hlt, hmatch, _, _, hmeq⟩
  have h1 := (concreteStep_lhs_split hlen hnd hlt hmatch).length_eq
  have h2 := (multisetEq_perm hmeq).length_eq
  rw [List.length_append, List.length_map] at h1 h2
  omega

theorem stepIso_length {r : Rule} {s t : State} (h : StepIso r s t) :
    t.length + r.lhs.length = s.length + r.rhs.length := by
  rcases h with ⟨t', hstep, hiso⟩
  have h1 := concreteStep_length hstep
  have h2 := iso_length_eq hiso
  omega

theorem multiStepIso_strict_edge_growth {r : Rule} (hgrow : r.lhs.length < r.rhs.length) :
    ∀ {k : Nat} {s t : State}, 1 ≤ k → MultiStepIso r k s t → s.length < t.length
  | 0, _, _, hk, _ => by omega
  | 1, s, t, _, .succ hstep (.zero _ _ hiso) => by
    have h1 := stepIso_length hstep
    have h2 := iso_length_eq hiso
    omega
  | k + 2, s, t, _, .succ hstep hrest => by
    have h1 := stepIso_length hstep
    have h2 := multiStepIso_strict_edge_growth hgrow (by omega) hrest
    omega

theorem mem_sideVars (es : List Edge) (v : Nat) :
    v ∈ sideVars es ↔ ∃ e ∈ es, e.1 = v ∨ e.2 = v := by
  unfold sideVars sortNat rawVerts
  rw [mem_dedupSorted, mem_sortBy, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    exact ⟨e, he, hv.imp Eq.symm Eq.symm⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, he, by simp [hv.imp Eq.symm Eq.symm]⟩

theorem mem_ruleAllVars (r : Rule) (v : Nat) :
    v ∈ ruleAllVars r ↔ v ∈ sideVars r.lhs ∨ v ∈ sideVars r.rhs := by
  unfold ruleAllVars sideVars sortNat
  simp only [mem_dedupSorted, mem_sortBy, List.mem_append]

theorem mem_ruleFreshVars (r : Rule) (v : Nat) :
    v ∈ ruleFreshVars r ↔ v ∈ sideVars r.rhs ∧ v ∉ sideVars r.lhs := by
  unfold ruleFreshVars
  simp only [List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨hr, hnl⟩
    exact ⟨hr, not_mem_of_contains_false hnl⟩
  · rintro ⟨hr, hnl⟩
    refine ⟨hr, ?_⟩
    cases hc : (sideVars r.lhs).contains v with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hnl

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x List.mem_cons_self
    rcases List.append_of_mem hx with ⟨pre, post, rfl⟩
    have hsub' : ∀ a ∈ xs, a ∈ pre ++ post := by
      intro a ha
      have ham := hsub a (List.mem_cons_of_mem x ha)
      simp only [List.mem_append, List.mem_cons] at ham ⊢
      rcases ham with hp | rfl | hq
      · exact Or.inl hp
      · exact absurd ha hnd.1
      · exact Or.inr hq
    have ih := nodup_length_le_of_subset xs (pre ++ post) hnd.2 hsub'
    simp only [List.length_cons, List.length_append] at ih ⊢
    omega

theorem concreteStep_activeVerts_subset {r : Rule} {s t : State}
    (hd1 : IsSyntacticD1 r) (hstep : ConcreteStep r s t) :
    ∀ v ∈ activeVerts s, v ∈ activeVerts t := by
  rcases hstep with ⟨used, bind, hlen, hnd, hlt, hmatch, _, _, hmeq⟩
  have hsplit := concreteStep_lhs_split hlen hnd hlt hmatch
  intro v hv
  rw [mem_activeVerts] at hv ⊢
  rcases hv with ⟨e, he, hve⟩
  have he_split : e ∈ removeIndices s used ++ r.lhs.map (mapEdge bind) := hsplit.symm.subset he
  rw [List.mem_append] at he_split
  rcases he_split with hkeep | hlhs
  · exact ⟨e, (multisetEq_mem hmeq e).mp (List.mem_append_left _ hkeep), hve⟩
  · rw [List.mem_map] at hlhs
    rcases hlhs with ⟨pat, hpat, rfl⟩
    have hx : (if bind pat.1 = v then pat.1 else pat.2) ∈ sideVars r.lhs ∧
              bind (if bind pat.1 = v then pat.1 else pat.2) = v := by
      rcases hve with h1 | h2
      · simp only [mapEdge] at h1
        simp only [h1, ↓reduceIte]
        exact ⟨(mem_sideVars r.lhs pat.1).mpr ⟨pat, hpat, Or.inl rfl⟩, trivial⟩
      · simp only [mapEdge] at h2
        by_cases h1 : bind pat.1 = v
        · simp only [h1, ↓reduceIte]
          exact ⟨(mem_sideVars r.lhs pat.1).mpr ⟨pat, hpat, Or.inl rfl⟩, trivial⟩
        · simp only [h1, ↓reduceIte]
          exact ⟨(mem_sideVars r.lhs pat.2).mpr ⟨pat, hpat, Or.inr rfl⟩, h2⟩
    have hxr : (if bind pat.1 = v then pat.1 else pat.2) ∈ sideVars r.rhs := hd1 _ hx.1
    rcases (mem_sideVars r.rhs _).mp hxr with ⟨rpat, hrpat, hrve⟩
    refine ⟨mapEdge bind rpat,
            (multisetEq_mem hmeq _).mp (List.mem_append_right _ (List.mem_map_of_mem hrpat)), ?_⟩
    rcases hrve with h1 | h2
    · exact Or.inl (by simp [mapEdge, h1, hx.2])
    · exact Or.inr (by simp [mapEdge, h2, hx.2])

theorem concreteStep_activeVerts_strict_lt {r : Rule} {s t : State}
    (hd1 : IsSyntacticD1 r) (hfresh : ruleFreshVars r ≠ []) (hstep : ConcreteStep r s t) :
    (activeVerts s).length < (activeVerts t).length := by
  have hsub := concreteStep_activeVerts_subset hd1 hstep
  rcases hstep with ⟨used, bind, _, _, _, _, _, hfr, hmeq⟩
  cases hfl : ruleFreshVars r with
  | nil => exact absurd hfl hfresh
  | cons w ws =>
    have hw_fr : w ∈ ruleFreshVars r := by rw [hfl]; exact List.mem_cons_self
    have hw_not_s : bind w ∉ activeVerts s := fun hm =>
      hfr w hw_fr ((mem_activeVerts s _).mp hm)
    have hw_rhs : w ∈ sideVars r.rhs := ((mem_ruleFreshVars r w).mp hw_fr).1
    have hw_in_t : bind w ∈ activeVerts t := by
      rcases (mem_sideVars r.rhs w).mp hw_rhs with ⟨rpat, hrpat, hrve⟩
      rw [mem_activeVerts]
      refine ⟨mapEdge bind rpat,
              (multisetEq_mem hmeq _).mp (List.mem_append_right _ (List.mem_map_of_mem hrpat)), ?_⟩
      rcases hrve with h1 | h2
      · exact Or.inl (by simp [mapEdge, h1])
      · exact Or.inr (by simp [mapEdge, h2])
    have hnd_ext : (bind w :: activeVerts s).Nodup :=
      List.nodup_cons.mpr ⟨hw_not_s, activeVerts_nodup s⟩
    have hsub_ext : ∀ v ∈ bind w :: activeVerts s, v ∈ activeVerts t := by
      intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hvs
      · exact hw_in_t
      · exact hsub v hvs
    have hle := nodup_length_le_of_subset (bind w :: activeVerts s) (activeVerts t) hnd_ext hsub_ext
    simp only [List.length_cons] at hle
    omega

theorem stepIso_activeVerts_strict_lt {r : Rule} {s t : State}
    (hd1 : IsSyntacticD1 r) (hfresh : ruleFreshVars r ≠ []) (hstep : StepIso r s t) :
    (activeVerts s).length < (activeVerts t).length := by
  rcases hstep with ⟨t', hc, hiso⟩
  have h1 := concreteStep_activeVerts_strict_lt hd1 hfresh hc
  have h2 := iso_activeVerts_length_eq hiso
  omega

theorem multiStepIso_activeVerts_strict_lt {r : Rule}
    (hd1 : IsSyntacticD1 r) (hfresh : ruleFreshVars r ≠ []) :
    ∀ {k : Nat} {s t : State}, 1 ≤ k → MultiStepIso r k s t →
      (activeVerts s).length < (activeVerts t).length
  | 0, _, _, hk, _ => by omega
  | 1, s, t, _, .succ hstep (.zero _ _ hiso) => by
    have h1 := stepIso_activeVerts_strict_lt hd1 hfresh hstep
    have h2 := iso_activeVerts_length_eq hiso
    omega
  | k + 2, s, t, _, .succ hstep hrest => by
    have h1 := stepIso_activeVerts_strict_lt hd1 hfresh hstep
    have h2 := multiStepIso_activeVerts_strict_lt hd1 hfresh (by omega) hrest
    omega

/-- D3-strict census-preserving unimodularity (`RESULTS.md` / `DEFINITIONS.md`):
    Syntactic D1, edge-count preserving (`|LHS| = |RHS|`), and vertex-count preserving
    (`ruleFreshVars = []`). Proved below to preserve both `|E|` and `|V|` on every step. -/
def IsD3Strict (r : Rule) : Prop :=
  IsSyntacticD1 r ∧ r.lhs.length = r.rhs.length ∧ ruleFreshVars r = []

def checkD3Strict (r : Rule) : Bool :=
  checkSyntacticD1 r && (r.lhs.length == r.rhs.length) && (ruleFreshVars r).isEmpty

theorem checkD3Strict_iff (r : Rule) : checkD3Strict r = true ↔ IsD3Strict r := by
  unfold checkD3Strict IsD3Strict
  simp only [Bool.and_eq_true, checkSyntacticD1_iff, beq_iff_eq, List.isEmpty_iff, and_assoc]

theorem d3Strict_preserves_counts {r : Rule} {s t : State}
    (hd3 : IsD3Strict r) (hstep : StepIso r s t) :
    t.length = s.length ∧ (activeVerts t).length = (activeVerts s).length := by
  rcases hd3 with ⟨hd1, heq_len, hno_fresh⟩
  have hE : t.length = s.length := by
    have := stepIso_length hstep; omega
  rcases hstep with ⟨t', hcs, hiso⟩
  have hsub1 := concreteStep_activeVerts_subset hd1 hcs
  have hsub2 : ∀ v ∈ activeVerts t', v ∈ activeVerts s := by
    rcases hcs with ⟨used, bind, hlen, hnd, hlt, hmatch, _, _, hmeq⟩
    have hsplit := concreteStep_lhs_split hlen hnd hlt hmatch
    intro v hv
    rw [mem_activeVerts] at hv ⊢
    rcases hv with ⟨e, he, hve⟩
    have he' := (multisetEq_mem hmeq e).mpr he
    rw [List.mem_append] at he'
    rcases he' with hkeep | hrhs
    · exact ⟨e, hsplit.subset (List.mem_append_left _ hkeep), hve⟩
    · rw [List.mem_map] at hrhs
      rcases hrhs with ⟨rpat, hrpat, rfl⟩
      have hx : (if bind rpat.1 = v then rpat.1 else rpat.2) ∈ sideVars r.rhs ∧
                bind (if bind rpat.1 = v then rpat.1 else rpat.2) = v := by
        rcases hve with h1 | h2
        · simp only [mapEdge] at h1; simp only [h1, ↓reduceIte]
          exact ⟨(mem_sideVars r.rhs rpat.1).mpr ⟨rpat, hrpat, Or.inl rfl⟩, trivial⟩
        · simp only [mapEdge] at h2
          by_cases h1 : bind rpat.1 = v
          · simp only [h1, ↓reduceIte]; exact ⟨(mem_sideVars r.rhs rpat.1).mpr ⟨rpat, hrpat, Or.inl rfl⟩, trivial⟩
          · simp only [h1, ↓reduceIte]; exact ⟨(mem_sideVars r.rhs rpat.2).mpr ⟨rpat, hrpat, Or.inr rfl⟩, h2⟩
      have hxl : (if bind rpat.1 = v then rpat.1 else rpat.2) ∈ sideVars r.lhs := by
        by_cases hm : (if bind rpat.1 = v then rpat.1 else rpat.2) ∈ sideVars r.lhs
        · exact hm
        · exfalso
          have hfr : (if bind rpat.1 = v then rpat.1 else rpat.2) ∈ ruleFreshVars r :=
            (mem_ruleFreshVars r _).mpr ⟨hx.1, hm⟩
          rw [hno_fresh] at hfr; cases hfr
      rcases (mem_sideVars r.lhs _).mp hxl with ⟨lpat, hlpat, hlve⟩
      refine ⟨mapEdge bind lpat, hsplit.subset (List.mem_append_right _ (List.mem_map_of_mem hlpat)), ?_⟩
      rcases hlve with h1 | h2
      · exact Or.inl (by simp [mapEdge, h1, hx.2])
      · exact Or.inr (by simp [mapEdge, h2, hx.2])
  have hle1 := nodup_length_le_of_subset _ _ (activeVerts_nodup s) hsub1
  have hle2 := nodup_length_le_of_subset _ _ (activeVerts_nodup t') hsub2
  have hVt := iso_activeVerts_length_eq hiso
  exact ⟨hE, by omega⟩

/-- Index bijection witnessing any list permutation `xs.Perm ys`. -/
theorem perm_exists_index_bij {α : Type} :
    ∀ {xs ys : List α}, xs.Perm ys →
      ∃ (σ σinv : Nat → Nat),
        (∀ i < xs.length, σ i < ys.length ∧ σinv (σ i) = i ∧ ys[σ i]? = xs[i]?) ∧
        (∀ j < ys.length, σinv j < xs.length ∧ σ (σinv j) = j)
  | _, _, .nil => ⟨id, id, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, .cons x hp => by
    rcases perm_exists_index_bij hp with ⟨σ, σinv, h1, h2⟩
    refine ⟨fun i => match i with | 0 => 0 | k + 1 => σ k + 1,
            fun j => match j with | 0 => 0 | k + 1 => σinv k + 1, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp
      | succ k =>
        simp only [List.length_cons] at hi ⊢
        have hk := h1 k (by omega)
        refine ⟨by omega, by simp [hk.2.1], ?_⟩
        simpa using hk.2.2
    · intro j hj
      cases j with
      | zero => simp
      | succ k =>
        simp only [List.length_cons] at hj ⊢
        have hk := h2 k (by omega)
        exact ⟨by omega, by simp [hk.2]⟩
  | _, _, .swap x y l => by
    let sw : Nat → Nat := fun i => match i with | 0 => 1 | 1 => 0 | k => k
    refine ⟨sw, sw, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp [sw]
      | succ k =>
        cases k with
        | zero => simp [sw]
        | succ m =>
          simp only [List.length_cons] at hi ⊢
          refine ⟨by simp only [sw]; omega, rfl, by simp [sw]⟩
    · intro j hj
      cases j with
      | zero => simp [sw]
      | succ k =>
        cases k with
        | zero => simp [sw]
        | succ m =>
          simp only [List.length_cons] at hj ⊢
          exact ⟨by simp only [sw]; omega, rfl⟩
  | _, _, .trans hp1 hp2 => by
    rcases perm_exists_index_bij hp1 with ⟨σ1, σ1i, h1a, h1b⟩
    rcases perm_exists_index_bij hp2 with ⟨σ2, σ2i, h2a, h2b⟩
    refine ⟨fun i => σ2 (σ1 i), fun j => σ1i (σ2i j), ?_, ?_⟩
    · intro i hi
      have a1 := h1a i hi
      have a2 := h2a (σ1 i) a1.1
      exact ⟨a2.1, by dsimp only; rw [a2.2.1, a1.2.1], a2.2.2.trans a1.2.2⟩
    · intro j hj
      have b2 := h2b j hj
      have b1 := h1b (σ2i j) b2.1
      exact ⟨b1.1, by dsimp only; rw [b1.2, b2.2]⟩

theorem perm_append_left_cancel {α : Type} [DecidableEq α] {a b c : List α}
    (h : (a ++ b).Perm (a ++ c)) : b.Perm c := by
  apply List.perm_iff_count.mpr
  intro z
  have hz := @List.Perm.count_eq _ instBEqOfDecidableEq _ _ h z
  simp only [List.count_append] at hz
  omega

theorem perm_append_right_cancel {α : Type} [DecidableEq α] {a b c : List α}
    (h : (b ++ a).Perm (c ++ a)) : b.Perm c := by
  apply List.perm_iff_count.mpr
  intro z
  have hz := @List.Perm.count_eq _ instBEqOfDecidableEq _ _ h z
  simp only [List.count_append] at hz
  omega

theorem stepIso_of_iso_right {r : Rule} {s t t' : State}
    (hs : StepIso r s t) (hi : Iso t t') : StepIso r s t' := by
  rcases hs with ⟨u, hcs, hiu⟩
  exact ⟨u, hcs, hiu.trans hi⟩

theorem stepIso_of_iso_left {r : Rule} {s s' t : State}
    (hi : Iso s s') (hs : StepIso r s t) : StepIso r s' t := by
  rcases hi with ⟨f, g, hbij, hm⟩
  rcases hs with ⟨u, ⟨used, bind, hlen, hnd, hlt, hmatch, hinj, hfresh, hmeq⟩, hiu⟩
  have hperm_fs : (mapState f s).Perm s' := multisetEq_perm hm
  rcases perm_exists_index_bij hperm_fs with ⟨σ, σinv, hσ1, _⟩
  have hlen_fs : (mapState f s).length = s.length := List.length_map _
  let used' := used.map σ
  let bind' := fun v => f (bind v)
  have hused'_len : used'.length = r.lhs.length := by simp [used', hlen]
  have hused'_nd : used'.Nodup := by
    have hsub : ∀ i ∈ used, i < (mapState f s).length := fun i hi => by rw [hlen_fs]; exact hlt i hi
    clear hlen hlt hmatch hmeq hiu hused'_len
    induction used with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      simp only [used', List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun i hi => hsub i (List.mem_cons_of_mem a hi))⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hba⟩
      have ha_lt := hsub a List.mem_cons_self
      have hb_lt := hsub b (List.mem_cons_of_mem a hb)
      have hba_eq : b = a := by
        have := congrArg σinv hba
        rw [(hσ1 b hb_lt).2.1, (hσ1 a ha_lt).2.1] at this
        exact this
      subst hba_eq
      exact hnd.1 hb
  have hused'_lt : ∀ j ∈ used', j < s'.length := by
    intro j hj
    rw [List.mem_map] at hj
    rcases hj with ⟨i, hi, rfl⟩
    exact (hσ1 i (by rw [hlen_fs]; exact hlt i hi)).1
  have hused'_match : ∀ (k idx : Nat) (pat : Edge), used'[k]? = some idx → r.lhs[k]? = some pat →
      s'[idx]? = some (mapEdge bind' pat) := by
    intro k idx pat huidx hpat
    simp only [used', List.getElem?_map] at huidx
    cases huk : used[k]? with
    | none => simp [huk] at huidx
    | some i =>
      simp only [huk, Option.map_some, Option.some.injEq] at huidx
      subst huidx
      have hi_mem : i ∈ used := List.mem_of_getElem? huk
      have hi_lt : i < s.length := hlt i hi_mem
      have hsi := hmatch k i pat huk hpat
      have hfsi : (mapState f s)[i]? = some (mapEdge f (mapEdge bind pat)) := by
        unfold mapState
        rw [List.getElem?_map, hsi]
        rfl
      have hs' := (hσ1 i (by rw [hlen_fs]; exact hi_lt)).2.2
      rw [hs', hfsi]
      rfl
  have hbind'_inj : ∀ u ∈ ruleAllVars r, ∀ v ∈ ruleAllVars r, bind' u = bind' v → u = v := by
    intro a ha b hb heq
    exact hinj a ha b hb (hbij.injective heq)
  have hbind'_fresh : ∀ v ∈ ruleFreshVars r, ¬ IsActive s' (bind' v) := by
    intro v hv hact
    rcases hact with ⟨e', he', hve'⟩
    have he_ms : e' ∈ mapState f s := (multisetEq_mem hm e').mpr he'
    simp only [mapState, List.mem_map] at he_ms
    rcases he_ms with ⟨e, he, rfl⟩
    apply hfresh v hv
    refine ⟨e, he, ?_⟩
    rcases hve' with h1 | h2
    · exact Or.inl (hbij.injective h1)
    · exact Or.inr (hbij.injective h2)
  have hrem_perm : (removeIndices s' used').Perm (mapState f (removeIndices s used)) := by
    have hp1 := concreteStep_lhs_split hused'_len hused'_nd hused'_lt hused'_match
    have hp2 := (concreteStep_lhs_split hlen hnd hlt hmatch).map (mapEdge f)
    rw [List.map_append] at hp2
    have hrhs_eq : r.lhs.map (mapEdge bind') = (r.lhs.map (mapEdge bind)).map (mapEdge f) := by
      rw [List.map_map]; rfl
    have hboth : (removeIndices s' used' ++ r.lhs.map (mapEdge bind')).Perm
                 (mapState f (removeIndices s used) ++ r.lhs.map (mapEdge bind')) := by
      have hp2' : (mapState f s).Perm (mapState f (removeIndices s used) ++ r.lhs.map (mapEdge bind')) := by
        rw [hrhs_eq]; exact hp2.symm
      exact hp1.trans (hperm_fs.symm.trans hp2')
    exact perm_append_right_cancel hboth
  have hstep' : ConcreteStep r s' (mapState f u) := by
    refine ⟨used', bind', hused'_len, hused'_nd, hused'_lt, hused'_match, hbind'_inj, hbind'_fresh, ?_⟩
    have hmeq_f := mapState_multisetEq hbij hmeq
    have hp_app : (removeIndices s' used' ++ r.rhs.map (mapEdge bind')).Perm
                  (mapState f (removeIndices s used ++ r.rhs.map (mapEdge bind))) := by
      have hrhs_eq : r.rhs.map (mapEdge bind') = mapState f (r.rhs.map (mapEdge bind)) := by
        unfold mapState; rw [List.map_map]; rfl
      have hmap_app : mapState f (removeIndices s used ++ r.rhs.map (mapEdge bind)) =
                      mapState f (removeIndices s used) ++ mapState f (r.rhs.map (mapEdge bind)) :=
        List.map_append
      rw [hrhs_eq, hmap_app]
      exact hrem_perm.append (List.Perm.refl _)
    exact multisetEq_trans (perm_multisetEq hp_app) hmeq_f
  have hiso_fu : Iso (mapState f u) u :=
    ⟨g, f, hbij.symm, by
      intro e; rw [mapState_count hbij.symm, mapState_count hbij]
      have : mapEdge g (mapEdge f e) = e := by cases e; simp [mapEdge, hbij.1]
      rw [this]⟩
  exact ⟨mapState f u, hstep', hiso_fu.trans hiu⟩

theorem multiStepIso_of_iso_left {r : Rule} :
    ∀ {k : Nat} {s s' t : State}, Iso s s' → MultiStepIso r k s t → MultiStepIso r k s' t
  | 0, _, _, _, hi, .zero _ _ ht => .zero _ _ (hi.symm.trans ht)
  | _ + 1, _, _, _, hi, .succ hs hr => .succ (stepIso_of_iso_left hi hs) hr

theorem multiStepIso_of_iso_right {r : Rule} :
    ∀ {k : Nat} {s t t' : State}, MultiStepIso r k s t → Iso t t' → MultiStepIso r k s t'
  | 0, _, _, _, .zero _ _ ht, hi => .zero _ _ (ht.trans hi)
  | _ + 1, _, _, _, .succ hs hr, hi => .succ hs (multiStepIso_of_iso_right hr hi)

theorem multiStepIso_trans {r : Rule} :
    ∀ {k1 k2 : Nat} {a b c : State},
      MultiStepIso r k1 a b → MultiStepIso r k2 b c → MultiStepIso r (k1 + k2) a c
  | 0, k2, a, b, c, .zero _ _ hab, hbc => by
    simpa using multiStepIso_of_iso_left hab.symm hbc
  | k1 + 1, k2, a, b, c, .succ ham hmb, hbc => by
    have := MultiStepIso.succ ham (multiStepIso_trans hmb hbc)
    simpa [Nat.succ_add] using this

theorem multiStepIso_one_iff {r : Rule} {s t : State} :
    MultiStepIso r 1 s t ↔ StepIso r s t := by
  constructor
  · intro h
    cases h with
    | succ hs h0 =>
      cases h0 with
      | zero _ _ hi => exact stepIso_of_iso_right hs hi
  · intro hs
    exact .succ hs (.zero t t (Iso.refl t))

/-- Unconditional infinite-depth mutual unreachability (`DEFINITIONS.md` §Degenerate collisions #5–6):
    neither state is reachable from the other in ANY positive number of steps `k ≥ 1`. -/
def UnconditionallyIndependent (r : Rule) (s1 s2 : State) : Prop :=
  ∀ k : Nat, 1 ≤ k → ¬ MultiStepIso r k s1 s2 ∧ ¬ MultiStepIso r k s2 s1

theorem uncond_indep_not_step {r : Rule} {s1 s2 : State}
    (h : UnconditionallyIndependent r s1 s2) :
    ¬ StepIso r s1 s2 ∧ ¬ StepIso r s2 s1 := by
  have h1 := h 1 (Nat.le_refl 1)
  exact ⟨fun hs => h1.1 (multiStepIso_one_iff.mpr hs),
         fun hs => h1.2 (multiStepIso_one_iff.mpr hs)⟩

theorem uncond_indep_of_fresh_vars {r : Rule} {s1 s2 : State}
    (hd1 : IsSyntacticD1 r) (hfresh : ruleFreshVars r ≠ [])
    (heq : (activeVerts s1).length = (activeVerts s2).length) :
    UnconditionallyIndependent r s1 s2 := by
  intro k hk
  constructor
  · intro h; have := multiStepIso_activeVerts_strict_lt hd1 hfresh hk h; omega
  · intro h; have := multiStepIso_activeVerts_strict_lt hd1 hfresh hk h; omega

theorem uncond_indep_of_strict_edge_growth {r : Rule} {s1 s2 : State}
    (hgrow : r.lhs.length < r.rhs.length) (heq : s1.length = s2.length) :
    UnconditionallyIndependent r s1 s2 := by
  intro k hk
  constructor
  · intro h; have := multiStepIso_strict_edge_growth hgrow hk h; omega
  · intro h; have := multiStepIso_strict_edge_growth hgrow hk h; omega

/-! ### 9. Exact Global Semantic D1 (`DEFINITIONS.md` / `core.py:semantic_d1_violation`) -/

/-- Exact Semantic D1 (result-side uniqueness across ALL finite states `s`):
    1. Syntactic D1 (`vars(LHS) ⊆ vars(RHS)`).
    2. For every state `s`, every concrete forward match `(used, bind)` producing traced result
       `res = removeIndices s used ++ r.rhs.map (mapEdge bind)`, and every reverse match
       `(usedRev, bindRev)` of `(r.rhs, r.lhs)` on `res` supported on the exact comatch region
       `[keep.length, res.length)`, the reverse-applied predecessor is isomorphic (in fact
       multiset-equal) to `s`. -/
def IsSemanticD1 (r : Rule) : Prop :=
  IsSyntacticD1 r ∧
  ∀ (s : State) (used : List Nat) (bind : Nat → Nat),
    used.length = r.lhs.length →
    used.Nodup →
    (∀ i ∈ used, i < s.length) →
    (∀ (k idx : Nat) (pat : Edge), used[k]? = some idx → r.lhs[k]? = some pat →
      s[idx]? = some (mapEdge bind pat)) →
    (∀ u ∈ ruleAllVars r, ∀ v ∈ ruleAllVars r, bind u = bind v → u = v) →
    let keep := removeIndices s used
    let res := keep ++ r.rhs.map (mapEdge bind)
    ∀ (usedRev : List Nat) (bindRev : Nat → Nat),
      usedRev.length = r.rhs.length →
      usedRev.Nodup →
      (∀ i ∈ usedRev, keep.length ≤ i ∧ i < res.length) →
      (∀ (k idx : Nat) (pat : Edge), usedRev[k]? = some idx → r.rhs[k]? = some pat →
        res[idx]? = some (mapEdge bindRev pat)) →
      (∀ u ∈ sideVars r.rhs, ∀ v ∈ sideVars r.rhs, bindRev u = bindRev v → u = v) →
      Iso (removeIndices res usedRev ++ r.lhs.map (mapEdge bindRev)) s

def insertEverywhere {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap (insertEverywhere x)

theorem mem_insertEverywhere {α : Type} (x : α) :
    ∀ (pre post : List α), pre ++ x :: post ∈ insertEverywhere x (pre ++ post)
  | [], post => by cases post <;> exact List.mem_cons_self
  | y :: pre, post => by
    simp only [List.cons_append, insertEverywhere, List.mem_cons]
    exact Or.inr (List.mem_map_of_mem (mem_insertEverywhere x pre post))

theorem perm_mem_listPerms {α : Type} :
    ∀ (xs ys : List α), ys.Perm xs → ys ∈ listPerms xs
  | [], ys, hp => by
    have heq := List.Perm.nil_eq hp.symm
    subst heq
    exact List.mem_cons_self
  | x :: xs, ys, hp => by
    have hx : x ∈ ys := hp.symm.subset List.mem_cons_self
    rcases List.append_of_mem hx with ⟨pre, post, rfl⟩
    have hrest : (pre ++ post).Perm xs := by
      have hm : (x :: (pre ++ post)).Perm (pre ++ x :: post) := List.perm_middle.symm
      exact List.Perm.cons_inv (hm.trans hp)
    unfold listPerms
    rw [List.mem_flatMap]
    exact ⟨pre ++ post, perm_mem_listPerms xs (pre ++ post) hrest, mem_insertEverywhere x pre post⟩

/-- Decidable rule-level checker for Global Semantic D1:
    checks Syntactic D1 (`vars(LHS) ⊆ vars(RHS)`) and verifies that every automorphism
    `π` of `r.rhs` on `sideVars r.rhs` also fixes `r.lhs` as an edge multiset. -/
def checkGloballySemanticD1 (r : Rule) : Bool :=
  let rv := sideVars r.rhs
  checkSyntacticD1 r &&
  (listPerms rv).all (fun p =>
    let f := lookupBind (rv.zip p)
    !(sortState (r.rhs.map (mapEdge f)) == sortState r.rhs) ||
    (sortState (r.lhs.map (mapEdge f)) == sortState r.lhs))

theorem lookupBind_zip_map (xs : List Nat) (hnd : xs.Nodup) (π : Nat → Nat) :
    ∀ v ∈ xs, lookupBind (xs.zip (xs.map π)) v = π v := by
  induction xs with
  | nil => intro v hv; cases hv
  | cons x xs ih =>
    intro v hv
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.zip_cons_cons, lookupBind, List.find?_cons]
    by_cases hvx : x = v
    · subst hvx; simp
    · have hneq : (x == v) = false := beq_false_of_ne hvx
      simp only [hneq]
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hmem
      · exact absurd rfl hvx
      · exact ih hnd.2 v hmem

theorem mapState_congr_vars (es : List Edge) (f g : Nat → Nat)
    (h : ∀ v ∈ sideVars es, f v = g v) :
    es.map (mapEdge f) = es.map (mapEdge g) := by
  apply List.map_congr_left
  intro e he
  have h1 := h e.1 ((mem_sideVars es e.1).mpr ⟨e, he, Or.inl rfl⟩)
  have h2 := h e.2 ((mem_sideVars es e.2).mpr ⟨e, he, Or.inr rfl⟩)
  exact Prod.ext h1 h2

theorem removeIndices_append_all_suffix (keep rhsInst : State) (usedRev : List Nat)
    (hlen : usedRev.length = rhsInst.length) (hnd : usedRev.Nodup)
    (hbnd : ∀ i ∈ usedRev, keep.length ≤ i ∧ i < (keep ++ rhsInst).length) :
    removeIndices (keep ++ rhsInst) usedRev = keep := by
  have hcov : ∀ j, keep.length ≤ j → j < keep.length + rhsInst.length → j ∈ usedRev := by
    intro j hge hlt
    by_cases hmem : j ∈ usedRev
    · exact hmem
    · exfalso
      have hnd_ext : (j :: usedRev).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
      let rng := (List.range rhsInst.length).map (fun d => keep.length + d)
      have hsub : ∀ x ∈ j :: usedRev, x ∈ rng := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxu
        · exact List.mem_map.mpr ⟨x - keep.length, List.mem_range.mpr (by omega), by omega⟩
        · have hx' := hbnd x hxu
          rw [List.length_append] at hx'
          exact List.mem_map.mpr ⟨x - keep.length, List.mem_range.mpr (by omega), by omega⟩
      have hle := nodup_length_le_of_subset (j :: usedRev) rng hnd_ext hsub
      simp only [List.length_cons, rng, List.length_map, List.length_range] at hle
      omega
  rw [removeIndices_eq_filter_map]
  have hfilt : ((keep ++ rhsInst).zipIdx).filter (fun p => !usedRev.contains p.2) = keep.zipIdx := by
    have hzip_app : (keep ++ rhsInst).zipIdx =
        keep.zipIdx ++ (rhsInst.zipIdx).map (fun (e, d) => (e, keep.length + d)) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      by_cases hk : i < keep.length
      · have h1 : i < keep.zipIdx.length := by simp [hk]
        rw [List.getElem_append_left h1]
        simp [List.getElem_append_left hk]
      · have h1 : ¬ i < keep.zipIdx.length := by simp [hk]
        rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
        simp only [List.length_zipIdx, List.getElem_zipIdx, List.getElem_map,
                   List.getElem_append_right (Nat.le_of_not_lt hk)]
        exact Prod.ext rfl (by omega)
    rw [hzip_app, List.filter_append]
    have hl : keep.zipIdx.filter (fun p => !usedRev.contains p.2) = keep.zipIdx := by
      apply List.filter_eq_self.mpr
      intro ⟨e, i⟩ hmem
      have hi := (mem_zipIdx_iff keep e i).mp hmem
      simp only [Bool.not_eq_true']
      cases hc : usedRev.contains i with
      | false => rfl
      | true =>
        have := hbnd i (List.contains_iff_mem.mp hc)
        omega
    have hr : ((rhsInst.zipIdx).map (fun (e, d) => (e, keep.length + d))).filter
              (fun p => !usedRev.contains p.2) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro ⟨e, i⟩ hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨⟨e', d⟩, hd, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hdlt := ((mem_zipIdx_iff rhsInst e' d).mp hd).1
      have hiu : keep.length + d ∈ usedRev := hcov (keep.length + d) (by omega) (by omega)
      simp only [Bool.not_eq_true']
      intro hf
      exact absurd (List.contains_iff_mem.mpr hiu) (by rw [hf]; simp)
    rw [hl, hr, List.append_nil]
  rw [hfilt]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2; simp

theorem checkGloballySemanticD1_sound (r : Rule) (h : checkGloballySemanticD1 r = true) :
    IsSemanticD1 r := by
  unfold checkGloballySemanticD1 at h
  simp only [Bool.and_eq_true, checkSyntacticD1_iff, List.all_eq_true, Bool.or_eq_true,
             Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at h
  rcases h with ⟨hd1, haut⟩
  refine ⟨hd1, ?_⟩
  intro s used bind hlen hnd hlt hmatch hinj keep res usedRev bindRev hlenR hndR hbndR hmatchR hinjR
  have hkeep_eq : removeIndices res usedRev = keep :=
    removeIndices_append_all_suffix keep (r.rhs.map (mapEdge bind)) usedRev
      (by simp [hlenR]) hndR hbndR
  have hsplitR := removeIndices_perm_split res usedRev hndR (fun i hi => (hbndR i hi).2)
  rw [hkeep_eq, filterMap_match_eq res usedRev r.rhs bindRev hlenR hmatchR] at hsplitR
  -- `keep ++ r.rhs.map (mapEdge bindRev)` is a permutation of `res = keep ++ r.rhs.map (mapEdge bind)`
  have hrhs_perm : (r.rhs.map (mapEdge bindRev)).Perm (r.rhs.map (mapEdge bind)) :=
    perm_append_left_cancel hsplitR
  -- Every `y ∈ sideVars r.rhs` has `bindRev y = bind x` for a unique `x ∈ sideVars r.rhs`
  have hpre : ∀ y ∈ sideVars r.rhs, ∃ x ∈ sideVars r.rhs, bind x = bindRev y := by
    intro y hy
    rcases (mem_sideVars r.rhs y).mp hy with ⟨e, he, hye⟩
    have hm : mapEdge bindRev e ∈ r.rhs.map (mapEdge bind) :=
      hrhs_perm.subset (List.mem_map_of_mem he)
    rw [List.mem_map] at hm
    rcases hm with ⟨e', he', heq⟩
    rcases hye with h1 | h2
    · exact ⟨e'.1, (mem_sideVars r.rhs _).mpr ⟨e', he', Or.inl rfl⟩,
             by have := congrArg Prod.fst heq; simpa [mapEdge, h1] using this⟩
    · exact ⟨e'.2, (mem_sideVars r.rhs _).mpr ⟨e', he', Or.inr rfl⟩,
             by have := congrArg Prod.snd heq; simpa [mapEdge, h2] using this⟩
  -- Define `π : Nat → Nat` on `sideVars r.rhs` via `find?` (computable, zero choice needed!)
  let rv := sideVars r.rhs
  let π : Nat → Nat := fun y =>
    match rv.find? (fun x => bind x == bindRev y) with
    | some x => x
    | none => y
  have hπ_prop : ∀ y ∈ rv, π y ∈ rv ∧ bind (π y) = bindRev y := by
    intro y hy
    rcases hpre y hy with ⟨x0, hx0, hbx0⟩
    unfold π
    cases hf : rv.find? (fun x => bind x == bindRev y) with
    | some x =>
      exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf x0 hx0
      simp [hbx0] at this
  have hrv_nd : rv.Nodup := dedupSorted_nodup _ (sortBy_sorted _)
  have hπ_inj : ∀ y1 ∈ rv, ∀ y2 ∈ rv, π y1 = π y2 → y1 = y2 := by
    intro y1 hy1 y2 hy2 heq
    have h1 := (hπ_prop y1 hy1).2
    have h2 := (hπ_prop y2 hy2).2
    rw [heq] at h1
    exact hinjR y1 hy1 y2 hy2 (h1.symm.trans h2)
  have hmap_nd : (rv.map π).Nodup := by
    clear haut hrhs_perm hpre
    have hsub_inj : ∀ u ∈ rv, ∀ v ∈ rv, π u = π v → u = v := hπ_inj
    suffices ∀ xs : List Nat, xs.Nodup → (∀ u ∈ xs, u ∈ rv) → (xs.map π).Nodup from
      this rv hrv_nd (fun _ h => h)
    intro xs
    induction xs with
    | nil => intro _ _; exact List.nodup_nil
    | cons a as ih =>
      intro hnd_a hsub_a
      rw [List.nodup_cons] at hnd_a
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd_a.2 (fun u hu => hsub_a u (List.mem_cons_of_mem a hu))⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨b, hb, hba⟩
      have heq := hsub_inj b (hsub_a b (List.mem_cons_of_mem a hb)) a (hsub_a a List.mem_cons_self) hba
      subst heq; exact hnd_a.1 hb
  have hmap_sub : ∀ x ∈ rv.map π, x ∈ rv := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact (hπ_prop y hy).1
  have hmap_perm : (rv.map π).Perm rv := by
    apply List.perm_iff_count.mpr
    apply nodup_count_eq_of_mem_iff hmap_nd hrv_nd
    intro x
    constructor
    · exact hmap_sub x
    · intro hx
      by_cases hm : x ∈ rv.map π
      · exact hm
      · exfalso
        have hnd_ext : (x :: rv.map π).Nodup := List.nodup_cons.mpr ⟨hm, hmap_nd⟩
        have hsub_ext : ∀ z ∈ x :: rv.map π, z ∈ rv := by
          intro z hz; simp only [List.mem_cons] at hz
          rcases hz with rfl | hzm; exact hx; exact hmap_sub z hzm
        have hle := nodup_length_le_of_subset (x :: rv.map π) rv hnd_ext hsub_ext
        simp only [List.length_cons, List.length_map] at hle
        omega
  have hp_mem : rv.map π ∈ listPerms rv := perm_mem_listPerms rv (rv.map π) hmap_perm
  -- `f = lookupBind (rv.zip (rv.map π))` agrees with `π` on all `y ∈ rv`
  let f := lookupBind (rv.zip (rv.map π))
  have hf_eq : ∀ y ∈ rv, f y = π y := lookupBind_zip_map rv hrv_nd π
  -- Show `r.rhs.map (mapEdge f)` is a permutation of `r.rhs`
  have hbind_eq_rev : r.rhs.map (mapEdge bindRev) = (r.rhs.map (mapEdge f)).map (mapEdge bind) := by
    rw [List.map_map]
    apply mapState_congr_vars r.rhs bindRev (fun y => bind (f y))
    intro y hy
    rw [hf_eq y hy, (hπ_prop y hy).2]
  have hbind_inj_rhs : ∀ e1 ∈ r.rhs.map (mapEdge f), ∀ e2 ∈ r.rhs,
      mapEdge bind e1 = mapEdge bind e2 → e1 = e2 := by
    intro e1 he1 e2 he2 heq
    rw [List.mem_map] at he1
    rcases he1 with ⟨a, ha, rfl⟩
    have ha1 : f a.1 ∈ rv := by
      rw [hf_eq _ ((mem_sideVars r.rhs _).mpr ⟨a, ha, Or.inl rfl⟩)]
      exact (hπ_prop _ ((mem_sideVars r.rhs _).mpr ⟨a, ha, Or.inl rfl⟩)).1
    have ha2 : f a.2 ∈ rv := by
      rw [hf_eq _ ((mem_sideVars r.rhs _).mpr ⟨a, ha, Or.inr rfl⟩)]
      exact (hπ_prop _ ((mem_sideVars r.rhs _).mpr ⟨a, ha, Or.inr rfl⟩)).1
    have hb1 : e2.1 ∈ rv := (mem_sideVars r.rhs _).mpr ⟨e2, he2, Or.inl rfl⟩
    have hb2 : e2.2 ∈ rv := (mem_sideVars r.rhs _).mpr ⟨e2, he2, Or.inr rfl⟩
    have hc1 := congrArg Prod.fst heq
    have hc2 := congrArg Prod.snd heq
    simp only [mapEdge] at hc1 hc2
    exact Prod.ext
      (hinj _ ((mem_ruleAllVars r _).mpr (Or.inr ha1)) _ ((mem_ruleAllVars r _).mpr (Or.inr hb1)) hc1)
      (hinj _ ((mem_ruleAllVars r _).mpr (Or.inr ha2)) _ ((mem_ruleAllVars r _).mpr (Or.inr hb2)) hc2)
  have hrhs_f_meq : MultisetEq (r.rhs.map (mapEdge f)) r.rhs := by
    intro e
    have hcnt_map : ∀ (xs : List Edge),
        (∀ a ∈ xs, a.1 ∈ rv ∧ a.2 ∈ rv) →
        (∀ x, x ∈ rv → ∀ y, y ∈ rv → bind x = bind y → x = y) →
        (e.1 ∈ rv ∧ e.2 ∈ rv) →
        (xs.map (mapEdge bind)).count (mapEdge bind e) = xs.count e := by
      intro xs hxs hbi hev
      induction xs with
      | nil => rfl
      | cons a as ih =>
        have ha := hxs a List.mem_cons_self
        have heq_b : (mapEdge bind a == mapEdge bind e) = (a == e) := by
          by_cases hae : a = e
          · subst hae; simp
          · have hne : mapEdge bind a ≠ mapEdge bind e := fun h => by
              have h1 := hbi a.1 ha.1 e.1 hev.1 (congrArg Prod.fst h)
              have h2 := hbi a.2 ha.2 e.2 hev.2 (congrArg Prod.snd h)
              exact hae (Prod.ext h1 h2)
            rw [beq_false_of_ne hne, beq_false_of_ne hae]
        simp only [List.map_cons, List.count_cons, heq_b, ih (fun b hb => hxs b (List.mem_cons_of_mem a hb))]
    by_cases hev : e.1 ∈ rv ∧ e.2 ∈ rv
    · have h1 := hcnt_map (r.rhs.map (mapEdge f)) (fun a ha => by
        rw [List.mem_map] at ha; rcases ha with ⟨b, hb, rfl⟩
        have hb1 := (mem_sideVars r.rhs b.1).mpr ⟨b, hb, Or.inl rfl⟩
        have hb2 := (mem_sideVars r.rhs b.2).mpr ⟨b, hb, Or.inr rfl⟩
        simp only [mapEdge]
        exact ⟨by rw [hf_eq _ hb1]; exact (hπ_prop _ hb1).1,
               by rw [hf_eq _ hb2]; exact (hπ_prop _ hb2).1⟩)
        (fun x hx y hy => hinj x ((mem_ruleAllVars r x).mpr (Or.inr hx)) y ((mem_ruleAllVars r y).mpr (Or.inr hy)))
        hev
      have h2 := hcnt_map r.rhs (fun a ha => ⟨(mem_sideVars r.rhs _).mpr ⟨a, ha, Or.inl rfl⟩,
                                              (mem_sideVars r.rhs _).mpr ⟨a, ha, Or.inr rfl⟩⟩)
        (fun x hx y hy => hinj x ((mem_ruleAllVars r x).mpr (Or.inr hx)) y ((mem_ruleAllVars r y).mpr (Or.inr hy)))
        hev
      have hperm_f : ((r.rhs.map (mapEdge f)).map (mapEdge bind)).Perm (r.rhs.map (mapEdge bind)) := by
        rw [← hbind_eq_rev]; exact hrhs_perm
      have h3 := perm_multisetEq hperm_f (mapEdge bind e)
      omega
    · have hc1 : (r.rhs.map (mapEdge f)).count e = 0 := List.count_eq_zero.mpr (fun hm => by
        rw [List.mem_map] at hm; rcases hm with ⟨b, hb, rfl⟩
        have hb1 := (mem_sideVars r.rhs b.1).mpr ⟨b, hb, Or.inl rfl⟩
        have hb2 := (mem_sideVars r.rhs b.2).mpr ⟨b, hb, Or.inr rfl⟩
        simp only [mapEdge] at hev
        exact hev ⟨by rw [hf_eq _ hb1]; exact (hπ_prop _ hb1).1,
                   by rw [hf_eq _ hb2]; exact (hπ_prop _ hb2).1⟩)
      have hc2 : r.rhs.count e = 0 := List.count_eq_zero.mpr (fun hm =>
        hev ⟨(mem_sideVars r.rhs _).mpr ⟨e, hm, Or.inl rfl⟩,
             (mem_sideVars r.rhs _).mpr ⟨e, hm, Or.inr rfl⟩⟩)
      omega
  have hrhs_sort_eq : sortState (r.rhs.map (mapEdge f)) = sortState r.rhs :=
    (sortState_eq_iff_multisetEq _ _).mpr hrhs_f_meq
  have hlhs_sort_eq : sortState (r.lhs.map (mapEdge f)) = sortState r.lhs := by
    rcases haut (rv.map π) hp_mem with hne | heq
    · exact absurd hrhs_sort_eq hne
    · exact heq
  have hlhs_perm : (r.lhs.map (mapEdge f)).Perm r.lhs :=
    multisetEq_perm ((sortState_eq_iff_multisetEq _ _).mp hlhs_sort_eq)
  have hlhs_rev_eq : r.lhs.map (mapEdge bindRev) = (r.lhs.map (mapEdge f)).map (mapEdge bind) := by
    rw [List.map_map]
    apply mapState_congr_vars r.lhs bindRev (fun y => bind (f y))
    intro y hy
    have hyr : y ∈ rv := hd1 y hy
    rw [hf_eq y hyr, (hπ_prop y hyr).2]
  have hpred_perm : (removeIndices res usedRev ++ r.lhs.map (mapEdge bindRev)).Perm s := by
    rw [hkeep_eq, hlhs_rev_eq]
    have h1 : (keep ++ (r.lhs.map (mapEdge f)).map (mapEdge bind)).Perm (keep ++ r.lhs.map (mapEdge bind)) :=
      (List.Perm.refl keep).append (hlhs_perm.map (mapEdge bind))
    exact h1.trans (concreteStep_lhs_split hlen hnd hlt hmatch)
  exact iso_of_multisetEq (perm_multisetEq hpred_perm)

end DiscreteJacobian
