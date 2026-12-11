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

end DiscreteJacobian
