/-
  Infinite.lean -- not part of the paper.  The Garden of Eden question for graphs of any size, also infinite, one step
  at a time (PROOF_two_vertices.md, Section 6).

  In the rest of this library a graph is a finite list of edges.  Here a graph has any type of vertices and any type of
  edges.  The three rules of `Escape.lean`, ab -> ba, aa -> aa aa and aa aa -> aa, act on one place of such a graph.

  1. `reaches_all`       Every graph with at least one edge is the result of a step.
  2. `merges`            Two infinite graphs that differ in two edges only, and are not isomorphic, have the same
                         successor.  So "every state can be reached" does not imply "no two states that differ in a
                         bounded region are merged", for infinite graphs as well.
-/
namespace Sched
namespace Infinite
open Classical

/-- A directed graph with any type of vertices and any type of edges.  Loops and parallel edges are allowed. -/
structure Big where
  V : Type
  E : Type
  src : E → V
  tgt : E → V

/-- An isomorphism: a bijection of the vertices and a bijection of the edges that fit together. -/
structure Iso (A B : Big) where
  v : A.V → B.V
  v' : B.V → A.V
  e : A.E → B.E
  e' : B.E → A.E
  v_v' : ∀ x, v (v' x) = x
  v'_v : ∀ x, v' (v x) = x
  e_e' : ∀ x, e (e' x) = x
  e'_e : ∀ x, e' (e x) = x
  src_e : ∀ x, B.src (e x) = v (A.src x)
  tgt_e : ∀ x, B.tgt (e x) = v (A.tgt x)

/-- Every vertex is an end of an edge, as in the rest of this library. -/
def Covered (A : Big) : Prop := ∀ v, ∃ x, A.src x = v ∨ A.tgt x = v

/-- the graph with the edge `a` turned -/
noncomputable def Big.turn (A : Big) (a : A.E) : Big :=
  ⟨A.V, A.E, fun x => if x = a then A.tgt x else A.src x, fun x => if x = a then A.src x else A.tgt x⟩

/-- the graph with a second copy of the edge `a` -/
def Big.copy (A : Big) (a : A.E) : Big := ⟨A.V, Option A.E, fun x => A.src (x.getD a), fun x => A.tgt (x.getD a)⟩

/-- the graph without the edge `a` -/
def Big.drop (A : Big) (a : A.E) : Big := ⟨A.V, {x // x ≠ a}, fun x => A.src x.1, fun x => A.tgt x.1⟩

/-- a step of the rule ab -> ba -/
def Turn (A B : Big) : Prop := ∃ a, A.src a ≠ A.tgt a ∧ Nonempty (Iso (A.turn a) B)

/-- a step of the rule aa -> aa aa -/
def Double (A B : Big) : Prop := ∃ a, A.src a = A.tgt a ∧ Nonempty (Iso (A.copy a) B)

/-- a step of the rule aa aa -> aa -/
def Halve (A B : Big) : Prop :=
  ∃ a b, a ≠ b ∧ A.src a = A.tgt a ∧ A.src b = A.src a ∧ A.tgt b = A.tgt a ∧ Nonempty (Iso (A.drop b) B)

/-- one step of one of the three rules -/
def Any (A B : Big) : Prop := Turn A B ∨ Double A B ∨ Halve A B

/-- Every graph with at least one edge, finite or infinite, is the result of a step. -/
theorem reaches_all (H : Big) (hc : Covered H) (h : Nonempty H.E) : ∃ G, Covered G ∧ Any G H := by
  obtain ⟨a⟩ := h
  by_cases l : H.src a = H.tgt a
  · -- a loop: the step before had two copies of it
    refine ⟨H.copy a, fun v => ?_, Or.inr (Or.inr ⟨some a, none, Option.some_ne_none a, l, rfl, rfl, ⟨?_⟩⟩)⟩
    · obtain ⟨x, hx⟩ := hc v
      exact ⟨some x, hx⟩
    · exact
        { v := id, v' := id, e := fun x => x.1.getD a, e' := fun x => ⟨some x, Option.some_ne_none x⟩
          v_v' := fun _ => rfl, v'_v := fun _ => rfl, e_e' := fun _ => rfl
          e'_e := fun
            | ⟨none, hx⟩ => absurd rfl hx
            | ⟨some _, _⟩ => rfl
          src_e := fun _ => rfl, tgt_e := fun _ => rfl }
  · -- not a loop: the step before had it the other way round
    refine ⟨H.turn a, fun v => ?_, Or.inl ⟨a, ?_, ⟨?_⟩⟩⟩
    · obtain ⟨x, hx⟩ := hc v
      refine ⟨x, ?_⟩
      show (if x = a then H.tgt x else H.src x) = v ∨ (if x = a then H.src x else H.tgt x) = v
      by_cases hxa : x = a
      · rw [ite_eq_left hxa, ite_eq_left hxa]; exact hx.symm
      · rw [ite_eq_right hxa, ite_eq_right hxa]; exact hx
    · show (if a = a then H.tgt a else H.src a) ≠ (if a = a then H.src a else H.tgt a)
      rw [ite_eq_left rfl, ite_eq_left rfl]; exact fun h => l h.symm
    · exact
        { v := id, v' := id, e := id, e' := id
          v_v' := fun _ => rfl, v'_v := fun _ => rfl, e_e' := fun _ => rfl, e'_e := fun _ => rfl
          src_e := fun (x : H.E) => by
            show H.src x = if x = a then (if x = a then H.src x else H.tgt x) else (if x = a then H.tgt x else H.src x)
            by_cases hxa : x = a
            · rw [ite_eq_left hxa, ite_eq_left hxa]
            · rw [ite_eq_right hxa, ite_eq_right hxa]
          tgt_e := fun (x : H.E) => by
            show H.tgt x = if x = a then (if x = a then H.tgt x else H.src x) else (if x = a then H.src x else H.tgt x)
            by_cases hxa : x = a
            · rw [ite_eq_left hxa, ite_eq_left hxa]
            · rw [ite_eq_right hxa, ite_eq_right hxa] }

/-- Two edges out of a centre, and next to them an infinite path 0 -> 1 -> 2 -> ... -/
def starOut : Big :=
  ⟨Option Bool ⊕ Nat, Bool ⊕ Nat, fun | .inl _ => .inl none | .inr n => .inr n,
    fun | .inl b => .inl (some b) | .inr n => .inr (n + 1)⟩

/-- Two edges into a centre, and next to them the same infinite path. -/
def starIn : Big :=
  ⟨Option Bool ⊕ Nat, Bool ⊕ Nat, fun | .inl b => .inl (some b) | .inr n => .inr n,
    fun | .inl _ => .inl none | .inr n => .inr (n + 1)⟩

/-- Every vertex of the two graphs lies on an edge. -/
theorem covered : Covered starOut ∧ Covered starIn := by
  constructor
  · rintro ((_ | b) | n)
    · exact ⟨.inl true, Or.inl rfl⟩
    · exact ⟨.inl b, Or.inr rfl⟩
    · exact ⟨.inr n, Or.inl rfl⟩
  · rintro ((_ | b) | n)
    · exact ⟨.inl true, Or.inr rfl⟩
    · exact ⟨.inl b, Or.inl rfl⟩
    · exact ⟨.inr n, Or.inl rfl⟩

/-- The two infinite graphs agree outside two edges, they are not isomorphic, and one graph is a successor of both. -/
theorem merges : (∀ n, starOut.src (.inr n) = starIn.src (.inr n) ∧ starOut.tgt (.inr n) = starIn.tgt (.inr n)) ∧
    ¬ Nonempty (Iso starOut starIn) ∧ ∃ H, Any starOut H ∧ Any starIn H := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, starOut.turn (.inl false), Or.inl ⟨.inl false, by simp [starOut], ⟨?_⟩⟩,
    Or.inl ⟨.inl true, by simp [starIn], ⟨?_⟩⟩⟩
  · rintro ⟨f⟩
    have inj : ∀ x y : Bool ⊕ Nat, starIn.src x = starIn.src y → x = y := by
      rintro (b | n) (c | m) h
      · exact congrArg Sum.inl (Option.some.inj (Sum.inl.inj h))
      · exact nomatch h
      · exact nomatch h
      · exact congrArg Sum.inr (Sum.inr.inj h)
    have h : starIn.src (f.e (.inl false)) = starIn.src (f.e (.inl true)) :=
      (f.src_e (.inl false)).trans (f.src_e (.inl true)).symm
    have h : (Sum.inl false : Bool ⊕ Nat) = Sum.inl true :=
      (f.e'_e (.inl false)).symm.trans ((congrArg f.e' (inj _ _ h)).trans (f.e'_e (.inl true)))
    exact nomatch h
  · exact ⟨id, id, id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨id, id, id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩ <;>
      rintro ((_ | _) | n) <;> simp [Big.turn, starOut, starIn]

end Infinite
end Sched
