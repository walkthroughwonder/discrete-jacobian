/-
  DiscreteJacobian/Crossover/Termination.lean

  Every aeon terminates: one splice removes exactly one loop, so a run of
  splices from `s` has at most `loops s` steps.
-/
import DiscreteJacobian.Crossover.Defs

namespace DiscreteJacobian.Crossover

open DiscreteJacobian

/-- Injectivity of the binding on the three pattern variables of the splice rule. -/
theorem bind_distinct {bind : Nat → Nat}
    (hinj : ∀ u ∈ ruleAllVars splice, ∀ v ∈ ruleAllVars splice, bind u = bind v → u = v) :
    bind 0 ≠ bind 1 ∧ bind 0 ≠ bind 2 ∧ bind 1 ≠ bind 2 := by
  rw [splice_allVars] at hinj
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := hinj 0 (by simp) 1 (by simp) h; omega
  · intro h; have := hinj 0 (by simp) 2 (by simp) h; omega
  · intro h; have := hinj 1 (by simp) 2 (by simp) h; omega

/-- One splice removes exactly one loop. -/
theorem concreteStep_loops {s t : State} (h : ConcreteStep splice s t) :
    loops t + 1 = loops s := by
  rcases h with ⟨used, bind, hlen, hnd, hlt, hmatch, hinj, _, hmeq⟩
  obtain ⟨h01, h02, h12⟩ := bind_distinct hinj
  have hsplit := concreteStep_lhs_split hlen hnd hlt hmatch
  have hs : loops s = (removeIndices s used ++ splice.lhs.map (mapEdge bind)).countP isLoop :=
    (hsplit.countP_eq isLoop).symm
  have ht : loops t = (removeIndices s used ++ splice.rhs.map (mapEdge bind)).countP isLoop :=
    (multisetEq_countP hmeq isLoop).symm
  rw [hs, ht]
  simp only [List.countP_append, splice, List.map_cons, List.map_nil, mapEdge, List.countP_cons,
    List.countP_nil, isLoop]
  have e2 : (bind 1 == bind 2) = false := by simp [h12]
  have e3 : (bind 0 == bind 1) = false := by simp [h01]
  have e4 : (bind 2 == bind 0) = false := by simp [Ne.symm h02]
  simp [e2, e3, e4]

/-- Isomorphic states have the same number of loops. -/
theorem iso_loops {s t : State} (h : Iso s t) : loops s = loops t := by
  rcases h with ⟨f, g, hb, hmeq⟩
  have h1 : loops (mapState f s) = loops t := multisetEq_countP hmeq isLoop
  rw [← h1]
  unfold loops mapState
  rw [List.countP_map]
  have hfun : (isLoop ∘ mapEdge f) = isLoop := by
    funext e
    simp only [Function.comp, isLoop, mapEdge]
    exact hb.beq_eq e.1 e.2
  rw [hfun]

/-- One splice up to isomorphism removes exactly one loop. -/
theorem stepIso_loops {s t : State} (h : StepIso splice s t) : loops t + 1 = loops s := by
  rcases h with ⟨t', hstep, hiso⟩
  have h1 := concreteStep_loops hstep
  have h2 := iso_loops hiso
  omega

/-- `k` splices up to isomorphism remove exactly `k` loops. -/
theorem multiStepIso_loops {k : Nat} {s t : State} (h : MultiStepIso splice k s t) :
    loops t + k = loops s := by
  induction h with
  | zero s t hiso => have := iso_loops hiso; omega
  | succ hstep _ ih => have := stepIso_loops hstep; omega

/-- A run of splices has at most as many steps as the starting state has loops. -/
theorem multiStepIso_length_le {k : Nat} {s t : State} (h : MultiStepIso splice k s t) :
    k ≤ loops s := by
  have := multiStepIso_loops h; omega

/-- The number of loops is at most the number of edges. -/
theorem loops_le_length (s : State) : loops s ≤ s.length := List.countP_le_length

/-- Every aeon terminates: there is no infinite sequence of splices, even up to isomorphism. -/
theorem no_infinite_aeon (f : Nat → State) : ¬ ∀ n, StepIso splice (f n) (f (n + 1)) := by
  intro h
  have key : ∀ n, loops (f n) + n = loops (f 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => have := stepIso_loops (h n); omega
  have := key (loops (f 0) + 1)
  omega

/-- Labelled runs: `Splices s t` removes loops, so `loops t ≤ loops s`. -/
theorem splices_loops_le {s t : State} (h : Splices s t) : loops t ≤ loops s := by
  induction h with
  | refl s => exact Nat.le_refl _
  | step hstep _ ih => have := concreteStep_loops hstep; omega

end DiscreteJacobian.Crossover
