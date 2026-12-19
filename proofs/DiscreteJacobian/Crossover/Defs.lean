/-
  DiscreteJacobian/Crossover/Defs.lean

  Formal definitions for the crossover map (CCC_CROSSOVER.md), written against
  the kernel semantics of `DiscreteJacobian/Semantics.lean`:

    * the splice rule {(a,a),(b,c)} → {(a,b),(c,a)} as a `Rule`, applied with
      the injective-matching `ConcreteStep` of the main development (so a, b, c
      are pairwise distinct and the two matched edges are distinct occurrences);
    * the restart ("reseed") rules, sink and source;
    * matchless and frozen states.

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/
import DiscreteJacobian.Semantics

namespace DiscreteJacobian.Crossover

open DiscreteJacobian

/-- The splice rule `{(a,a),(b,c)} → {(a,b),(c,a)}`; pattern variables a, b, c = 0, 1, 2. -/
def splice : Rule := { lhs := [(0, 0), (1, 2)], rhs := [(0, 1), (2, 0)] }

/-- An edge is a loop when its two ends coincide. -/
def isLoop (e : Edge) : Bool := e.1 == e.2

/-- Number of loops of a state. -/
def loops (s : State) : Nat := s.countP isLoop

/-- Number of non-loop edges leaving `v`. A vertex's own loops are not counted. -/
def outDegNL (s : State) (v : Nat) : Nat := s.countP (fun e => e.1 == v && !isLoop e)

/-- Number of non-loop edges entering `v`. A vertex's own loops are not counted. -/
def inDegNL (s : State) (v : Nat) : Nat := s.countP (fun e => e.2 == v && !isLoop e)

/-- Sink restart: every non-loop edge `(u, v)` into a vertex `v` that has no
    outgoing non-loop edge becomes the loop `(v, v)`. All edges are judged on the
    state before the restart, and all other edges are left as they are. -/
def restartSink (s : State) : State :=
  s.map (fun e => if !isLoop e && outDegNL s e.2 == 0 then (e.2, e.2) else e)

/-- Source restart, the mirror image: every non-loop edge `(u, v)` out of a
    vertex `u` that has no incoming non-loop edge becomes the loop `(u, u)`. -/
def restartSource (s : State) : State :=
  s.map (fun e => if !isLoop e && inDegNL s e.1 == 0 then (e.1, e.1) else e)

/-- A state is matchless when the splice rule applies nowhere. -/
def Matchless (s : State) : Prop := ¬ ∃ t, ConcreteStep splice s t

/-- A state is frozen (sink rule) when it is matchless and the restart changes nothing. -/
def FrozenSink (s : State) : Prop := Matchless s ∧ restartSink s = s

/-- A state is frozen (source rule) when it is matchless and the restart changes nothing. -/
def FrozenSource (s : State) : Prop := Matchless s ∧ restartSource s = s

/-- Zero or more splices on labelled states (no isomorphism reduction). -/
inductive Splices : State → State → Prop where
  | refl (s : State) : Splices s s
  | step {s m t : State} : ConcreteStep splice s m → Splices m t → Splices s t

/-- An aeon from `s` ends in `t`: `t` is reached by splices and is matchless. -/
def AeonEnds (s t : State) : Prop := Splices s t ∧ Matchless t

theorem splice_allVars : ruleAllVars splice = [0, 1, 2] := by decide

theorem splice_freshVars : ruleFreshVars splice = [] := by decide

end DiscreteJacobian.Crossover
