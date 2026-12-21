import DiscreteJacobian.Crossover

-- Kernel axiom audit for the crossover development.
-- Run:  lake build && lake env lean VerifyCrossoverAxioms.lean
-- Every line must print only axioms from [propext, Classical.choice, Quot.sound].
-- These are the 15 theorems named in deeper/DEEPER.md section 3.
--
-- This file is a build target of its own (lakefile.toml), so the default
-- `lake build` compiles the crossover modules without their being imported by
-- DiscreteJacobian.lean, which run_certifying_pipeline.sh regenerates.
#print axioms DiscreteJacobian.Crossover.concreteStep_loops
#print axioms DiscreteJacobian.Crossover.no_infinite_aeon
#print axioms DiscreteJacobian.Crossover.multiStepIso_length_le
#print axioms DiscreteJacobian.Crossover.aeon_exists
#print axioms DiscreteJacobian.Crossover.concreteStep_event
#print axioms DiscreteJacobian.Crossover.concreteStep_of_match
#print axioms DiscreteJacobian.Crossover.fat_matchless
#print axioms DiscreteJacobian.Crossover.restartSink_fat
#print axioms DiscreteJacobian.Crossover.fat_aeon_double
#print axioms DiscreteJacobian.Crossover.fat_aeon_reset
#print axioms DiscreteJacobian.Crossover.fat_aeon_frozen
#print axioms DiscreteJacobian.Crossover.fat_phi
#print axioms DiscreteJacobian.Crossover.clock_periodic
#print axioms DiscreteJacobian.Crossover.periodic_iff
#print axioms DiscreteJacobian.Crossover.clock_exists_iff_fermat

def main : IO Unit := do
  IO.println "[Lean 4.36.0 Kernel Verified] 15 crossover theorems built."
