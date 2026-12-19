import DiscreteJacobian.Crossover

-- Kernel axiom audit for the crossover development.
-- Run:  lake env lean VerifyCrossoverAxioms.lean
-- Every line must print only [propext, Classical.choice, Quot.sound].
#print axioms DiscreteJacobian.Crossover.concreteStep_loops
#print axioms DiscreteJacobian.Crossover.no_infinite_aeon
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
