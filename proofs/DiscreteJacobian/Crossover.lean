/-
  DiscreteJacobian/Crossover.lean

  The crossover map (CCC_CROSSOVER.md, deeper/DEEPER.md), proved against the
  kernel semantics of `DiscreteJacobian/Semantics.lean`:

    Defs         the splice rule, the restart, matchless and frozen states
    Termination  every aeon terminates (a splice consumes exactly one loop)
    Match        what one splice does to the edge counts, and which matches exist
    FatPath      the fat-path lemma: after a restart the aeon of a fat path has
                 one ending, whatever the order of the splices
    Clock        the doubling clocks, and: a clock with E edges exists exactly
                 when E is even or divisible by a Fermat number

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/
import DiscreteJacobian.Crossover.Defs
import DiscreteJacobian.Crossover.Termination
import DiscreteJacobian.Crossover.Match
import DiscreteJacobian.Crossover.FatPath
import DiscreteJacobian.Crossover.Clock
