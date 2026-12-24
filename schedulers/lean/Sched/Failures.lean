import Sched.Failures.Part01
import Sched.Failures.Part02
import Sched.Failures.Part03
import Sched.Failures.Part04
import Sched.Failures.Part05
import Sched.Failures.Part06
import Sched.Failures.Part07
import Sched.Failures.Part08
import Sched.Failures.Part09
import Sched.Failures.Part10
import Sched.Failures.Part11
import Sched.Failures.Part12
/-
  Sched/Failures.lean -- 1466 rules for which no scheduler is reversible, each with a certificate:
  a list A of pairwise non-isomorphic graphs whose successors all lie in a shorter list N.
-/
namespace Sched

def failures : List (Rule × List Graph × List Graph) :=
  failures01 ++ failures02 ++ failures03 ++ failures04 ++ failures05 ++ failures06 ++ failures07 ++ failures08 ++ failures09 ++ failures10 ++ failures11 ++ failures12

theorem failures_ok : ∀ p ∈ failures, failCert p.1 p.2.1 p.2.2 = true := by
  intro p hp
  simp only [failures, List.mem_append] at hp
  rcases hp with ((((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp
  · exact failures01_ok p hp
  · exact failures02_ok p hp
  · exact failures03_ok p hp
  · exact failures04_ok p hp
  · exact failures05_ok p hp
  · exact failures06_ok p hp
  · exact failures07_ok p hp
  · exact failures08_ok p hp
  · exact failures09_ok p hp
  · exact failures10_ok p hp
  · exact failures11_ok p hp
  · exact failures12_ok p hp

/-- No rule in the list has a reversible scheduler. -/
theorem failures_not_reversible : ∀ p ∈ failures, ¬ ∃ s : Scheduler p.1, s.Reversible :=
  fun p hp => no_reversible_scheduler (failures_ok p hp)

theorem failures_length : failures.length = 1466 := by decide +kernel

end Sched
