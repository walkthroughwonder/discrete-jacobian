/-
  Audit.lean -- run with `lake env lean Audit.lean` after `lake build`.
  Prints the statements of the results of the paper and the axioms they depend on.
-/
import Sched
open Sched

-- Theorem 1 (every scheduler): (i) <-> (ii) and (i) <-> (iii)
#check @all_reversible_iff
#check @every_scheduler_iff
#print axioms all_reversible_iff
#print axioms every_scheduler_iff

-- Theorem 2 (forgetting and symmetry): (a) in three forms, (b)
#check @forgetting_mixed
#check @forgetting_rule
#check @forgetting_connected
#check @symmetry_rule
#print axioms forgetting_mixed
#print axioms forgetting_rule
#print axioms forgetting_connected
#print axioms symmetry_rule

-- Lemma 1 and Theorem 3 (rules that run down): (a) in two forms, (b)
#check @count_lemma
#check @halting_connected
#check @terminating_connected
#check @losing_rule
#print axioms count_lemma
#print axioms halting_connected
#print axioms terminating_connected
#print axioms losing_rule

-- Corollary 1 (connected left-hand sides)
#check @connected_rules
#print axioms connected_rules

-- Proposition 2 (left-hand sides that are not connected): (a) for one loop and for five loops, (b)
#print fuel
#check @fuel_halts
#check @fuel_reversible
#check @halting_and_reversible
#check @losing_edges_and_reversible
#print catCut
#print LocallyInvertible
#check @catCut_reversible
#check @catCut_not_locallyInvertible
#print axioms halting_and_reversible
#print axioms losing_edges_and_reversible
#print axioms catCut_reversible
#print axioms catCut_not_locallyInvertible

-- Lemma 2 (graded components) and Theorem 4 (rules that go round)
#print Closed
#print Rigid
#check @graded_connected
#check @rigid_same_length
#check @rigid_rules
#print axioms graded_connected
#print axioms rigid_same_length
#print axioms rigid_rules

-- Theorem 5 (forced merging by the splice rule)
#print Steps
#check @splice_merges
#check @splice_merges_one
#print axioms splice_merges
#print axioms splice_merges_one

-- Theorem 6 (feed the largest): every scheduler that follows the strategy is reversible, and there is one.
-- New edge between old vertices; new leaf with an edge to it; new leaf with an edge from it.
#print Scheduler.Follows
#print ReversibleUnder
#print NonInterfering
#print FeedEdge
#print FeedLeaf
#check @feed_edge
#check @feed_leaf
#check @feed_leaf_op
#print axioms feed_edge
#print axioms feed_leaf
#print axioms feed_leaf_op

-- Theorem 7 (fair schedulers), in the same three forms, and the ten rules of Theorem 8(ii) that add an edge
#print Scheduler.run
#print Scheduler.Fair
#check @fair_edge
#check @fair_leaf
#check @fair_leaf_op
#check @adding_fair
#print axioms fair_edge
#print axioms fair_leaf
#print axioms fair_leaf_op
#print axioms adding_fair

-- Proposition 3 (the schedulers of Table 1), and their mirror images
#print CutMove
#print SubMove
#print BudMove
#print HeadMove
#print TailMove
#check @cut_table
#check @subdivide_table
#check @budRule_table
#check @flipHead_table
#check @flipTail_table
#check @ReversibleUnder.op
#print axioms cut_table
#print axioms subdivide_table
#print axioms budRule_table
#print axioms flipHead_table
#print axioms flipTail_table
#print axioms ReversibleUnder.op

-- Proposition 4 (the cut has no fair reversible scheduler); the site of a match is the edge that is cut
#check @cut_unfair
#print axioms cut_unfair

-- Theorem 8 (classification): the 1501 rules, the certificates, and the lengths of the three lists (17, 18, 1466)
#check @rules_exactly
#check @classification
#check @no_reversible_scheduler
#print axioms rules_exactly
#print axioms classification
#print axioms no_reversible_scheduler
#check @always_length
#check @sometimes_length
#check @failures_length
#print axioms always_length
#print axioms sometimes_length
#print axioms failures_length

-- Not in the paper: the "Rigidity Theorem" of July 2026 (PROOF_rigidity.md in the repository)
#print Unambiguous
#check @rigidity_step
#check @rigidity_rules
#check @fuse_collision
#check @fuse_not_reversible
#print axioms rigidity_step
#print axioms rigidity_rules
#print axioms fuse_not_reversible
