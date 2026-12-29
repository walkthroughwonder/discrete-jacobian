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
-- Theorem 4 with symmetries, for left-hand sides without source-leaves or without sink-leaves, and both cases together
#print Mirror.SourceLeaf
#print Mirror.SinkLeaf
#check @Mirror.no_leaf
#check @Mirror.grow_or_same
#check @Mirror.mirror
#print axioms Mirror.no_leaf
#print axioms Mirror.grow_or_same
#print axioms Mirror.mirror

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

-- Not in the paper: the result of August 2026 on two vertices (PROOF_two_vertices.md in the repository)
#print August.UniquePast
#print August.Symmetric
#print August.TwoOrders
#print August.ThreeVertices
#check @August.criterion
#check @August.three_rules
#check @August.in_grammar
#check @August.three_different
#check @August.grammar_136
#check @August.two_orders
#check @August.chain_below_six
#check @August.same_number
#check @August.three_vertices
#check @August.global_failure
#print axioms August.criterion
#print axioms August.three_rules
#print axioms August.in_grammar
#print axioms August.three_different
#print axioms August.grammar_136
#print axioms August.two_orders
#print axioms August.chain_below_six
#print axioms August.same_number
#print axioms August.three_vertices
#print axioms August.global_failure

-- Not in the paper: which changes of the setting get around Theorem 1 (Sched/Escape.lean)
#print Escape.TypedInduced
#print Escape.Whole
#check @Escape.typed_induced
#check @Escape.whole_components
#check @Escape.both_ways
#check @Escape.reaches_all
#check @Escape.merges
#print axioms Escape.typed_induced
#print axioms Escape.whole_components
#print axioms Escape.both_ways
#print axioms Escape.reaches_all
#print axioms Escape.merges

-- Not in the paper: the Garden of Eden question for infinite graphs, one step at a time (Sched/Infinite.lean)
#print Infinite.Any
#print Infinite.starOut
#print Infinite.starIn
#check @Infinite.reaches_all
#check @Infinite.covered
#check @Infinite.merges
#print axioms Infinite.reaches_all
#print axioms Infinite.covered
#print axioms Infinite.merges

-- Not in the paper: when does a rule on two vertices have a scheduler that never merges (Sched/TwoVertices.lean)
#print TwoVertices.Good
#print TwoVertices.Balanced
#print TwoVertices.Heavier
#print TwoVertices.weight
#check @TwoVertices.some_iff
#check @TwoVertices.balanced_iff
#check @TwoVertices.heavier_exists
#check @TwoVertices.heavier_good
#check @TwoVertices.every_iff
#check @TwoVertices.july_iff
#check @TwoVertices.numbers
#check @TwoVertices.the_17
#print axioms TwoVertices.some_iff
#print axioms TwoVertices.balanced_iff
#print axioms TwoVertices.heavier_exists
#print axioms TwoVertices.heavier_good
#print axioms TwoVertices.every_iff
#print axioms TwoVertices.july_iff
#print axioms TwoVertices.balanced_iff_numbers
#print axioms TwoVertices.symmetric_iff_numbers
#print axioms TwoVertices.numbers
#print axioms TwoVertices.the_17
