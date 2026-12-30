# Reversible schedulers for graph rewriting: Lean 4 development

Formal proofs of the results listed in [../README.md](../README.md), of the "Rigidity Theorem" of July 2026, and of the
result on two vertices of August 2026 ([../../PROOF_two_vertices.md](../../PROOF_two_vertices.md)).
Lean 4.36.0, core library only (no Mathlib).

    lake build                   # about two minutes on two processor cores
    lake env lean Audit.lean     # prints the statements and the axioms they depend on (output: audit.txt)

No `sorry`, no `native_decide`, no axioms of its own: everything depends at most on `propext`,
`Classical.choice` and `Quot.sound`. The sources have 19,044 lines, 3,141 of them tables.

## Where to find the results

Theorem n is result n of ../README.md. The lemmas, the propositions and Table 1 (the schedulers for five rules that do
more than add an edge) are numbered as in a paper draft that is not part of the repository; the Lean statements can be
read without it.

| Result | Lean name | File |
|---|---|---|
| graphs, rules, steps, schedulers | `Graph`, `Rule`, `StepAt`, `Step`, `Scheduler`, `Scheduler.Reversible` | `Sched/Basic.lean` |
| Theorem 1, (i) and (ii) | `all_reversible_iff` | `Sched/Basic.lean` |
| Theorem 1, (i) and (iii) | `every_scheduler_iff` | `Sched/Every.lean`, `Sched/Cancel.lean` |
| Proposition 1, the direction that is used | `no_reversible_scheduler` | `Sched/Search.lean` |
| Theorem 2(a) (forgetting) | `forgetting_mixed`, `forgetting_rule`, `forgetting_connected` | `Sched/Forget.lean`, `Sched/Marked.lean` |
| Theorem 2(b) (symmetry) | `symmetry_rule` | `Sched/Marked.lean` |
| Lemma 1 (counting) | `count_lemma` | `Sched/Halting.lean` |
| Theorem 3(a) (all runs halt) | `halting_connected`, `terminating_connected` | `Sched/Halting.lean` |
| Theorem 3(b) (losing loops or other edges) | `losing_rule` | `Sched/Losing.lean` |
| Corollary 1 (connected left-hand sides) | `connected_rules` | `Sched/Connected.lean` |
| Proposition 2 (left-hand sides that are not connected) | (a) for every n: `fuel_halts`, `fuel_reversible`; for one loop and for five loops: `halting_and_reversible`, `losing_edges_and_reversible`; (b) `catCut_reversible`, `catCut_not_locallyInvertible` | `Sched/Disconnected.lean` |
| Lemma 2 (graded components) | `graded_connected` | `Sched/Graded.lean` |
| Theorem 4 (no symmetry, or no source leaf, or no sink leaf: grow or change nothing) | `Mirror.grow_or_same` | `Sched/NoLeaf.lean` |
| Theorem 4, no symmetry | `rigid_rules`, `rigid_same_length` | `Sched/Rigid.lean` |
| Theorem 4, no source leaf or no sink leaf | `Mirror.no_leaf`; the construction for other left sides: `Mirror.mirror` | `Sched/NoLeaf.lean`, `Sched/Safe.lean`, `Sched/Mirror.lean`, `Sched/Twins.lean`, `Sched/Cells.lean`, `Sched/Links.lean`, `Sched/Frame.lean`, `Sched/Signs.lean` |
| Theorem 5 (forced merging by the splice rule) | `splice_merges`; for one step `splice_merges_one` | `Sched/Splice.lean` |
| Theorem 6 (feed the largest) | `feed_edge`, `feed_leaf`, `feed_leaf_op` | `Sched/Feeding.lean`, `Sched/AddOld.lean`, `Sched/Leaf.lean` |
| Theorem 7 (fair schedulers) | `fair_edge`, `fair_leaf`, `fair_leaf_op` | `Sched/Fair.lean`, `Sched/AddOld.lean`, `Sched/Leaf.lean` |
| Proposition 3 (the schedulers of Table 1) | `cut_table`, `subdivide_table`, `budRule_table`, `flipHead_table`, `flipTail_table`; mirror images: `ReversibleUnder.op` | `Sched/Cut.lean`, `Sched/Subdivide.lean`, `Sched/Run.lean`, `Sched/FlipHead.lean`, `Sched/FlipTail.lean`, `Sched/Leaf.lean` |
| Proposition 4 (the cut has no fair reversible scheduler) | `cut_unfair` | `Sched/Unfair.lean` |
| Theorem 8, the number of rules | `rules_exactly` | `Sched/Distinct.lean`, `Sched/Key.lean`, `Sched/Places.lean` |
| Theorem 8, (i) to (iii) | `classification` | `Sched/Classification.lean`, `Sched/Entry.lean`, `Sched/TableCheck.lean` |
| the 17 and 18 rules | `always`, `sometimes` | `Sched/Lists.lean` |
| the ten of the 18 rules that add an edge, with fair schedulers | `adding`, `adding_fair` | `Sched/Growth.lean` |
| the 1466 certificates | `failures` | `Sched/Failures.lean`, `Sched/Failures/` |
| the July theorem, for one step | `rigidity_step` | `Sched/July.lean` |
| its hypotheses hold for all steps only if R = L | `rigidity_rules` | `Sched/July.lean` |
| the last rule that seemed to be an example collides | `fuse_collision`, `fuse_not_reversible` | `Sched/July.lean` |
| the August theorem: unique predecessors on two vertices exactly if Δ = σΔ | `August.criterion` | `Sched/August.lean` |
| exactly three of the 136 rules of the grammar satisfy it | `August.three_rules`, `August.in_grammar`, `August.three_different`, `August.grammar_136` | `Sched/August.lean` |
| each of the three has two histories with different causal order; six edges are needed | `August.two_orders`, `August.chain_below_six`, `August.same_number` | `Sched/August.lean` |
| it fails with three vertices for the three rules, and on arbitrary graphs for every rule that keeps its vertices and changes something | `August.three_vertices`, `August.global_failure` | `Sched/August.lean` |
| types and induced matches do not get around Theorem 1; a negative condition does | `Escape.typed_induced`, `Escape.whole_components` | `Sched/Escape.lean` |
| reaching every state and merging none are not equivalent | `Escape.reaches_all`, `Escape.merges`, `Escape.both_ways` | `Sched/Escape.lean` |
| the same for infinite graphs | `Infinite.reaches_all`, `Infinite.merges` | `Sched/Infinite.lean` |
| on two vertices some scheduler never merges two states that can move, exactly if (Δ00 − Δ11)(ℓ00 − ℓ11) ≥ 0 and (Δ01 − Δ10)(ℓ01 − ℓ10) ≥ 0; this scheduler | `TwoVertices.some_iff`, `TwoVertices.balanced_iff`; `TwoVertices.heavier_good` | `Sched/TwoVertices.lean` |
| every scheduler does so exactly if Δ = σΔ; 3 + 14 + 119 of the 136 rules; the list of the 17 good ones | `TwoVertices.every_iff`, `TwoVertices.numbers`, `TwoVertices.the_17` | `Sched/TwoVertices.lean` |
| the hypotheses of the July theorem hold for all steps on two vertices exactly if Δ = σΔ | `TwoVertices.july_iff` | `Sched/TwoVertices.lean` |

Not formalised: Hall's theorem (the converse direction of Proposition 1) and the estimates E^(4/3) and E^(4n/3)/n! that
follow from the exact numbers in Theorem 5; Theorems 2, 2′ and 3 of `../SYMMETRY.md`; and everything about small rules with
symmetries, rules with three edges on one side, local invertibility, first failing sizes and the reach of the general
theorems, which comes from the programs in the folder `code`.

## Conventions

* A graph is a list of pairs of natural numbers, considered up to `List.Perm`. A vertex exists only as an end of an edge.
  Only in `Infinite.lean` a graph has any type of vertices and any type of edges.
* `Iso G H` is an injective renaming of the vertices of `G` that carries it to `H`.
* A rule is a pair of graphs; its variables are natural numbers.
* `ReversibleUnder r σ` says that there is a scheduler for `r` that follows the strategy `σ`, and that every such
  scheduler is reversible. The strategies of Table 1 are `CutMove`, `SubMove`, `BudMove`, `HeadMove` and `TailMove`,
  those of Theorem 6 are `FeedEdge` and `FeedLeaf`.
* `NonInterfering` is the hypothesis of Theorems 6 and 7: no step creates a site with a positive load. The site of a match
  is the pair of vertices that receive the new edge, or the vertex that receives a new leaf; its load is the number of
  parallel edges, or of leaves, that are already there.
* `s.run n G` is the graph after `n` steps of the scheduler `s` from `G`. `s.Fair site` says that in every run every
  site of every graph is used again later, hence infinitely often.
* `Halts r G` says that there is no infinite run from `G`. `Conn L` says that a set of vertices that is closed under
  the edges of `L` contains all vertices of `L` or none. `nl L` is `L` without its loops. `Rigid L` says that `nl L`
  has no automorphism except the identity.
* `Mirror.SourceLeaf L x` says that the vertex `x` belongs to one edge of `L` only, and that this edge leaves `x`. In
  `Mirror.SinkLeaf L x` it enters `x`. A vertex with a loop is no leaf.
* In `Mirror.mirror` the links of the frame have `T` edges. `(o s).1` is the direction of the edge between the distances `s`
  and `s + 1` from the hub, and `(o s).2` says whether the vertex at distance `s` is marked by loops. `Safe` says that copies
  of `L` do not use the frame.
* In `symmetry_rule` the list `𝒜` contains all automorphisms of `L`, and `𝒢` consists of pairwise different
  permutations of the old variables that are induced by automorphisms of `R`; the hypothesis `𝒜.length < 𝒢.length`
  expresses that there are more of the latter.

`Sched/Table.lean`, `Sched/Places.lean`, `Sched/Lists.lean` and `Sched/Failures/` are data. They were written by the
programs `gen_table.py`, `gen_tree.py` and `gen_failures.py` in the folder `code`; the kernel checks them.
