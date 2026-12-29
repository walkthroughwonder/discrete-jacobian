# Programs

Python 3 and C++17. The C++ programs use nauty 2.8.8 for isomorphism tests, `check_schedulers.py` uses the Python package
pynauty, and all other Python programs have their own isomorphism test and need only the standard library. Compile with
`make NAUTY=/path/to/nauty`, then `./run_all.sh` recomputes everything. All results are included, so the programs can also
be run one at a time.

A rule is written like `aa bc -> ab ca`, a graph like `0>0 1>2`.

| Program | Result | What it computes | Used in |
|---|---|---|---|
| `gen_rules.py` | `rules_python.json`, `rules.txt` | the 1501 rules with one or two edges on each side | Theorem 8 |
| `classify.cpp` | `full5.jsonl`, `extra6.jsonl`, `extra8.jsonl` | for each rule and each number of edges: active graphs, successors, a maximum matching, a certificate if the matching fails; local invertibility by Proposition 5 | Sect. 6 |
| `certs.py` | `certs.json` | the certificate at the first failing size for each of the 1466 rules | Theorem 8(iii) |
| `gen_failures.py`, `gen_table.py`, `gen_tree.py` | files in `../lean/Sched` | the certificates, the list of rules and the lookup tables as Lean data | Sect. 7 |
| `local_inverse.py` | `local_inverse.json` | local invertibility straight from the definition, without Proposition 5 | Appendix C |
| `first_failure.py`, `first_failure8.py` | `first_failure.json`, `*.log` | first failing sizes, second and independent program | Table 2, "Small experiments mislead" |
| `halting.cpp` | `halting.jsonl` | the hypotheses of Theorem 3 for each rule, with graphs A1 and A2 of at most four edges; a search is given up when a graph has more than 12 edges or more than 3000 graphs have been reached | Sect. 6 |
| `check_schedulers.py` | `check_schedulers.log` | runs the 18 schedulers of Theorem 6 and Table 1 on all graphs with at most seven edges and tests that they are injective | Sect. 5 |
| `numbers.py` | `numbers.log` | every number about the 1501 rules that the paper quotes | Sects. 1, 6 |
| `three/gen3.py`, `three/three.cpp` | `three/rules.txt`, `three/upto6.txt`, `three/upto7.txt` | rules with at most three edges on each side that only rearrange edges: certificates with at most seven edges | Sect. 9 |
| `three/star.py` | `three/star.log` | the certificate with 12 edges for the star with three leaves | Sect. 9 |
| `three/verify_three.py` | `three/verify_three.log` | checks all these certificates again, without nauty | Sect. 9 |
| `right3/gen_right3.py`, `right3/first_size.cpp`, `right3/summary.py` | `right3/size6.txt`, `right3/size7.txt`, `right3/summary.log` | the 13,034 rules with one or two edges on the left and three on the right: first failing sizes up to seven edges, local invertibility | Sects. 6, 9 |
| `right3/interfere.cpp` | `right3/interfere.log` | which of the 95 rules that add one edge to two edges are non-interfering (62) | Sect. 6 |
| `fair/fair_test.cpp` | `fair/fair_test.log` | the five rules of Table 1: which edges of the graphs with at most six edges can be used in the first or second step under a reversible scheduler | end of Sect. 5 |
| `symmetric/` | lists for all rules with symmetries up to six edges | Theorem 4 without its assumptions: up to seven edges without loops, up to six with loops. Not part of `run_all.sh`; the commands are in `symmetric/README.md` | Sect. 9, `../SYMMETRY.md` |
| `july_sweep.py`, `fusecert_4_5.json` | `july_sweep.log` | not in the paper: compares the sweeps of July 2026 (folder `../../phase1` of the repository) with the classification; the certificate for the last rule that they left open | `../README.md` |

The remark on the rule `ab -> bc ca` in Sect. 9 ("up to six edges it suffices to merge graphs in pairs") is the field
`fibre` in the output of `./classify 6 "ab -> bc ca "`.

`run_all.sh` takes about half an hour; most of that is `check_schedulers.py` and `right3/first_size`.
