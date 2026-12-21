# Audit of deeper/, 2026-12-20

What was audited: everything that commits `4dba1ac` and `7dfae06` added to
this repository (this folder, the Lean files under
`proofs/DiscreteJacobian/Crossover/`, the paragraph added to
`CCC_CROSSOVER.md`), and the sixth post of the Wolfram Community thread, which
summarises it. The audit was asked for before a repair of the first defect
below was committed.

The short version:

* **No result changed.** Every probability, count, root and bit value in
  [`DEEPER.md`](DEEPER.md) was reproduced, most of them twice: once by running the
  published commands in a fresh public clone, once by a second implementation
  written for this audit.
* **Twelve things were wrong in how the results were written up or wired into
  the repository**, all introduced by the two commits under audit. The two that matter: a generated Lean
  file was edited by hand, so the repository's own pipeline silently removed
  the new proofs from the build; and a factor quoted for 10 labelled points
  belongs to 8 points (on 10 points the effect is nine times larger). The
  second one is also in post 6.
* **Three gaps were closed**: the lists of universes are now shown to contain
  no repeats; the labelled measure at E = 10 is recomputed with nauty's
  weights; the results that had one implementation now have two.

## 1. What was wrong

| # | Defect | Where | How it was found | Correction |
|---|---|---|---|---|
| 1 | `proofs/DiscreteJacobian.lean` is written by `run_certifying_pipeline.sh` (and by the Rust sweeper). Commit `4dba1ac` added an import to it by hand. After one run of the pipeline the import is gone, the crossover modules are no longer built, and `lake env lean VerifyCrossoverAxioms.lean` fails. The same line conflicts with open pull request 3. | `proofs/` | running the pipeline on a scratch copy of main | the import is removed; `VerifyCrossoverAxioms` becomes a build target of its own in `proofs/lakefile.toml`. Pipeline before and after: 62 of 62 theorems, source scan clean. A trial merge of pull request 3 has no conflict and its pipeline passes (71 of 71). |
| 2 | The commands of section 12 did not run as written: `--cert-dir CERT` and `BUG1` need folders nobody creates (`FATAL: cannot write certificate`), `cd proofs` left every later command in the wrong folder, and `NAUTY` and the Python packages were not explained. | `DEEPER.md` section 12 | running the block verbatim in a fresh clone | `mkdir -p CERT BUG1`, a subshell for the Lean line, one comment naming what is needed |
| 3 | "For a random labelled multigraph on 10 points ... at E = 8 it is about 230 times smaller." The factor 230 (exactly 234) is for 8 points. On 10 points the E = 8 figure is 2,102 times smaller. | `DEEPER.md` summary, `CCC_CROSSOVER.md` (paragraph of 2026-12-18), post 6 | recomputing the labelled measure for every n | both figures are now given, each with its number of points |
| 4 | The table of Lean theorems left out hypotheses: a, b, c different, k >= 1, and j >= 1 where a restart is involved. As worded, the row for `restartSink_fat` is false at j = 0. The row for `fat_aeon_frozen` did not say that the frozen ending is one particular triangle. | `DEEPER.md` section 3 | reading each statement in the Lean source against its row | hypotheses stated; rows corrected. The Lean files are unchanged. |
| 5 | `multiStepIso_length_le` is named in the table as depending only on the standard axioms, but `VerifyCrossoverAxioms.lean` did not print it; `clock_periodic` was printed but not in the table. | `proofs/VerifyCrossoverAxioms.lean`, `DEEPER.md` section 3 | comparing the two lists | the file now prints all 15 (checked: `propext`, `Classical.choice`, `Quot.sound` only); the table has the missing row |
| 6 | Three ranges were quoted tighter than the data. Labelled measure for n from 8 to 100: "1.1e-5 to 2.4e-5" at E = 9 and "1.1e-5 to 1.8e-5" at E = 10, and only 8 values of n had been computed; the true ranges over all 93 values are 1.07e-5 to 2.45e-5 and 1.09e-5 to 1.77e-5. Bits kept by the second cycle: "71% to 83%" is 70.7% to 83.1%. Bits after five cycles: "3.2 to 3.6" is 3.17 to 3.60. | `DEEPER.md` sections 2 and 8 | strict comparison instead of comparison after rounding | ranges widened to what holds strictly |
| 7 | The Penrose section credited his 2006 paper with the word "aeon" and with an endless succession. That paper says "phase" and does not say in so many words that the sequence never ends; it also does not tie black-hole evaporation to the Second Law (the 2014 paper does). Post 6 names only the 2006 paper. | `DEEPER.md` section 10, post 6 | putting each item to the text of the paper again, one question at a time | items 4 and 6 now cite the 2014 paper, Meissner and Penrose (2025) and Tod (2024); the verdict is unchanged |
| 8 | "E = 6 was tried once and did not return within the five-minute limit" (Wolfram exact solve). What happened was a gateway error of the hosted kernel, with no result. It happened again twice in this audit. | `DEEPER.md` section 11 | trying again | the sentence now says what happened |
| 9 | Loose wording: a "closed class" was defined as any set the chain cannot leave (it must also be connected); "entered a clock" was used where the exception at E = 4 is not a clock; "400 big bangs" holds for the uniform start, the labelled start was followed for 300. | `DEEPER.md` sections 1 and 7 | reading | reworded |
| 10 | The name of OEIS A292315 was quoted without its ending ("for n >= 0"). | `DEEPER.md` section 4 | reading the entry again | quoted in full |
| 11 | A four-word quotation attributed to Danos and others ("or a frozen state") could not be found again in what a search returns of the paper. | `DEEPER.md` section 9 | looking every source up again | the quotation is removed; the reference and the statement it supports (a graph to which no rule applies is a normal form) stay |
| 12 | The certificate checkers never tested that no universe is listed twice. `DEEPER.md` said so, and leaned on the count; but a count cannot rule out one repeat together with one omission. | `DEEPER.md` section 6 | reading the argument | tested now, see section 3 below: no repeats for any E from 2 to 10 |

Defects 3 and 7 are also in post 6 of the Wolfram Community thread; a
corrected text of the post was prepared together with this report.

Two things in how the work was done, not in its content: commit `4dba1ac`
was pushed without looking at the open pull requests and without running the
repository's own pipeline. Both are now done before anything is proposed.

## 2. Rerun from a fresh public clone

A new clone of the public repository at `7dfae06`, nothing copied from the
working directories of 2026-12-18.

| What | Result |
|---|---|
| `lake build` of the whole Lean project | completes, 192 jobs, 47 seconds; the 14 printed theorems use only standard axioms |
| `ccc_exact.py 5` | writes `certificates/E5.json` again; git sees no change; `ccc_exact_check.py` passes |
| `ccc_deep --deep`, E = 2 to 10 | all 72 result rows identical to the committed ones, timings aside; all 45 certificate and move-data files byte for byte identical to the ones the nauty checkers verified on 2026-12-18 |
| `ccc_cert_check.py`, E = 8 | 533,046 universes, 2,468,664 matches, no failure, 136 seconds |
| `ccc_cert_check.cpp`, E = 9 | 3,999,187 universes, 23,043,280 matches, no failure, 98 seconds |
| `ccc_cert_check.cpp`, E = 10, in two halves | 31,412,182 universes, 218,460,407 matches, 161,225,993 links, no failure, 18 minutes |
| `ccc_closed_classes.py`, E = 2 to 10 | 10 rows, identical |
| `ccc_exact_small_support.py`, E = 8 | 77322349043/596789889696000 |
| `ccc_labelled_check.py`, `ccc_small_exact.py`, `ccc_critical_pairs.py` | run as written, outputs as stated in `DEEPER.md` |
| `ccc_small_v.cpp -DV=4`, E = 2 to 16 | 15 rows, identical, 288 seconds |
| planted bug 1 | the wrong build reports 0 violations for E = 2 to 6; `ccc_cert_check.py` rejects its E = 5 certificate with 319 failures |
| `check_deeper.py`, and `check_note.py` of the earlier audit (top-level `audit/`) | 75 of 75; 304 numbers, none flagged |
| `wolfram_regenerate.wl`, `wolfram_exact.wl`, loaded by a Wolfram kernel from GitHub at `7dfae06` | fingerprints for E = 3, 4, 5 and exact solutions for E = 4, 5 equal the recorded ones |
| relative links in the four edited files; SHA-256 of `PREDICTION.md` | 86 links, none broken; the hash is the registered one |

Not rerun: the Python checker at E = 9 (the C++ checker covers every universe
there). No tracked file was changed by any of these runs.

## 3. Second implementations

All in [`audit/`](audit/), written for this audit from the rule text and the file
formats, without code from `ccc_deep.cpp` or from the scripts of this folder.

| Claim in `DEEPER.md` | Program | Result |
|---|---|---|
| the lists of universes are complete (7) | [`audit_nauty.cpp`](audit/audit_nauty.cpp) | E = 2 to 10: every record is a valid universe; no two records have the same nauty canonical form; counts by number of vertices equal the rows of OEIS A136564 for E <= 7 and A050929 on at most four vertices; frozen and immortal counts equal the all-orders analysis |
| the exact fractions at E = 2, 3, 7, 8 (8, 9, 10) | [`audit_chain.py exact`](audit/audit_chain.py) | 2/11, 23/52, 0, 77322349043/596789889696000 by a single pass in exact fractions; cycles in the way at E = 4, 5, 6, as stated |
| Perron roots and classes (14) | [`audit_chain.py perron`](audit/audit_chain.py), [`audit_perron_block.py`](audit/audit_perron_block.py) | E = 4 to 10: the same numbers of classes (5, 11, 24, 80, 395, 2,098, 12,686), the same leading classes and the same roots to 13 digits; at E = 10 the root lies between 0.7283599121338262 and 0.7283599121338272, inside the published bounds. Floating point, no directed rounding. |
| quasi-stationary distribution (15) | [`audit_chain.py qsd`](audit/audit_chain.py) | left Perron vector by a sparse linear solve: the three columns of the table for E = 4 to 8, to every digit printed |
| bits that survive (16) | [`audit_chain.py info`](audit/audit_chain.py) | the rows for E = 4, 5, 6, to the three decimals printed |
| labelled measure (17) | [`audit_nauty.cpp`](audit/audit_nauty.cpp), [`audit_labelled.py`](audit/audit_labelled.py) | weights from nauty's automorphism counts for E <= 10 (E = 10 is new); the identity holds for n = 1 to 30; every cell of both tables; every n from 3 to 100 |
| four vertices, the registered prediction (18) | [`audit_v4.cpp`](audit/audit_v4.cpp) | E = 2 to 15: the same numbers of states, frozen states and immortal states as `ccc_small_v.cpp`, and the same classes: the clocks exactly as predicted for E = 11 to 15 (none at 11 and 13), the exception at E = 4 |
| the whole chain, end to end | [`audit_sim.py`](audit/audit_sim.py) | 200,000 labelled universes followed for each of 12 settings (E = 3 to 6; uniform over classes, n = E points, 10 points): the share that never freezes is within 1.7 standard errors of the exact value every time |
| every table cell of `DEEPER.md` | [`audit_numbers_1.py`](audit/audit_numbers_1.py), [`audit_numbers_2.py`](audit/audit_numbers_2.py) | 387 comparisons with the result files, exact arithmetic where the note claims exactness; none fails against the corrected note |

## 4. Sources looked up again

* OEIS A052171, A136564, A050929, A292315: fetched; the terms, the rows and
  the comment on Fermat numbers are as used. A292315 also gives the density
  1/4.
* Penrose, EPAC 2006: fetched and questioned item by item (see defect 7).
  Penrose 2014, Eckstein 2023, Meissner and Penrose 2025: abstracts read as
  returned by a search of the publisher's and arXiv's pages. Tod 2024: one
  excerpt.
* Citations of section 9: every reference was found again with the journal,
  volume and year given there (Newman, Plump twice, Björner, Lovász and Shor,
  Bond and Levine, Heckel, Lajios and Menge, Behr, Danos and others, Darroch
  and Seneta, van Doorn and Pollett, Champagnat and Villemonais, Kemeny and
  Snell, Norris Theorem 1.3.2, Wolfram, Novelli, Thibon and Thiéry). One
  quotation was not found again (defect 11).
* Still not read: *Cycles of Time*.

## 5. What this audit did not do

* It did not make anything formal that was not formal before. The Lean kernel
  covers section 3 of `DEEPER.md` and nothing about probabilities.
* The second implementations stop at E = 8 for the quasi-stationary
  distribution and at E = 6 for the bits (memory), and at E = 15 for the second four-vertex program: its run at E = 16 (12.5
  million universes) was cut off by a two-hour limit and was not repeated. For
  E = 16 there is the published program, rerun here with an identical row, and
  the state count from OEIS.
* The certified intervals at E = 9 and 10 rest, as before, on two checkers
  written by the same author as the program they check. They share no code
  with it and both use nauty, but they are not an outside review.
* Wolfram Language still gives no exact solution at E = 6.

## 6. Run the audit again

```
# CERT is the folder written by ccc_deep --cert-dir (DEEPER.md section 12);
# NAUTY is a built nauty 2.8.8 source directory
cd deeper/audit
g++ -O2 -std=c++17 -I NAUTY -o audit_nauty audit_nauty.cpp NAUTY/nauty.a
for E in 2 3 4 5 6 7 8 9 10; do ./audit_nauty ../../CERT $E > results/nauty_sums_E$E.json; done   # 2 minutes
python3 audit_labelled.py
python3 audit_numbers_1.py && python3 audit_numbers_2.py
for E in 4 5 6 7 8 9; do python3 audit_chain.py perron ../../CERT $E; done
python3 audit_perron_block.py ../../CERT 10        # 5 GB of memory
for E in 4 5 6 7 8; do python3 audit_chain.py qsd ../../CERT $E; done     # E = 8 takes 9 minutes
for E in 4 5 6; do python3 audit_chain.py info ../../CERT $E; done
for E in 2 3 4 5 6 7 8; do python3 audit_chain.py exact ../../CERT $E; done
g++ -O2 -std=c++17 -I NAUTY -o audit_v4 audit_v4.cpp NAUTY/nauty.a && ./audit_v4 2 15     # E = 15 alone takes half an hour
python3 audit_sim.py 200000                         # 10 minutes
```
