# deeper/

Checks of the random-order section of [`../CCC_CROSSOVER.md`](../CCC_CROSSOVER.md): what is proved, what is
certified, what depends on a convention. Start with [`DEEPER.md`](DEEPER.md); its
section 0 is a table of every claim with what verifies it.

| File | What it is |
|---|---|
| [`DEEPER.md`](DEEPER.md) | the write-up |
| [`PREDICTION.md`](PREDICTION.md) | the prediction registered before the run that tested it (kept byte for byte; its SHA-256 is in `DEEPER.md`) |
| [`ccc_deep.cpp`](ccc_deep.cpp) | `ccc_random.cpp` plus: fixed-point certificates, labelled measure, Perron bounds, quasi-stationary distribution, mutual information, planted-bug builds |
| [`ccc_cert_check.py`](ccc_cert_check.py), [`ccc_cert_check.cpp`](ccc_cert_check.cpp) | independent checkers of those certificates (nauty; no code shared with `ccc_deep.cpp`) |
| [`ccc_exact.py`](ccc_exact.py) | exact rational solution with a certificate, E <= 6 |
| [`ccc_exact_check.py`](ccc_exact_check.py), [`ccc_exact_check.wl`](ccc_exact_check.wl) | substitution checkers of the exact certificates (Python; 32 lines of Wolfram Language) |
| [`ccc_exact_small_support.py`](ccc_exact_small_support.py) | the exact fraction at E = 8 |
| [`ccc_small_exact.py`](ccc_small_exact.py) | exact small cases: Perron roots as algebraic numbers, mutual information, labelled measure, the control rule |
| [`ccc_labelled_check.py`](ccc_labelled_check.py) | labelled measure with nauty's automorphism counts |
| [`ccc_closed_classes.py`](ccc_closed_classes.py) | closed classes without a frozen universe, from the checked move data |
| [`ccc_small_v.cpp`](ccc_small_v.cpp) | separate program for universes on at most 3 or 4 vertices, any E |
| [`ccc_critical_pairs.py`](ccc_critical_pairs.py) | where the update order matters |
| [`wolfram_regenerate.wl`](wolfram_regenerate.wl), [`ref_fingerprint.py`](ref_fingerprint.py) | the system regenerated from the rule text in Wolfram Language, and the same fingerprint from the Python reference |
| [`wolfram_exact.wl`](wolfram_exact.wl) | the exact chain solved a second time, in Wolfram Language |
| [`AUDIT.md`](AUDIT.md) | audit of 2026-12-20: what was rerun from a fresh clone, what second implementations confirmed, what was wrong and how it was corrected |
| [`audit/`](audit/) | the audit's programs and their outputs |
| [`certificates/`](certificates/) | exact certificates E = 2 to 6 |
| [`results/`](results/) | every result file quoted in `DEEPER.md` |

The Lean proofs are in [`../proofs/DiscreteJacobian/Crossover/`](../proofs/DiscreteJacobian/Crossover/).
The fixed-point certificates themselves are not in the repository (3 GB for
E = 10); `ccc_deep --cert-dir` writes them again in about 40 minutes.
