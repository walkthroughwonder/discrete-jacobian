# High-Tier Rust Stress & Full 55/55 Holdout Resolution (`dj_sweeper` + Lean 4.36.0)

Executed via `./run_certifying_pipeline.sh` using the zero-dependency Rust engine (`implementations/dj_sweeper`) and verified by the zero-dependency Lean 4.36.0 kernel (`proofs/DiscreteJacobian/`).

## 1. Complete 55/55 Resolution of the `(4,4)` Holdout Class (`phase1/ia_holdouts_4_4.jsonl`)

The 55 `(4,4)` holdout rules split cleanly into **three mutually exhaustive strata** with **zero unclassified rules remaining**:

| Stratum | Count | Behavior at `(5,5)` & `(5,6)` (`f_min` / `f_max`) | Lean 4.36.0 Certification |
|---|---|---|---|
| **D-IA frontier (`ia = true` at `(4,4)`)** | 12 (7 `2→2` + 5 `1→2` growers) | All 7 `2→2` collide under `f_min` at `(5,5)`; all 5 growers collide under `f_max` at `(4,4)`–`(6,5)` | All 12/12 certified (`Q5certMin55*`, `Q5certMax44*`, `Q5certPendmax*`) |
| **`independent\|phantom`-only (`ia = false` at `(4,4)`)** | **18** (17 `2→2` fresh-vertex entries [= 16 distinct up to `v1↔v2` α-renaming] + 1 isolated-loop grower `#49`) | **All 17/17 `2→2` entries shatter at `(5,5)` under BOTH `f_min` and `f_max`** (4–9 INDEPENDENT collision images at `(5,5)`, 24–89 at `(5,6)`). Sole survivor `#49` (`{(v0,v1)} → {(v0,v1),(v2,v2)}`) adds a disjoint isolated loop and is globally injective. | **All 17/17 newly kernel-certified** (`Holdout0Min55.lean` … `Holdout33Min55.lean`, 0 `sorry`, 0 semantic D1 violations) |
| **`orbit\|replay`-only (`ia = false` at `(4,4)`)** | 25 | **0 collisions** at `(5,5)` and `(5,6)` under both `f_min` and `f_max` (pure finite-orbit / symmetry rewrites) | Rigid through `(5,6)` |

> **Audit note on `#24` vs `#26`:** Entries `#24` (`[[v0,v0],[v0,v0]] → [[v0,v2],[v1,v0]]`) and `#26` (`[[v0,v0],[v0,v0]] → [[v0,v1],[v2,v0]]`) in `phase1/ia_holdouts_4_4.jsonl` are α-equivalent under swapping fresh variables `v1 ↔ v2`; both entries are certified individually to maintain 1-to-1 correspondence with the JSONL index.

## 2. Min-Coherence of Growth Stress Results (All Five `1→2` Growers Under `f_min`)

All five growers (`loop_tail`, `loop_head`, `double_edge`, `pend_out`, `pend_in`) remain **100% `f_min`-coherent (0 collisions)** across every global census and decoration stratum pushed beyond Python's `(5,6)` / `(6,5)` ceiling:

| Census / Stratum | States Checked | `f_min` Collisions (All 5 Growers) | Rust Runtime (total) |
|---|---:|---:|---:|
| `(≤5V, ≤6E)` global multigraphs | 7,379 | 0 | ~0.35 s |
| `(≤6V, ≤5E)` global multigraphs | 1,952 | 0 | ~0.09 s |
| `(≤7V, ≤5E)` global multigraphs *(NEW)* | 2,057 | 0 | ~0.12 s |
| `(≤6V, ≤6E)` global multigraphs *(NEW)* | 10,790 | 0 | ~0.65 s |
| `(≤7V, ≤6E)` global multigraphs *(NEW)* | 12,482 | 0 | ~1.16 s |
| `(≤5V, ≤7E)` global multigraphs *(NEW)* | 31,411 | 0 | ~2.09 s |
| `(≤6V, ≤7E)` global multigraphs *(NEW)* | **57,174** | **0** | **~5.46 s** |
| Decoration strata over 337 pendant-free cores (`≤4V,4E` + `5V,5E`, up to `|V|≤7`, succ `|V|≤8`) *(NEW)* | **35,846** | **0** | **~1.54 s** |

Raw JSON outputs: `q5_rust_stress_report.json` and `holdouts_43_rust_report.json`.
