# High-Tier Rust Stress & Complete Global 55/55 Holdout Resolution (`dj_sweeper` + Lean 4.36.0)

Executed via `./run_certifying_pipeline.sh` using the zero-dependency Rust engine (`implementations/dj_sweeper`) and verified by the zero-dependency Lean 4.36.0 kernel (`proofs/DiscreteJacobian/`).

## 1. Complete 55/55 Global Resolution of the `(4,4)` Holdout Class (`phase1/ia_holdouts_4_4.jsonl`)

The 55 entries in `phase1/ia_holdouts_4_4.jsonl` represent **39 distinct rules up to α-renaming** and split cleanly into **three mutually exhaustive strata** with **zero unclassified rules remaining**:

| Stratum | JSONL Entries (Distinct Rules) | Behavior at `(5,5)` & `(5,6)` (`f_min` / `f_max`) | Lean 4.36.0 Kernel Certification |
|---|---|---|---|
| **D-IA frontier (`ia = true` at `(4,4)`)** | 12 (9 distinct: 4 `2→2` + 5 `1→2` growers) | All 7 `2→2` entries collide under `f_min` at `(5,5)`; all 5 growers collide under `f_max` at `(4,4)`–`(6,5)` **and are globally injective under `f_min` across ALL finite multigraphs `(V, E)`** | • All 12/12 collisions certified (`Q5certMin55*`, `Q5certMax44*`, `Q5certPendmax*`) with global `IsSemanticD1` + `UnconditionallyIndependent` (+ `IsD3Strict` on all `2→2`)<br>• **All 5/5 growers globally proved `f_min`-injective** (`q5_all_five_growers_fmin_globally_injective`, `q5_min_vs_max_policy_separation`) |
| **`independent\|phantom`-only (`ia = false` at `(4,4)`)** | **18** (**16 distinct**: 17 `2→2` fresh-vertex entries [= **15 distinct**] + 1 isolated-loop grower `#49`) | **All 17/17 `2→2` entries shatter at `(5,5)` under BOTH `f_min` and `f_max`** (0 semantic D1 violations across all 1,603 states of `(5,5)`):<br>• `(5,5)`: **`4–9` collision images under `f_min`**, **`3–9` under `f_max`** (`#4` and `#21` have `3`)<br>• `(5,6)`: **`24–89` collision images under `f_min`**, **`23–87` under `f_max`** (8 entries have `23`)<br>• Sole survivor **`#49`** (`{(v0,v1)} → {(v0,v1),(v2,v2)}`) adds a disjoint isolated loop and is globally injective. | • **All 17/17 `2→2` entries kernel-certified** (`Holdout0Min55.lean` … `Holdout33Min55.lean`) with global `IsSemanticD1` + `UnconditionallyIndependent` (strict vertex growth)<br>• **`#49` globally proved injective** across ALL finite multigraphs (`DiscreteJacobian.holdout_49_globally_injective`) |
| **`orbit\|replay`-only (`ia = false` at `(4,4)`)** | 25 (**14 distinct**) | **0 independent collisions at ANY `(V, E)` tier globally**: every single one has exact local labeled return order **2** (17 entries) or **3** (8 entries), so any colliding pair is mutually reachable in `k ∈ {2, 3}` forward steps | **Globally closed in Lean 4** across ALL finite multigraphs (`DiscreteJacobian.all_25_orbit_replay_holdouts_globally_no_independent_collision`) |

> **Audit note on α-equivalent duplicate pairs among the 17 `2→2` entries:** There are **two** α-equivalent pairs in `phase1/ia_holdouts_4_4.jsonl`, giving **15 distinct `2→2` fresh-vertex rules** (16 distinct across all 18 `independent|phantom`-only entries including `#49`):
> 1. `#24` (`[[v0,v0],[v0,v0]] → [[v0,v2],[v1,v0]]`) ≡ `#26` (`[[v0,v0],[v0,v0]] → [[v0,v1],[v2,v0]]`) under `v1 ↔ v2`
> 2. `#29` (`[[v0,v0],[v0,v0]] → [[v1,v0],[v2,v1]]`) ≡ `#32` (`[[v0,v0],[v0,v0]] → [[v1,v2],[v2,v0]]`) under `v1 ↔ v2` + RHS multiset edge swap
>
> All 17 JSONL entries are certified individually to maintain 1-to-1 correspondence with the JSONL index.

Total runtime of `dj_sweeper holdouts-stress` across all 43 non-IA holdouts (including full `(5,5)` semantic D1 verification + `(5,5)` and `(5,6)` `f_min`/`f_max` sweeps + 17 Lean witness emissions): **7.48 s** (`holdouts_43_rust_report.json`).

## 2. Min-Coherence of Growth — Now Proved Globally in Lean 4 (Confirmed by Rust Stress)

> **Theorem (`DiscreteJacobian.q5_all_five_growers_fmin_globally_injective` & `q5_min_vs_max_policy_separation`, see `../../PROOF_q5_min_coherence.md`):** The Q5 Min-Coherence of Growth conjecture is **TRUE globally across all finite directed multigraphs `(V, E)`** for all five `1→2` growers (`loop_head`, `loop_tail`, `double_edge`, `pend_out`, `pend_in`), proved in zero-dependency Lean 4.36.0 via Double-Minimum Image Exchange inside `T`'s canonical labeling.

Empirical stress cross-check: all five growers remain **100% `f_min`-coherent (0 collisions)** across every global census (Burnside-exact through `(6,7) = 57,174`) and across the exhaustive decoration stratum over **all 805 pendant-free cores up to `(≤5V, ≤5E)`** (including the empty graph and all 468 `≤4V, 5E` cores):

| Census / Stratum | States Checked | `f_min` Collisions (All 5 Growers) | 5-Grower Sweep Time (per-rule range) |
|---|---:|---:|---:|
| `(≤5V, ≤6E)` global multigraphs | 7,379 | 0 | 268.1 ms (41.2–62.2 ms) |
| `(≤6V, ≤5E)` global multigraphs | 1,952 | 0 | 72.8 ms (10.8–16.9 ms) |
| `(≤7V, ≤5E)` global multigraphs *(NEW)* | 2,057 | 0 | 89.5 ms (13.0–21.3 ms) |
| `(≤6V, ≤6E)` global multigraphs *(NEW)* | 10,790 | 0 | 554.8 ms (83.7–128.8 ms) |
| `(≤7V, ≤6E)` global multigraphs *(NEW)* | 12,482 | 0 | 834.1 ms (120.2–187.7 ms) |
| `(≤5V, ≤7E)` global multigraphs *(NEW)* | 31,411 | 0 | 1,428.5 ms (221.0–335.7 ms) |
| `(≤6V, ≤7E)` global multigraphs *(NEW)* | **57,174** | **0** | **3,563.2 ms (526.1–810.8 ms)** |
| Decoration strata over **ALL 805** pendant-free cores (`≤5V, ≤5E` incl. empty; decorated `|V|≤7`, succ `|V|≤8`) *(NEW)* | **119,014** (`2 × 59,507`: `pend_out` + edge-reversed `pend_in`) | **0** | **3,681.2 ms** |

Total end-to-end `dj_sweeper q5-stress` runtime (including all census enumerations + decoration generation): **11.62 s** (`q5_rust_stress_report.json`).

Raw JSON outputs: `q5_rust_stress_report.json` and `holdouts_43_rust_report.json`. Full 50-module certificate index: `../registry.json`.
