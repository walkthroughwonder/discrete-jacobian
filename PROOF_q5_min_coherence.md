# Min-Coherence of Growth: Complete Proof & Policy-Separation Theorem (Q5)

**Theorem (Q5 Min-Coherence of Growth — Resolved Positively).**
Consider the five strictly edge-growing (`1 → 2`) D-IA frontier rules from `phase1/ia_holdouts_4_4.jsonl` (entries `#50`–`#54`, injective matching over finite directed multigraphs):

| Index | Rule | Rewrite `L → R` | Added Edge |
|---:|---|---|---|
| `#50` | `grower_loop_head` | `{(a, b)} → {(a, b), (b, b)}` | loop `(b, b)` at non-loop head `b` |
| `#51` | `grower_loop_tail` | `{(a, b)} → {(a, a), (a, b)}` | loop `(a, a)` at non-loop tail `a` |
| `#52` | `grower_double_edge` | `{(a, b)} → {(a, b), (a, b)}` | duplicate of non-loop edge `(a, b)` |
| `#53` | `grower_pend_out` | `{(a, b)} → {(a, b), (b, c)}` (`c` fresh) | sink-leaf `(b, c)` at non-loop head `b` |
| `#54` | `grower_pend_in` | `{(a, b)} → {(a, b), (c, a)}` (`c` fresh) | source-leaf `(c, a)` at non-loop tail `a` |

For **every** rule `ρ` among these five, across **all** finite directed multigraphs `S₁, S₂, T` of arbitrary vertex and edge counts `(V, E)` (connected or disconnected, with arbitrary loops and parallel edges):

1. **(Global `f_min` Injectivity)** If `T = f_min(S₁) = f_min(S₂)`, then **`S₁ ≅ S₂`**. Equivalently, no `f_min` collision exists at any tier `(V, E)`.
2. **(Exact `f_min` vs. `f_max` Policy Separation)** Every one of the five rules simultaneously admits a certified, unconditionally independent `f_max` collision (`Q5certMax44{10,11,12}`, `Q5certPendmax{5602,5603}`), while being globally injective under `f_min`.

---

## 1. The Core Mechanism: Double-Minimum Image Exchange

Recall the definition of the canonical min-successor map:

$$f_{\min}(S) \;=\; \min_{U \in \mathrm{succ}_\rho(S)} \min_{\pi \in \mathrm{Bij}(\mathbb{N})} \mathrm{sort}(\pi(U)).$$

A key earlier observation (`PENDANT_COHERENCE.md`) showed that naive forward site prediction ("`f_min` extends at the minimal canonical vertex of `canon(S)`") is **false** on disconnected graphs such as `out-cherry ⊔ 2-cycle`, because adding a pendant can reshuffle component order in `canon(T)`.

The proof bypasses forward component-reshuffling completely by working **backward inside the fixed canonical vertex labeling of the shared image `T`**. Because `f_min` is a **double minimum** ($\min_U \min_\pi$), any competing successor $U \in \mathrm{succ}_\rho(S_2)$ satisfies

$$T \;\le_{\mathrm{lex}}\; \mathrm{canon}(U) \;\le_{\mathrm{lex}}\; \mathrm{sort}(\mathrm{id}(U)) = \mathrm{sort}(U).$$

We need only construct a single legal successor $U$ of $S_2'$ (the preimage copy of $S_2$ sitting directly inside $T$'s canonical labels) with $\mathrm{sort}(U) <_{\mathrm{lex}} T$ under the **identity bijection** $\pi = \mathrm{id}$.

### Lemma 1 (Strict Sorted-List Insertion Exchange)
Let `xs` be any finite multiset of edges and `e₁ < e₂` strictly in lexicographic edge order `Edge = ℕ × ℕ`. Then

$$\mathrm{sort}(xs \sqcup \{e_1\}) \;<\!_{\mathrm{lex}}\; \mathrm{sort}(xs \sqcup \{e_2\}).$$

*Proof.* By induction on the sorted list $ys = \mathrm{sort}(xs)$: inserting $e_1$ versus $e_2$ produces identical prefixes on all elements $< e_1$. If no element $\ge e_1$ remains ($ys = []$), the $e_1$-list places $e_1$ while the $e_2$-list places $e_2 > e_1$. Otherwise, at the first element $y \ge e_1$, the $e_1$-list places $e_1$ while the $e_2$-list places $e_2 > e_1$ (if $e_2 \le y$), places $y > e_1$ (if $e_1 < y < e_2$), or places $y = e_1$ and recurses to the sorted tail. ∎

---

## 2. Proof for All Five Growers

Let `T = f_min(S₁) = f_min(S₂)` (so `T = sort(T)` is canonical, and for each $i \in \{1,2\}$ and every $U \in \mathrm{succ}_\rho(S_i)$, $T \le_{\mathrm{lex}} \mathrm{sort}(U)$). Transporting the two concrete steps into `T`'s canonical labeling yields states $S_1' \cong S_1$ and $S_2' \cong S_2$ with $T = S_1' \sqcup \{e_1\} = S_2' \sqcup \{e_2\}$ as edge multisets.

### Case A: `grower_loop_tail` (`e_i = (a_i, a_i)` with non-loop `(a_i, b_i) ∈ S_i'`, `a_i ≠ b_i`)
* If `a₁ = a₂`, then $S_1' = T \setminus \{(a_1, a_1)\} = S_2'$, so `S₁ ≅ S₂`.
* Otherwise assume WLOG `a₁ < a₂`. Because `(a₁, b₁)` is a non-loop edge (`a₁ ≠ b₁`), it cannot equal the self-loop `(a₂, a₂)`, so **`(a₁, b₁) ∈ S₂'`**. Firing `grower_loop_tail` on `S₂'` at `(a₁, b₁)` yields the legal successor `U = S₂' ⊔ {(a₁, a₁)}`. Since `a₁ < a₂`, `(a₁, a₁) < (a₂, a₂)`, so Lemma 1 gives $\mathrm{sort}(U) <_{\mathrm{lex}} \mathrm{sort}(S_2' \sqcup \{(a_2, a_2)\}) = T$, contradicting `T = f_min(S₂)`. ∎

### Case B: `grower_loop_head` (`e_i = (b_i, b_i)` with non-loop `(a_i, b_i) ∈ S_i'`, `a_i ≠ b_i`)
Identical to Case A: if `b₁ < b₂`, then `(a₁, b₁) ≠ (b₂, b₂)` stays in `S₂'`, so `S₂'` fires at `(a₁, b₁)` to produce `S₂' ⊔ {(b₁, b₁)}` with `(b₁, b₁) < (b₂, b₂)`, contradicting `T = f_min(S₂)`. ∎

### Case C: `grower_double_edge` (`e_i = (a_i, b_i) ∈ S_i'` with `a_i ≠ b_i`)
* If `(a₁, b₁) = (a₂, b₂)`, then $S_1' = S_2'$, so `S₁ ≅ S₂`.
* Otherwise assume WLOG `(a₁, b₁) < (a₂, b₂)` in lexicographic edge order. Because `(a₁, b₁) ∈ T` and `(a₁, b₁) ≠ (a₂, b₂)`, we still have **`(a₁, b₁) ∈ S₂'`**. Firing `grower_double_edge` on `S₂'` at `(a₁, b₁)` produces `U = S₂' ⊔ {(a₁, b₁)}` with $\mathrm{sort}(U) <_{\mathrm{lex}} \mathrm{sort}(S_2' \sqcup \{(a_2, b_2)\}) = T$, contradiction. ∎

### Case D: `grower_pend_out` (`e_i = (v_i, w_i)` with non-loop `(u_i, v_i) ∈ S_i'` and `w_i` inactive in `S_i'`)
* **Subcase `v₁ = v₂`:** Both `(v₁, w₁)` and `(v₁, w₂)` are sink-leaves attached to the same vertex `v₁` (`w₁` inactive in `S₁'`, `w₂` inactive in `S₂'`). If `w₁ = w₂`, then $S_1' = S_2'$. If `w₁ ≠ w₂`, the transposition `τ = (w₁ w₂)` fixes `v₁` and swaps the sole `w₂`-incident edge `(v₁, w₂)` of `S₁'` into the sole `w₁`-incident edge `(v₁, w₁)` of `S₂'` (fixing every other edge), giving an explicit multiset isomorphism `MultisetEq (mapState τ S₁') S₂'`, hence `S₁ ≅ S₂`.
* **Subcase `v₁ ≠ v₂`:** Assume WLOG `v₁ < v₂`.
  1. **`v₁ ≠ w₂`:** Since `(v₁, w₁) ∈ T = S₂' ⊔ {(v₂, w₂)}`, if `v₁ = w₂` then either `(v₁, w₁) ∈ S₂'` (impossible because `w₂` is inactive in `S₂'`) or `(v₁, w₁) = (v₂, w₂)` (impossible because `v₁ ≠ v₂`).
  2. **`(u₁, v₁) ∈ S₂'`:** Since `(u₁, v₁) ∈ S₁' ⊆ T` and `v₁ ≠ w₂`, `(u₁, v₁) ≠ (v₂, w₂)`, so `(u₁, v₁) ∈ S₂'`.
  3. **`u₁ ≠ w₂`:** Immediate since `(u₁, v₁) ∈ S₂'` and `w₂` is inactive in `S₂'`.
  4. **Reuse `w₂` as the fresh vertex!** Because `w₂` is inactive in `S₂'` and distinct from `u₁, v₁`, firing `grower_pend_out` on `S₂'` at `(u₁, v₁)` with fresh vertex `c := w₂` is legal and yields `U = S₂' ⊔ {(v₁, w₂)}`.
  5. Since `v₁ < v₂`, we have **`(v₁, w₂) < (v₂, w₂)`** strictly in lexicographic edge order. Lemma 1 gives $\mathrm{sort}(U) <_{\mathrm{lex}} \mathrm{sort}(S_2' \sqcup \{(v_2, w_2)\}) = T$, contradicting `T = f_min(S₂)`. ∎

### Case E: `grower_pend_in` (`e_i = (w_i, v_i)` with non-loop `(v_i, u_i) ∈ S_i'` and `w_i` inactive in `S_i'`)
Mirror of Case D:
* If `v₁ = v₂`, swapping source-leaves `w₁ ↔ w₂` gives `S₁ ≅ S₂`.
* If `v₁ < v₂`, then `v₁ ≠ w₂` (because `(w₁, v₁) ∈ T` and `w₂` is inactive in `S₂'`), so `(v₁, u₁) ∈ S₂'` and `u₁ ≠ w₂`. Firing `grower_pend_in` on `S₂'` at `(v₁, u₁)` with fresh vertex `c := w₂` yields `U = S₂' ⊔ {(w₂, v₁)}`.
* Comparing `(w₂, v₁)` vs. `(w₂, v₂)`: equal first coordinate `w₂ = w₂`, strictly smaller second coordinate `v₁ < v₂` ⇒ **`(w₂, v₁) < (w₂, v₂)`** strictly! Lemma 1 gives $\mathrm{sort}(U) <_{\mathrm{lex}} T$, contradicting `T = f_min(S₂)`. ∎

---

## 3. Why `f_max` Breaks While `f_min` Holds

The exact mathematical reason `f_max` collides on all five growers while `f_min` is globally injective is the quantifier structure of the two order statistics:

* **`f_min` is a double minimum:** $\min_U \min_\pi \mathrm{sort}(\pi(U))$. Lowering $\mathrm{sort}(\mathrm{id}(U)) < T$ immediately forces $\mathrm{canon}(U) \le \mathrm{sort}(U) < T$, yielding an unconditional contradiction with zero need to control `canon(U)`'s optimal permutation.
* **`f_max` is a minimax:** $\max_U \min_\pi \mathrm{sort}(\pi(U))$. Raising $\mathrm{sort}(\mathrm{id}(U)) > T$ does **not** contradict $\mathrm{canon}(U) \le T$, because an inner relabeling $\pi \ne \mathrm{id}$ can still compress $\mathrm{sort}(\pi(U))$ back below $T$ — which is precisely how `Q5certMax44{10,11,12}` and `Q5certPendmax{5602,5603}` realize genuine collisions.

---

## 4. Machine Verification (Zero-Dependency Lean 4.36.0)

* Full proofs: `proofs/DiscreteJacobian/Q5MinCoherence.lean`
  * `isFMinImage_unique` (`IsFMinImage` is a genuine partial function on `s`)
  * `grower_loop_head_fmin_globally_injective`
  * `grower_loop_tail_fmin_globally_injective`
  * `grower_double_edge_fmin_globally_injective`
  * `grower_pend_out_fmin_globally_injective`
  * `grower_pend_in_fmin_globally_injective`
  * `q5_all_five_growers_fmin_globally_injective`
  * `q5_growers_fmin_nonvacuous` (explicit `IsFMinImage` witnesses for all 5 rules)
* Combined separation theorem: `proofs/DiscreteJacobian/Q5PolicySeparation.lean`
  * `q5_min_vs_max_policy_separation` (certifies `∃ f_max collision` AND `∀ f_min injectivity` simultaneously for all 5 growers)
* Audited uncached via `./run_certifying_pipeline.sh` (`lake env lean VerifyAxioms.lean`): **0 `sorry`, 0 `native_decide`, 0 custom axioms (`⊆ {propext, Classical.choice, Quot.sound}`)**.
