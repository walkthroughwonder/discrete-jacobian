# HANDOFF: Discrete Jacobian Program

*State of 28 December 2026. Read this part first. Everything below the line
"Earlier handoff" is older and kept for the record. Where the two disagree,
this part counts.*

## Where things stand

The splice rule can be undone at every single step and still merges different
states. December 2026 settled how general this is:

- A rule of any size never merges two states exactly if it only adds a
  separate piece, or changes nothing. Types on the vertices and induced
  matches do not change this. A negative condition does.
- If the place of every update may be chosen, 18 more of the 1501 rules with
  one or two edges on each side can be run without merging. 1466 cannot.
- On graphs with two vertices exactly three of 136 small rules determine the
  state before every step, and each still allows two different causal orders.
  If the place of every update may be chosen, 14 more of them can be run there
  without merging.

These results are proved in Lean 4 without Mathlib. Nothing has been reviewed
by an outside expert.

## Where to read, and where the proofs are

| Result | Read | Proof |
|---|---|---|
| Splice collision | [PROOF_flagship.md](PROOF_flagship.md) | [lean/SpliceCollision.lean](lean/SpliceCollision.lean) with Mathlib, and again in [schedulers/lean](schedulers/lean) |
| Which rules can be run without losing information | [schedulers/README.md](schedulers/README.md) | [schedulers/lean](schedulers/lean) |
| Rules that only rearrange edges, with symmetries | [schedulers/SYMMETRY.md](schedulers/SYMMETRY.md) | [NoLeaf.lean](schedulers/lean/Sched/NoLeaf.lean) for left sides without a source leaf or without a sink leaf; the rest by hand and computed |
| The July theorem, corrected: true for one step, empty for rules | [PROOF_rigidity.md](PROOF_rigidity.md) | [schedulers/lean/Sched/July.lean](schedulers/lean/Sched/July.lean) |
| Two vertices, what gets around the obstruction, Garden of Eden | [PROOF_two_vertices.md](PROOF_two_vertices.md) | [August.lean](schedulers/lean/Sched/August.lean), [Escape.lean](schedulers/lean/Sched/Escape.lean), [Infinite.lean](schedulers/lean/Sched/Infinite.lean), [TwoVertices.lean](schedulers/lean/Sched/TwoVertices.lean) |
| Five rules that add an edge: always taking the smallest result never merges (question Q5) | [PROOF_q5_min_coherence.md](PROOF_q5_min_coherence.md) | [Q5MinCoherence.lean](proofs/DiscreteJacobian/Q5MinCoherence.lean) |
| Counts of the July searches, with corrections | [RESULTS.md](RESULTS.md) | computed |

## Open questions

1. Is it decidable whether a rule can be run without merging states, if the
   place of every update may be chosen?
2. If it cannot, how much has to be recorded at each step?
3. Which rules can be run without merging and without neglecting a place
   forever?
4. Can a rule with a connected left side that only rearranges edges be run
   without merging, unless it changes nothing? No in all known cases. Open are
   larger left sides with a symmetry and leaves of both kinds, see
   [schedulers/SYMMETRY.md](schedulers/SYMMETRY.md).
5. Garden of Eden for updates at all places at once that change the graph. The
   other cases are settled, see [PROOF_two_vertices.md](PROOF_two_vertices.md).

## Easy mistakes

- 489, 238, 52 and 182 count entries of a list that contains some rules under
  several names. The different rules are 312, 159, 37 and 119.
- "Three of 136" is about rules with a connected left side.
- Condition D3 of [DEFINITIONS.md](DEFINITIONS.md) excludes nothing as it was
  written. See the note there.

## Check the proofs

```
cd schedulers/lean
lake build                  # about 3 minutes
lake env lean Audit.lean    # compare with audit.txt
```

The protocols below for sign-off, separate verification, size limits and AI
disclosure still hold.

---

# Earlier handoff

*Written 2026-07-28 by the remote (Claude Code on the web) session, for the
local agent picking the program up, with addenda up to 2026-12-23.*

## State in one paragraph (July)

The program answered its founding question: **yes, locally invertible
hypergraph rewriting can fail global injectivity** — flagship = the splice
rule, Lean-verified with zero sorries. The sweep, certificates, adversarial
review, Zenodo archive (DOI 10.5281/zenodo.21630926), and a Wolfram
Community post draft are all done. The final act of the last session
(2026-07-27) upgraded the weak-form rigidity conjecture to a **theorem**
with a short elementary proof (`PROOF_rigidity.md`). Everything is
committed and pushed; the working tree is clean; `main` and
`claude/session-context-6gp9t9` both point at `37302ea`.

## What is proven / verified (trust levels)

| Claim | Trust level |
|---|---|
| Splice collision (non-iso states, unique successor up to iso, terminality) | **Lean 4, zero sorries** (`lean/SpliceCollision.lean`, compiles against Mathlib) |
| 14 certificates (13 R1 + 1 deep two-step R2 — regenerated 2026-08-11 after the original "unsplice" cert was refuted as reducible to one step) | Independently-implemented verifier, CONFIRMED |
| Sweep statistics (489 → 238 semantic-D1; 52 colliders at ≤4v/≤3e; 182 at (4,4)) | Machine-swept, tier-stamped, "in range" claims only |
| Ambiguity necessary for collision (52/52; all 56 unambiguous rules rigid) | Empirical at swept tiers — now *explained* by the theorem |
| **Rigidity Theorem** (semantic D1 + history-unambiguous at a step ⟹ the result determines the source) | **Lean 4, no Mathlib** (`rigidity_step`, `schedulers/lean/Sched/July.lean`, 2026-12-23). *Corrected:* as a statement about rules it is empty, because the hypotheses hold at every state only for rules with equal sides (`rigidity_rules`). Do not quote it as a criterion for rules. |

## Known inconsistency — RESOLVED 2026-07-28

`WOLFRAM_POST.md` was drafted before the rigidity proof and still called
rigidity a conjecture. Fixed 2026-07-28 (remote session): the post now
states the theorem (with the pending-scrutiny qualifier) and reframes the
help-ask toward the open converse. It is ready for Edwin's final read.

## Work queue (priority order)

1. ~~Revise `WOLFRAM_POST.md`~~ DONE 2026-07-28. Next step is Edwin's
   final read. Posting happens **only under Edwin's account, only after
   his sign-off** — the agent never posts it.
2. **Residual reading obligation** (from VERDICT.md N3 residue in
   RESULTS.md): skim the Natural Computing 2020 CGD paper's exact
   definitions before any submission, so the frozen-topology citations are
   drawn where their theorems actually stop. (The other obligation —
   arXiv:2510.03296 — is discharged: see POSITIONING.md; our certificates
   are sharpness witnesses for their context-preservation hypotheses.)
3. **The live research front — the converse / dichotomy question.** Does
   *genuine* history ambiguity force eventual collision? Naive converse is
   dead: 130 ambiguous-but-rigid rules in range at (≤4v,≤3e), and the 55
   ambiguous-rigid holdouts at (4,4) all survive tier (5,4)
   (`phase1/holdouts_5_4.jsonl`, produced by `holdouts_5_4.py`; the splice
   positive-control shows 23 collision images there, so the tier has
   power). Refined target: define **independent ambiguity** (ambiguity not
   explained by a benign automorphism, e.g. doubled-edge multiset
   symmetry — the one rule still unambiguous at (4,4),
   `{(a,a),(b,b)} → {(a,b),(b,a)}`, is rigid because its RHS symmetry acts
   trivially on histories) and re-run the necessity/sufficiency analysis
   against the holdouts. Either outcome is a result. *[Corrected
   2026-12-23: that rule is ambiguous and collides at (4,5).]*
4. ~~**Lean formalization of the general Rigidity Theorem.**~~ DONE
   2026-12-23, see the addendum of that date. Needs generic
   matching/application infrastructure — a much bigger lift than the
   concrete splice proof, but the proof is two case-splits, so it's
   well-defined. Doubles as the "second reader" for item 5.
5. ~~**Second reader for `PROOF_rigidity.md`.**~~ DONE 2026-12-23 by Lean.
   The proof of the theorem holds; the conclusion about rules turned out to
   be empty.
6. Unstarted Phase 4 items: arXiv-shaped version of the note; the
   interactive visualizer companion (explorer preset showing the branchial
   merge; the Sym³(ℙ¹) branched-cover picture).

## Standing protocols (do not relax)

- **Nothing leaves the repo without Edwin's explicit sign-off.** Drafts
  only. Wolfram post under Edwin's account.
- **Verifier independence:** every new claim gets checked by
  `verify_independent.py` (shares no code with the search stack). History
  lesson twice over: the v3 retraction, and the verifier's own
  double-relabeling bug (first run rejected all 12 certs; verifier now has
  self-tests). A passing round-trip can pass by coincidence.
- **Tier-stamped claims only.** Never state a sweep result without its
  (vertices, edges) bounds. The splice and cert_0 lift their bounds by
  hand (terminal successors); other certificates are bounds-relative.
- **AI assistance disclosed** in every public artifact.
- **712/zarankiewicz hold is absolute** until Edwin lifts it. Kourovka PRs
  #4638/#4639: feedback, when it arrives, takes priority over this
  program.

## Addendum 2026-12-23: schedulers, and the correction of the July theorem

- **New folder `schedulers/`**: for which rules can the places of the
  updates be chosen so that no two states are merged? General theorems and
  the complete list for the 1501 rules with one or two edges on each side,
  all in Lean 4.36.0 without Mathlib. Start with its README.
- **Correction.** The Rigidity Theorem is right for a single step and empty
  for rules. README, NOTE_DRAFT, RESULTS and PROOF_rigidity are corrected;
  WOLFRAM_POST, WITNESS_ANALYSIS, ARRIGHI_CALL_BRIEF, CGD_BOUNDARY_NOTE and
  the slides of 2026-08-11 carry a dated note. The public post of 27 July on
  Wolfram Community calls the statement an open conjecture. It has not been
  answered there.
- **Rule counts.** The numbers 489, 238, 52 and 182 count entries of a list
  that contains some rules under several names. Different rules: 312, 159,
  37 and 119.

## Addendum 2026-08-03 — dichotomy campaign complete; Arrighi call pending

- **The converse is resolved at the relation level and open exactly at
  the policy level.** See WITNESS_ANALYSIS.md (Props A/B, the phantom
  witness obstruction, D-IA), DEFINITIONS.md addendum (Q5), RESULTS.md
  dated section. Machine-check: 182/182 colliders have D-IA; the 55
  holdouts partition 25 orbit / 18 phantom / 12 policy-shielded D-IA.
  **Q5** (does policy shielding persist for the 12 frontier rules?) is
  the program's new central question.
- **PROOF_rigidity remark 6**: the syntactic-D1 hypothesis is now
  explicit. Nothing retracts; state it proactively on the call.
- **Arrighi/Costes/Maignan Zoom, this week** (reply of 08-02). Prep:
  (1) remark 6 up front; (2) phantom-witness result; (3) the 12-rule Q5
  frontier as new content; (4) cite cert_deep_r2.json if R2 end-to-end
  certification is questioned; (5) DO the Natural Computing 2020 CGD
  definitions skim (VERDICT.md obligation, still outstanding, now
  time-critical); (6) consider merging this branch to main pre-call.
- **Fleet coordination**: FLEET_ANSWER_M9.md here + ANSWER C1 in
  zarankiewicz fleet/inbox_mac.txt (pushed to their main, 2cffda0)
  answer the Mac's REQ M9/X2. Follow-ups arrive in either channel.

## Addendum 2026-07-28 — adjacent-project status (public facts only)

- **Kourovka PRs #4638 (1.74) / #4639 (1.40) on formal-conjectures:** the
  July 26 CI failures were addressed by the July 27 rebase onto
  post-#4645 upstream main (`FormalConjecturesUtil` import). Verified
  2026-07-28 in a clean environment: both files elaborate on Lean
  v4.27.0 + Mathlib cache and pass the repo's style linters
  (`autoImplicit=false`, ams/category/moduleDocstring/latex_docstring,
  copyright, namespace) with only the intentional `sorry`s. Both proposal
  issues (#1915, #1931) have maintainer go-aheads; #1931 is assigned.
  Nothing left to push — just watch CI/review.
- **Erdős #872:** PR #4226 (872.lean) merged upstream 2026-07-02.
  Buddhdev's 2026-07-12 comment on erdosproblems.com/872 credits Edwin's
  K₅ computation and claims an **unconditional**
  L(n) ≥ c_δ·n(log log n)²/log n bound (revised manuscript public in
  xa8zz/erdos-harness), with two selector arguments not yet in Lean.
  Per Edwin's own 2026-07-08 forum comment, the promised **second
  formal-conjectures PR** stating the improved bound is now unblocked —
  a concrete next work item.

## Orientation map

| File | What it is |
|---|---|
| `ULTRAPLAN.md` | The original program plan (phases, risk register) |
| `VERDICT.md` | Phase 0 go/no-go (GO + the two reading obligations) |
| `DEFINITIONS.md` | D1/D2/D3, R1/R2, collision classes, history ambiguity |
| `RESULTS.md` | Full findings; its "Next steps" section is the detailed log |
| `PROOF_flagship.md` / `lean/SpliceCollision.lean` | Splice collision, hand + Lean |
| `PROOF_rigidity.md` | The Rigidity Theorem and proof |
| `ADVERSARIAL_REVIEW.md` | Six self-attacks and what survived |
| `POSITIONING.md` | Novelty gate vs. Arrighi et al. — passed |
| `NOTE_DRAFT.md` | The public working-draft write-up |
| `WOLFRAM_POST.md` | Community post draft — theorem-consistent as of 2026-07-28, awaiting Edwin's read |
| `phase1/` | Searcher (`search.py`, `maxsweep.py`), engine (`core.py`), independent verifier, 14 certs, sweep/stress logs |

## Reproduce

```
cd phase1
python test_sanity.py                          # engine sanity + planted round trip
python verify_independent.py cert_flagship.json
python maxsweep.py                             # full sweep, ~5 min on 14 cores
```

Lean: `lake env lean lean/SpliceCollision.lean` with any
Mathlib-provisioned toolchain.
