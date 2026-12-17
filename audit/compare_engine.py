#!/usr/bin/env python3
"""Compare the independent auditor's rows with (a) the committed engine results
(ccc_fast_results.jsonl), (b) the rows published from Python for E <= 7, and
(c) itself under the mirrored update order.

Usage: python3 compare_engine.py REPO_DIR AUDIT_ROWS_JSONL [AUDIT_ROWS_JSONL ...]
"""
import json
import os
import sys

REPO = sys.argv[1]
aud = {}
for fn in sys.argv[2:]:
    for line in open(fn):
        r = json.loads(line)
        aud[(r["E"], r.get("rule"), r.get("policy") or r.get("analysis"))] = r

fails = 0
checked_fields = 0
checked_rows = 0
missing = []


def report(ok, text):
    global fails
    fails += not ok
    print(("ok    " if ok else "FAIL  ") + text, flush=True)


def derived(r):
    n = r["states"]
    H = [round(h, 3) for h in r["H"]]
    d = {
        "states": n,
        "bits_initial": H[0],
        "bits_after_cycle": H[1:],
        "bits_forgotten_total": round(H[0] - H[-1], 3),
        "attractors": r["attractors"],
        "attractor_states": r["attractor_states"],
        "periods": {str(k): v for k, v in r["periods"].items()},
        "dead_attractors": r["dead_attractors"],
        "share_ending_dead": round(r["dead_basin"] / n, 3),
        "live_attractors": r["live_attractors"],
        "largest_basin": r["largest_basin"],
        "longest_transient_cycles": r["longest_transient_cycles"],
        "share_ending_live": round(r["live_basin"] / n, 3),
        "states_ending_live": r["live_basin"],
        "dead_with_loops": r["dead_with_loops"],
        "dead_not_fixed_points": r["dead_not_fixed_points"],
        "live_by_V": r["live_by_V"],
        "states_by_V": r["states_by_V"],
        "live_share_by_V": {V: round(r["live_by_V"][V] / r["states_by_V"][V], 3) for V in r["states_by_V"]},
    }
    return d


def compare(ref, got, label, skip=()):
    """Every field of the reference row must be present in `got` and equal."""
    global checked_fields, checked_rows
    diffs, n = [], 0
    for k, v in ref.items():
        if k in skip:
            continue
        if k not in got:
            diffs.append(k + " (not computed)")
            continue
        n += 1
        if json.loads(json.dumps(got[k])) != v:
            # a rounded entropy may differ in the last digit from summation order
            if k == "bits_after_cycle" and len(v) == len(got[k]) and all(abs(a - b) <= 0.0011 for a, b in zip(v, got[k])):
                diffs.append(k + " (last-digit rounding only)")
            else:
                diffs.append(k)
    checked_fields += n
    checked_rows += 1
    report(not diffs, f"{label}: {n} fields" + (f"  DIFF {diffs}" if diffs else ""))
    return diffs


# (a) committed engine results
for line in open(os.path.join(REPO, "ccc_fast_results.jsonl")):
    ref = json.loads(line)
    if "E" not in ref:
        continue
    E, rule = ref["E"], ref["rule"]
    if "policy" in ref:
        key = (E, rule, ref["policy"])
        if key not in aud:
            missing.append(key)
            continue
        compare(ref, derived(aud[key]), f"engine row E = {E} {rule} order {ref['policy']}", skip=("E", "rule", "policy"))
    elif ref["analysis"] == "all update orders":
        key = (E, rule, "all update orders")
        if key not in aud:
            missing.append(key)
            continue
        got = dict(aud[key])
        viol = [aud[k]["policy_check_violations"] for k in ((E, "sink", "min"), (E, "source", "min"), (E, "sink", "max"), (E, "source", "max"))
                if k in aud and "policy_check_violations" in aud[k]]
        got["policy_check_violations"] = sum(viol) if viol else None
        compare(ref, got, f"engine row E = {E} all update orders", skip=("E", "rule", "analysis"))
        src = aud.get((E, "source", "all update orders"))
        if src:
            same = all(src[k] == got[k] for k in ("doomed", "contingent", "immortal", "can_reach_immortal", "frozen_states"))
            report(same and src["class_mirror_violations"] == 0, f"            E = {E}: source rule gives the same counts; classes mirror exactly")
    elif ref["analysis"] == "aeon endings":
        key = (E, "sink", "aeon endings")
        if key not in aud:
            missing.append(key)
            continue
        got = dict(aud[key])
        skip = ["E", "rule", "analysis", "classification_disagreements"]
        if "max_endings" not in got:
            skip += ["max_endings", "ending_links", "cycle_links"]
        compare(ref, got, f"engine row E = {E} aeon endings", skip=skip)

# (b) rows published from the Python scripts
for name in ("ccc_crossover_E6.jsonl", "ccc_crossover_E7.jsonl"):
    for line in open(os.path.join(REPO, name)):
        ref = json.loads(line)
        key = (ref["E"], ref["rule"], "min")
        if key not in aud:
            continue
        if name.endswith("E6.jsonl") and ref["E"] == 7:
            continue
        compare(ref, derived(aud[key]), f"published Python row E = {ref['E']} {ref['rule']} ({name})", skip=("E", "rule", "example_live_orbit"))

# (c) mirrored order: sink and source rows must swap exactly
for (E, rule, kind), r in sorted(aud.items(), key=lambda kv: (kv[0][0], str(kv[0][1]), str(kv[0][2]))):
    if kind != "mirror-min" or rule != "sink":
        continue
    a, b = aud[(E, "sink", "mirror-min")], aud[(E, "source", "mirror-min")]
    c, d = aud[(E, "sink", "min")], aud[(E, "source", "min")]
    drop = ("rule", "policy", "live", "policy_check_violations")

    def norm(x):
        y = {k: v for k, v in x.items() if k not in drop}
        y["H"] = [round(h, 9) for h in y["H"]]
        if "live" in x:
            y["live_sorted"] = sorted((t["period"], t["basin"], tuple(sorted(t["V"])), tuple(sorted(t["splices"]))) for t in x["live"])
        return y
    report(norm(a) == norm(d) and norm(b) == norm(c), f"mirrored order E = {E}: sink and source rows swap exactly ({len(norm(a))} fields each)")

# state counts
for (E, rule, kind), r in sorted(aud.items(), key=lambda kv: (kv[0][0], str(kv[0][1]), str(kv[0][2]))):
    if kind == "mirror symmetry":
        report(r["successor_set_violations"] == 0 and r["reseed_violations"] == 0 and r["involution_violations"] == 0,
               f"mirror symmetry E = {E}: {r['states']} states, 0 violations (successor sets, reseeds)")
    if kind == "brute-force canon":
        report(r["not_minimal"] == 0, f"canonical form E = {E}: {r['checked']} of {r['states']} states checked against every permutation, "
               f"{r['skipped_over_cap']} skipped (more than {r['cap']:.0f} permutations), {r['not_minimal']} wrong")
    if kind == "relabel invariance":
        report(r["changed"] == 0, f"relabel invariance E = {E}: {r['tested']} random relabelings, {r['changed']} changed")

print(f"\n{checked_rows} rows and {checked_fields} fields compared")
if missing:
    print("not yet covered by the auditor output:", missing)
print("ALL COMPARISONS AGREE" if fails == 0 else f"{fails} COMPARISON(S) DISAGREE")
sys.exit(1 if fails else 0)
