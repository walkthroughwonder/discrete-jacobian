#!/usr/bin/env python3
"""Validate the independent auditor (audit.cpp) against the published Python
reference (ccc_crossover.py, ccc_live.py) for small E, field by field.

Usage: python3 validate_small.py AUDIT_ROWS_JSONL DUMP_DIR REPO_DIR [MAX_E]
"""
import json
import math
import os
import sys
from collections import Counter
from functools import lru_cache

ROWS, DUMP, REPO = sys.argv[1], sys.argv[2], sys.argv[3]
MAX_E = int(sys.argv[4]) if len(sys.argv) > 4 else 6
sys.path.insert(0, REPO)
import ccc_crossover as M  # noqa: E402
import ccc_live as LV      # noqa: E402

fails = 0


def report(ok, text):
    global fails
    fails += not ok
    print(("ok    " if ok else "FAIL  ") + text, flush=True)


aud = {}
for line in open(ROWS):
    r = json.loads(line)
    key = (r["E"], r.get("rule"), r.get("policy") or r.get("analysis"))
    aud[key] = r


def derived(r):
    """Auditor policy row -> the fields of ccc_crossover.analyse / ccc_live."""
    n = r["states"]
    H = [round(h, 3) for h in r["H"]]
    return {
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
    }


def mirror(s):
    return M.canon(M.relabel([(y, x) for x, y in s]))


@lru_cache(maxsize=None)
def aeon_max(state):
    s = state
    while True:
        nxt = M.successors(s)
        if not nxt:
            return s
        s = max(nxt)


@lru_cache(maxsize=None)
def aeon_mirror_min(state):
    s = state
    while True:
        nxt = M.successors(s)
        if not nxt:
            return s
        s = mirror(min(M.successors(mirror(s))))


@lru_cache(maxsize=None)
def endings(state):
    nxt = M.successors(state)
    if not nxt:
        return frozenset([state])
    out = set()
    for t in nxt:
        out |= endings(t)
    return frozenset(out)


def nverts(s):
    return len({v for e in s for v in e})


def classify(states, rule):
    reseed = M.RESEEDS[rule]
    out = {s: (sorted(M.successors(s)) or [reseed(s)]) for s in states}
    frozen = {s for s in states if not M.successors(s) and out[s] == [s]}
    rev = {s: [] for s in states}
    for s, ts in out.items():
        for t in ts:
            rev[t].append(s)

    def backward(seed):
        seen, stack = set(seed), list(seed)
        while stack:
            x = stack.pop()
            for p in rev[x]:
                if p not in seen:
                    seen.add(p)
                    stack.append(p)
        return seen

    can_freeze = backward(frozen)
    alive = set(states) - frozen
    changed = True
    while changed:
        changed = False
        for s in list(alive):
            if not any(t in alive for t in out[s]):
                alive.discard(s)
                changed = True
    immortal = set(states) - can_freeze
    reach = backward(immortal)
    by_v = {}
    for s in states:
        row = by_v.setdefault(str(nverts(s)), [0, 0, 0, 0])
        row[0] += s not in alive
        row[1] += s in alive and s in can_freeze
        row[2] += s in immortal
        row[3] += s in reach
    return {
        "states": len(states), "doomed": len(states) - len(alive), "contingent": len(alive & can_freeze),
        "immortal": len(immortal), "can_reach_immortal": len(reach), "frozen_states": len(frozen),
        "matchless_states": sum(1 for s in states if not M.successors(s)),
        "splice_links": sum(len(M.successors(s)) for s in states), "by_V": by_v,
    }


min_aeon = M.aeon
for E in range(2, MAX_E + 1):
    states = M.all_states(E)
    W = 2 * E
    raw = open(os.path.join(DUMP, f"states_E{E}.bin"), "rb").read()
    mine = [tuple((raw[i + 2 * k], raw[i + 2 * k + 1]) for k in range(E)) for i in range(0, len(raw), W)]
    report(mine == states, f"E = {E}: the auditor's {len(mine)} canonical states are exactly ccc_crossover.all_states, in the same order")

    for pol, fn in (("min", min_aeon), ("max", aeon_max), ("mirror-min", aeon_mirror_min)):
        M.aeon = fn
        for rule in ("sink", "source"):
            ref = M.analyse(E, rule)
            got = derived(aud[(E, rule, pol)])
            ref["periods"] = {str(k): v for k, v in ref["periods"].items()}
            diffs = [k for k in got if json.loads(json.dumps(ref[k])) != got[k]]
            report(not diffs, f"E = {E}: order {pol}, {rule}: {len(got)} fields equal the Python reference" + (f"  DIFF {diffs}" if diffs else ""))
            if pol == "min":
                summary, live = LV.analyse_live(E, rule)
                a = aud[(E, rule, pol)]
                share = {str(V): round(a["live_by_V"][V] / a["states_by_V"][V], 3) for V in a["states_by_V"]}
                ok = share == {str(k): v for k, v in summary["live_share_by_V"].items()} and \
                    a["states_by_V"] == {str(k): v for k, v in summary["states_by_V"].items()}
                ref_live = sorted((x["period"], x["basin"], x["V"], tuple(sorted(x["splices_per_aeon"]))) for x in live)
                got_live = sorted((x["period"], x["basin"], x["V"][0], tuple(sorted(x["splices"]))) for x in a["live"])
                same_v = all(len(set(x["V"])) == 1 for x in a["live"])
                report(ok and ref_live == got_live and same_v,
                       f"E = {E}: {rule}: live shares by vertex count and all {len(ref_live)} live attractors (period, basin, V, splices) equal ccc_live.py")
    M.aeon = min_aeon

    cls = {rule: classify(states, rule) for rule in ("sink", "source")}
    a = aud[(E, "sink", "all update orders")]
    diffs = [k for k in cls["sink"] if cls["sink"][k] != a[k]]
    report(not diffs, f"E = {E}: all orders (sink): {len(cls['sink'])} fields equal a pure-Python classification" + (f"  DIFF {diffs}" if diffs else ""))
    b = aud[(E, "source", "all update orders")]
    keys = ["doomed", "contingent", "immortal", "can_reach_immortal", "frozen_states"]
    report(all(cls["source"][k] == b[k] for k in keys) and b["class_mirror_violations"] == 0,
           f"E = {E}: all orders (source): counts equal Python, classes are mirror images of the sink classes")

    sizes = [len(endings(s)) for s in states]
    cyc = sum(len({M.reseed_sink(t) for t in endings(s)}) for s in states)
    e = aud[(E, "sink", "aeon endings")]
    ok = (e["order_dependent_states"] == sum(1 for k in sizes if k > 1) and e["max_endings"] == max(sizes)
          and e["ending_links"] == sum(sizes) and e["cycle_links"] == cyc)
    report(ok, f"E = {E}: aeon endings: order-dependent states {e['order_dependent_states']}, max endings {e['max_endings']}, links {e['ending_links']} / {e['cycle_links']} equal Python")

    m = aud[(E, None, "mirror symmetry")]
    tie = sum(1 for s in states if M.successors(s) and min(M.successors(s)) != mirror(min(M.successors(mirror(s)))))
    report(m["successor_set_violations"] == 0 and m["reseed_violations"] == 0 and m["involution_violations"] == 0
           and m["states_where_min_order_is_not_mirror_symmetric"] == tie,
           f"E = {E}: mirror symmetry holds; min order differs from its mirror image on {tie} states (same count in Python)")

print("\nALL CHECKS PASSED" if fails == 0 else f"\n{fails} CHECK(S) FAILED")
sys.exit(1 if fails else 0)
