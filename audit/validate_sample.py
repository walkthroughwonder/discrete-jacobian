#!/usr/bin/env python3
"""Spot-check of the auditor's move data at larger E against the published
Python reference (ccc_crossover.py), on a spread of states written by
`audit --sample K`: canonical form, splice successors, mirror image, both
restart rules, and the aeon ending under the smallest- and largest-successor
orders. States whose check would need more than CAP permutations in the
reference's brute-force canonical form are skipped and counted.

Usage: python3 validate_sample.py REPO_DIR SAMPLE_ROWS_JSONL [CAP]
"""
import json
import sys
from collections import Counter
from math import factorial

sys.path.insert(0, sys.argv[1])
import ccc_crossover as M  # noqa: E402

CAP = float(sys.argv[3]) if len(sys.argv) > 3 else 5e4


def perms(edges):
    """Number of relabelings the reference canon would try for this graph."""
    sig = {}
    for x, y in edges:
        sig.setdefault(x, [0, 0, 0])
        sig.setdefault(y, [0, 0, 0])
        if x == y:
            sig[x][2] += 1
        else:
            sig[x][0] += 1
            sig[y][1] += 1
    n = 1
    for c in Counter(tuple(v) for v in sig.values()).values():
        n *= factorial(c)
    return n


def raw_successors(state):
    out = []
    n = len(state)
    for i in range(n):
        a, a2 = state[i]
        if a != a2:
            continue
        for j in range(n):
            if j == i:
                continue
            b, c = state[j]
            if b == c or a in (b, c):
                continue
            out.append([state[k] for k in range(n) if k not in (i, j)] + [(a, b), (c, a)])
    return out


def cheap(state):
    return perms(state) <= CAP and all(perms(t) <= CAP for t in raw_successors(state))


def aeon(state, pick):
    s = state
    while True:
        if not cheap(s):
            return None
        nxt = M.successors(s)
        if not nxt:
            return s
        s = pick(nxt)


def tup(x):
    return None if x is None else tuple(tuple(e) for e in x)


stats = {}
for line in open(sys.argv[2]):
    r = json.loads(line)
    if r.get("analysis") != "sample":
        continue
    E = r["E"]
    st = stats.setdefault(E, Counter())
    s = tup(r["state"])
    mirror_raw = [(y, x) for x, y in s]
    sink_raw = None
    if not cheap(s) or perms(mirror_raw) > CAP:
        st["skipped"] += 1
        continue
    st["checked"] += 1
    bad = []
    if M.canon(s) != s:
        bad.append("canon")
    succ = sorted(M.successors(s))
    if succ != [tup(t) for t in r["succ"]]:
        bad.append("successors")
    if M.canon(M.relabel(mirror_raw)) != tup(r["mirror"]):
        bad.append("mirror")
    if not succ:
        if M.reseed_sink(s) != tup(r["reseed_sink"]) or M.reseed_source(s) != tup(r["reseed_source"]):
            bad.append("reseed")
        st["matchless"] += 1
    elif r["reseed_sink"] is not None:
        bad.append("reseed given for a state with a match")
    lo, hi = aeon(s, min), aeon(s, max)
    if lo is None or hi is None:
        st["aeon_skipped"] += 1
    else:
        st["aeons"] += 1
        if lo != tup(r["min_end"]) or hi != tup(r["max_end"]):
            bad.append("aeon ending")
        if M.loops(s) - M.loops(lo) != r["min_splices"]:
            bad.append("splice count")
    if bad:
        st["bad"] += 1
        print("MISMATCH", E, r["index"], bad, flush=True)

fails = 0
for E in sorted(stats):
    st = stats[E]
    fails += st["bad"]
    print(f"E = {E}: {st['checked']} sampled states checked against the Python reference ({st['matchless']} without a match, "
          f"{st['aeons']} aeons followed under both orders), {st['skipped']} skipped as too symmetric, mismatches: {st['bad']}")
print("SAMPLE AGREES WITH THE REFERENCE" if fails == 0 else f"{fails} MISMATCH(ES)")
sys.exit(1 if fails else 0)
