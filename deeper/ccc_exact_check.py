#!/usr/bin/env python3
"""Verify a certificate written by ccc_exact.py by substitution alone.

No equation is solved here. For every state the checker recomputes the matches
and the restart from the rule (its own few lines below, exact fractions from
the standard library), looks up the claimed values, and checks:

    F  no match, the restart changes nothing, f = 1, d = 0
    I  f = 0 and every move leads to an I state
    T  some move leads to a state with smaller d;
       f = the average of f over the matches, or f(restart) when there is none
    and every state with E edges is listed exactly once (count against Burnside).

Usage:  python3 ccc_exact_check.py CERT.json [CERT.json ...]
"""
import json, sys
from fractions import Fraction
from itertools import permutations

COUNTS = {2: 11, 3: 52, 4: 296, 5: 1724, 6: 11060, 7: 74527}      # audit/burnside.py


def canon(edges):
    """Smallest sorted edge list over all relabellings, vertices grouped by (out, in, loops)."""
    vs = sorted({v for e in edges for v in e})
    sig = {v: (sum(1 for x, y in edges if x == v and x != y), sum(1 for x, y in edges if y == v and x != y),
               sum(1 for x, y in edges if x == y == v)) for v in vs}
    groups = {}
    for v in vs:
        groups.setdefault(sig[v], []).append(v)
    blocks = [groups[k] for k in sorted(groups)]
    best = None

    def rec(b, mp):
        nonlocal best
        if b == len(blocks):
            cand = tuple(sorted((mp[x], mp[y]) for x, y in edges))
            if best is None or cand < best:
                best = cand
            return
        base = len(mp)
        for p in permutations(blocks[b]):
            rec(b + 1, {**mp, **{v: base + i for i, v in enumerate(p)}})
    rec(0, {})
    return best


def moves(s):
    """(list of successors, one per match) or, with no match, the restarted state."""
    out = []
    for i, (a, a2) in enumerate(s):
        if a != a2:
            continue
        for j, (b, c) in enumerate(s):
            if j != i and b != c and a != b and a != c:
                out.append(canon([e for k, e in enumerate(s) if k not in (i, j)] + [(a, b), (c, a)]))
    if out:
        return out, None
    sinks = {y for x, y in s if x != y} - {x for x, y in s if x != y}
    return [], canon([(y, y) if (x != y and y in sinks) else (x, y) for x, y in s])


def check(path):
    data = json.load(open(path))
    cert = {canon([tuple(e) for e in c["state"]]): c for c in data["certificate"]}
    E = data["E"]
    bad = []
    if len(cert) != len(data["certificate"]) or len(cert) != COUNTS.get(E, len(cert)):
        bad.append("state list")
    f = {s: Fraction(c["f"]) for s, c in cert.items()}
    for s, c in cert.items():
        succ, r = moves(s)
        nxt = succ if succ else [r]
        if any(t not in cert for t in nxt) or len(s) != E:
            bad.append(("unknown successor", s)); continue
        if c["kind"] == "F":
            ok = not succ and r == s and f[s] == 1 and c["d"] == 0
        elif c["kind"] == "I":
            ok = f[s] == 0 and all(cert[t]["kind"] == "I" for t in nxt)
        else:
            ok = any(cert[t]["kind"] != "I" and cert[t]["d"] < c["d"] for t in nxt) and \
                f[s] == (sum(f[t] for t in succ) / len(succ) if succ else f[r])
        if not ok:
            bad.append((c["kind"], s))
    mean = sum(f.values()) / len(f)
    print(f"E = {E}: {len(cert)} states, {sum(1 for c in cert.values() if c['kind'] == 'T')} transient, "
          f"{len(bad)} failures; mean P(freeze) = {float(mean):.15f}"
          + (f" = {mean.numerator}/{mean.denominator}" if mean.denominator < 10 ** 45 else f" (denominator of {len(str(mean.denominator))} digits)"))
    return not bad


if __name__ == "__main__":
    ok = all([check(p) for p in sys.argv[1:]])
    print("ALL CERTIFICATES VERIFIED" if ok else "FAILED")
    sys.exit(0 if ok else 1)
