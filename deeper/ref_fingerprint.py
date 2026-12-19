#!/usr/bin/env python3
"""Fingerprint of the splice + sink-restart system for small E, from the Python
reference (ccc_crossover.py). The same fingerprint is computed in Wolfram
Language (wolfram_regenerate.wl) from the rule text alone.
Usage: ref_fingerprint.py MAX_E"""
import hashlib, sys
from collections import Counter
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import ccc_crossover as M

def matches(state):
    """Every match: (loop position, edge position) -> labelled successor."""
    out, n = [], len(state)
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
            out.append(M.canon(M.relabel([state[k] for k in range(n) if k not in (i, j)] + [(a, b), (c, a)])))
    return out

def endings(state):
    seen, stack, ends = {state}, [state], set()
    while stack:
        s = stack.pop()
        ms = matches(s)
        if not ms:
            ends.add(s)
        for t in ms:
            if t not in seen:
                seen.add(t); stack.append(t)
    return ends

def sig(state):
    o, i, l = Counter(), Counter(), Counter()
    for x, y in state:
        if x == y: l[x] += 1
        else: o[x] += 1; i[y] += 1
    sv = lambda v: (o[v], i[v], l[v])
    return sorted((sv(x), sv(y)) for x, y in state)

def fmt(x):
    if isinstance(x, (list, tuple)):
        return "{" + ",".join(fmt(y) for y in x) + "}"
    return str(x)

def fingerprint(E):
    states = M.all_states(E)
    total, nm, nf, tm, te, hist = 0, 0, 0, 0, 0, Counter()
    for s in states:
        ms = matches(s)
        r = M.reseed_sink(s)
        frozen = (not ms) and r == s
        ends = endings(s)
        line = fmt(sig(s)) + "|" + str(len(ms)) + "|" + ("F" if frozen else "-") + "|" + fmt(sig(r)) + "|" + \
            "&".join(fmt(x) for x in sorted(sig(e) for e in ends))
        total = (total + int(hashlib.sha256(line.encode()).hexdigest(), 16)) % 2 ** 256
        nm += not ms; nf += frozen; tm += len(ms); te += len(ends); hist[len(ends)] += 1
    return {"E": E, "classes": len(states), "matchless": nm, "frozen": nf, "matches": tm, "endings": te,
            "endings_hist": sorted(hist.items()), "hash": "%064x" % total}

if __name__ == "__main__":
    for E in range(1, int(sys.argv[1]) + 1):
        print(fingerprint(E), flush=True)
