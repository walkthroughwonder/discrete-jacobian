#!/usr/bin/env python3
"""ccc_cert_check.py: independent check of the fixed-point certificates.

ccc_deep.cpp writes, for a given number of edges E, one record per universe
(its edge list, three flags, a distance, and two integers qz and qf) and the
move data it used. It claims that for every universe s

    1 - qf[s] / 2^58   <=   P(s never freezes)   <=   qz[s] / 2^58 .

This script checks that claim state by state and shares no code with the C++
program. For every universe it visits it

  1. recomputes every match and every splice successor (or the restart) from
     the rule text, on the labelled edge list;
  2. identifies each successor with a record of the file by isomorphism,
     decided by nauty (pynauty), never by the C++ canonical form;
  3. checks the flags (frozen, no match), and that
       - a frozen universe has qf = 2^58 and distance 0,
       - a universe flagged immortal is not frozen, has qz = 2^58 and only
         immortal successors,
       - every other universe has a successor that is nearer to a frozen one,
       - W * q[s] >= sum of w * q[t] over the successors t (w matches lead to
         t, W matches in all), for q = qz and for q = qf; in exact integers.

Why that is enough. P(never freezes) is the probability of reaching the set I
of universes that cannot freeze, and P(freezes) the probability of reaching a
frozen one; they add up to one. A hitting probability is the smallest
non-negative function that is 1 on the target and equal to the weighted mean
of its successors elsewhere, so any function that is 1 on the target and at
least the weighted mean of its successors elsewhere is an upper bound (by
induction on the number of steps). The distance shows that every universe not
flagged immortal can freeze, so qz is 1 on all of I.

Usage:  python3 ccc_cert_check.py DIR E [--sample K] [--seed S] [--part i/n]
  DIR        the --cert-dir of ccc_deep
  --sample   check K randomly chosen universes instead of all of them
  --part     check the i-th of n slices (to use several processes)
Needs numpy and pynauty.
"""
import argparse, json, random, sys, time
from fractions import Fraction
import numpy as np
import pynauty

ONE = 1 << 58

def gadget(edges):
    """Canonical certificate of a multigraph: every arrow becomes a node between its two ends."""
    names = sorted({v for e in edges for v in e})
    pos = {v: i for i, v in enumerate(names)}
    n = len(names)
    adj = {i: [] for i in range(n + len(edges))}
    for k, (x, y) in enumerate(edges):
        adj[pos[x]].append(n + k)
        adj[n + k].append(pos[y])
    g = pynauty.Graph(n + len(edges), directed=True, adjacency_dict=adj,
                      vertex_coloring=[set(range(n)), set(range(n, n + len(edges)))])
    return (n, pynauty.certificate(g))

def moves(edges):
    """All matches of the splice rule {(a,a),(b,c)} -> {(a,b),(c,a)}: one successor edge list per match."""
    out = []
    for i, (a, a2) in enumerate(edges):
        if a != a2:
            continue
        for j, (b, c) in enumerate(edges):
            if b == c or b == a or c == a:
                continue
            rest = [e for k, e in enumerate(edges) if k != i and k != j]
            out.append(tuple(sorted(rest + [(a, b), (c, a)])))
    return out

def restart(edges):
    """Sink rule: every non-loop edge into a vertex with no outgoing non-loop edge becomes a loop there."""
    out_deg = {}
    for x, y in edges:
        if x != y:
            out_deg[x] = out_deg.get(x, 0) + 1
    return tuple(sorted((y, y) if x != y and out_deg.get(y, 0) == 0 else (x, y) for x, y in edges))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dir"); ap.add_argument("E", type=int)
    ap.add_argument("--sample", type=int, default=0); ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--part", default="1/1")
    a = ap.parse_args()
    E = a.E
    rec = np.dtype([("key", "u1", (2 * E,)), ("flags", "u1"), ("dist", "<u2"), ("qz", "<u8"), ("qf", "<u8")])
    R = np.memmap(f"{a.dir}/cert_E{E}.bin", dtype=rec, mode="r")
    N = len(R)
    soff = np.memmap(f"{a.dir}/links_E{E}.soff", dtype="<u4", mode="r")
    sdat = np.memmap(f"{a.dir}/links_E{E}.sdat", dtype="<u4", mode="r") if soff[N] else np.zeros(0, "<u4")
    swt = np.memmap(f"{a.dir}/links_E{E}.swt", dtype="u1", mode="r") if soff[N] else np.zeros(0, "u1")
    rs = np.memmap(f"{a.dir}/links_E{E}.rs", dtype="<u4", mode="r")
    assert len(soff) == N + 1 and len(rs) == N
    part, parts = map(int, a.part.split("/"))
    if a.sample:
        rng = random.Random(a.seed)
        todo = sorted(rng.sample(range(N), min(a.sample, N)))
    else:
        todo = range(N)
    todo = [i for i in todo if i % parts == part - 1]

    Rkey, Rflags, Rdist, Rqz, Rqf = R["key"], R["flags"], R["dist"], R["qz"], R["qf"]

    def edges_of(i):
        k = Rkey[i]
        return tuple(sorted((int(k[2 * e]), int(k[2 * e + 1])) for e in range(E)))

    bad, t0, links, matches = [], time.time(), 0, 0
    def fail(i, why):
        if len(bad) < 20:
            bad.append((int(i), why))
        else:
            bad.append(None)
    for n_done, i in enumerate(todo):
        ed = edges_of(i)
        fl, d, qz, qf = int(Rflags[i]), int(Rdist[i]), int(Rqz[i]), int(Rqf[i])
        frozen_flag, immortal_flag, nomatch_flag = bool(fl & 1), bool(fl & 2), bool(fl & 4)
        if not (0 <= qz <= ONE and 0 <= qf <= ONE):
            fail(i, "value out of range")
        mv = moves(ed)
        matches += len(mv)
        if not mv:
            new = restart(ed)
            frozen = new == ed
            t = int(rs[i])
            succ = [(t, 1)]
            if not nomatch_flag or soff[i] != soff[i + 1]:
                fail(i, "has no match, but the file lists splice successors")
            if frozen != frozen_flag:
                fail(i, "frozen flag is wrong")
            if gadget(new) != gadget(edges_of(t)):
                fail(i, "restarted state is not the listed one")
            if frozen and (t != i or qf != ONE or d != 0):
                fail(i, "frozen state without qf = 1 and distance 0")
            total = 1
        else:
            if nomatch_flag or frozen_flag:
                fail(i, "has matches, but is flagged as having none")
            frozen = False
            groups = {}
            for labelled in set(mv):
                c = gadget(labelled)
                groups[c] = groups.get(c, 0) + mv.count(labelled)
            lo, hi = int(soff[i]), int(soff[i + 1])
            succ = [(int(sdat[k]), int(swt[k])) for k in range(lo, hi)]
            links += hi - lo
            claimed = {}
            for t, w in succ:
                c = gadget(edges_of(t))
                if c in claimed:
                    fail(i, "two listed successors are isomorphic")
                claimed[c] = w
            if claimed != groups:
                fail(i, "successors or match counts differ from the rule")
            total = len(mv)
        if frozen:
            continue
        if immortal_flag:
            if qz != ONE or any(not (int(Rflags[t]) & 2) for t, _ in succ):
                fail(i, "immortal flag without qz = 1 or with a successor that is not immortal")
        elif not any(int(Rdist[t]) < d for t, _ in succ):
            fail(i, "no successor is nearer to a frozen state")
        if total * qz < sum(w * int(Rqz[t]) for t, w in succ):
            fail(i, "qz is not a super-solution here")
        if total * qf < sum(w * int(Rqf[t]) for t, w in succ):
            fail(i, "qf is not a super-solution here")
        if n_done % 200000 == 199999:
            print(f"  ... {n_done + 1} of {len(todo)} universes, {time.time() - t0:.0f} s", file=sys.stderr, flush=True)

    out = {"E": E, "universes_in_file": N, "universes_checked": len(todo), "sample": bool(a.sample), "seed": a.seed if a.sample else None,
           "part": a.part, "matches_recomputed": matches, "links_checked": links, "failures": len(bad), "first_failures": [b for b in bad if b][:5],
           "seconds": round(time.time() - t0, 1)}
    if not a.sample and parts == 1:
        keys_sorted = all(bytes(Rkey[i]) < bytes(Rkey[i + 1]) for i in range(N - 1))
        sz = sum(int(x) for x in Rqz); sf = sum(int(x) for x in Rqf)
        lo, hi = Fraction(N * ONE - sf, N * ONE), Fraction(sz, N * ONE)
        out.update({"keys_strictly_increasing": keys_sorted, "sum_qz": str(sz), "sum_qf": str(sf),
                    "p_never_freezes_lower": float(lo), "p_never_freezes_upper": float(hi)})
    print(json.dumps(out))
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
