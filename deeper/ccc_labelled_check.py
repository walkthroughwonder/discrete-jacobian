#!/usr/bin/env python3
"""P(never freezes) for a random labelled multigraph, with nauty's symmetry counts.

E arrows are thrown on n labelled points (tail and head uniform, independent).
The universe c then has probability a(c) n(n-1)...(n-V+1) / n^(2E), where V is
its number of vertices and a(c) = E!/|Aut(c)|; Aut(c) is the automorphism
group of the graph in which every arrow is a node of its own, so it also
permutes parallel arrows. ccc_deep.cpp gets a(c) another way (by counting,
during the enumeration, the ways to build c arrow by arrow). This script
takes |Aut(c)| from nauty instead, reads the certified bounds
1 - qf/2^58 <= P(c never freezes) <= qz/2^58 from the certificate file, and
prints exact rational bounds for the labelled measure.

Usage:  python3 ccc_labelled_check.py DIR E N [N ...]
"""
import json, math, sys
from fractions import Fraction
import numpy as np
import pynauty

d, E, ns = sys.argv[1], int(sys.argv[2]), [int(x) for x in sys.argv[3:]]
ONE = 1 << 58
rec = np.dtype([("key", "u1", (2 * E,)), ("flags", "u1"), ("dist", "<u2"), ("qz", "<u8"), ("qf", "<u8")])
R = np.memmap(f"{d}/cert_E{E}.bin", dtype=rec, mode="r")
N = len(R)
keys, qz, qf = R["key"], R["qz"], R["qf"]
fact = math.factorial(E)
tot = {n: 0 for n in ns}
hi = {n: 0 for n in ns}
lo = {n: 0 for n in ns}
ident = {n: 0 for n in range(1, 21)}
for i in range(N):
    k = keys[i]
    edges = [(int(k[2 * e]), int(k[2 * e + 1])) for e in range(E)]
    V = max(max(e) for e in edges) + 1
    adj = {j: [] for j in range(V + E)}
    for j, (x, y) in enumerate(edges):
        adj[x].append(V + j)
        adj[V + j].append(y)
    g = pynauty.Graph(V + E, directed=True, adjacency_dict=adj, vertex_coloring=[set(range(V)), set(range(V, V + E))])
    _, s1, s2, _, _ = pynauty.autgrp(g)
    aut = round(s1 * 10 ** s2)
    assert fact % aut == 0
    a = fact // aut
    for n in ident:
        if V <= n:
            ident[n] += a * math.perm(n, V)
    z_hi, z_lo = int(qz[i]), ONE - int(qf[i])
    for n in ns:
        if V <= n:
            w = a * math.perm(n, V)
            tot[n] += w
            hi[n] += w * z_hi
            lo[n] += w * z_lo
out = {"E": E, "universes": N, "identity_holds_for_n_1_to_20": all(ident[n] == n ** (2 * E) for n in ident), "rows": []}
for n in ns:
    out["rows"].append({"n": n, "weights_sum_to_n_power_2E": tot[n] == n ** (2 * E),
                        "p_never_freezes_lower": float(Fraction(lo[n], ONE * n ** (2 * E))),
                        "p_never_freezes_upper": float(Fraction(hi[n], ONE * n ** (2 * E)))})
print(json.dumps(out))
