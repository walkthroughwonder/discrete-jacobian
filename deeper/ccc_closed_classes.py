#!/usr/bin/env python3
"""Closed classes without a frozen state, read off the checked move data.

Input: the certificate and move data of ccc_deep --cert-dir, after
ccc_cert_check.py has confirmed them (the immortal flag of a state is then
right: an immortal state has only immortal successors and is not frozen, and
every other state has a path to a frozen one).

A closed class without a frozen state is a set of states that the chain can
never leave. They are the strongly connected classes of the immortal states
with no move to another class. For each one this prints the number of states,
the number of vertices, the number of big bangs in one lap, and whether it is
a doubling clock: fat paths (k, k 2^i, E - k - k 2^i), i = 0..n, with
E = k (2^n + 1); a fat path (k, j, l) is k edges a->b, j edges b->c and l
loops on b.

Usage:  python3 ccc_closed_classes.py DIR E [E ...]
"""
import json, sys
import numpy as np
import networkx as nx

def fat_path(edges):
    verts = sorted({v for e in edges for v in e})
    if len(verts) != 3:
        return None
    for a in verts:
        for b in verts:
            for c in verts:
                if len({a, b, c}) < 3:
                    continue
                k, j, l = edges.count((a, b)), edges.count((b, c)), edges.count((b, b))
                if k and j and k + j + l == len(edges):
                    return (k, j, l)
    return None

d = sys.argv[1]
total = clocks = 0
for E in map(int, sys.argv[2:]):
    rec = np.dtype([("key", "u1", (2 * E,)), ("flags", "u1"), ("dist", "<u2"), ("qz", "<u8"), ("qf", "<u8")])
    R = np.memmap(f"{d}/cert_E{E}.bin", dtype=rec, mode="r")
    N = len(R)
    soff = np.memmap(f"{d}/links_E{E}.soff", dtype="<u4", mode="r")
    sdat = np.memmap(f"{d}/links_E{E}.sdat", dtype="<u4", mode="r") if soff[N] else []
    rs = np.memmap(f"{d}/links_E{E}.rs", dtype="<u4", mode="r")
    imm = np.nonzero(np.array(R["flags"]) & 2)[0]
    G = nx.DiGraph()
    G.add_nodes_from(int(i) for i in imm)
    for i in map(int, imm):
        lo, hi = int(soff[i]), int(soff[i + 1])
        for t in ([int(rs[i])] if lo == hi else [int(sdat[k]) for k in range(lo, hi)]):
            G.add_edge(i, t)
    C = nx.condensation(G)
    rows = []
    for c in C.nodes:
        if C.out_degree(c):
            continue
        members = sorted(C.nodes[c]["members"])
        edges = {i: [(int(R["key"][i][2 * e]), int(R["key"][i][2 * e + 1])) for e in range(E)] for i in members}
        ends = [i for i in members if soff[i] == soff[i + 1]]
        fats = sorted(f for f in (fat_path(edges[i]) for i in ends) if f)
        n = len(fats) - 1
        k = fats[0][0] if fats else 0
        clock = len(fats) == len(ends) and len(ends) > 0 and k * (2 ** n + 1) == E and \
            fats == sorted((k, k * 2 ** i, E - k - k * 2 ** i) for i in range(n + 1))
        nv = sorted({len({v for e in edges[i] for v in e}) for i in members})
        rows.append({"states": len(members), "vertices": nv, "big_bangs_per_lap": len(ends), "doubling_clock": [k, n] if clock else None})
    rows.sort(key=lambda r: (r["doubling_clock"] is None, r["doubling_clock"] or [0, 0]))
    want = sum(1 for n in range(0, 12) if 2 ** n + 1 <= E and E % (2 ** n + 1) == 0)
    total += len(rows)
    clocks += sum(1 for r in rows if r["doubling_clock"])
    print(json.dumps({"E": E, "universes": N, "immortal": int(len(imm)), "closed_classes_without_a_frozen_state": len(rows),
                      "doubling_clocks": sum(1 for r in rows if r["doubling_clock"]), "clocks_expected_from_E_equals_k_times_2_to_n_plus_1": want,
                      "classes": rows}))
print(json.dumps({"summary": True, "closed_classes": total, "doubling_clocks": clocks, "others": total - clocks}))
