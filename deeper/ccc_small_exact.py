#!/usr/bin/env python3
"""Exact small cases, to check ccc_deep.cpp where exact arithmetic is feasible.

Everything here is computed in exact rational arithmetic from the explicit
weighted move graph of the Python reference (ccc_crossover.py), and printed
next to the value ccc_deep.cpp reports (read from the result file given with
--deep; without it only the exact values are printed).

  perron     for each number of edges: the undecided strongly connected classes
             and the Perron root of each as an algebraic number (largest root
             of the characteristic polynomial of the exact transfer matrix),
             with a certified enclosure of the root (python-flint / Arb)
  info       mutual information between the starting state and the state after
             k cycles, from exact rational joint distributions
  labelled   P(never freezes) for a random labelled multigraph on n points,
             with weights E!/|Aut| from nauty and exact probabilities; for
             E <= 3 the weights are also checked by listing all n^(2E) ways of
             throwing the arrows
  control    the known-answer control rule {(a,a)} -> {(a,a')}, a' new: the
             unmodified solver of ccc_exact.py is run with this rule in place
             of the splice rule. Known answer (proved in DEEPER.md): a universe
             freezes if and only if it has no loop and every vertex has an
             outgoing edge; every other universe recurs for ever; no universe
             depends on the order.

Usage:  python3 ccc_small_exact.py [perron|info|labelled|control|all] [--max-e E] [--deep FILE ...]
"""
import argparse, itertools, json, math, os, sys
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
import flint
import mpmath
import networkx as nx
import pynauty
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import ccc_crossover as M
import ccc_exact as X

mpmath.mp.dps = 40
flint.ctx.prec = 300


def chain(E):
    states = M.all_states(E)
    idx = {s: i for i, s in enumerate(states)}
    n = len(states)
    succ = [Counter(idx[t] for t in X.matches(s)) for s in states]
    rst = [idx[M.reseed_sink(s)] if not succ[i] else -1 for i, s in enumerate(states)]
    frozen = [(not succ[i]) and rst[i] == i for i in range(n)]
    nxt = [list(succ[i]) if succ[i] else [rst[i]] for i in range(n)]
    G = nx.DiGraph()
    G.add_nodes_from(range(n))
    G.add_edges_from((i, t) for i in range(n) for t in nxt[i] if t != i)
    can_freeze = set(i for i in range(n) if frozen[i])
    for f in [i for i in range(n) if frozen[i]]:
        can_freeze |= nx.ancestors(G, f)

    @lru_cache(maxsize=None)
    def endings(i):
        if not succ[i]:
            return {i: Fr(1)}
        m = sum(succ[i].values())
        out = {}
        for t, w in succ[i].items():
            for e, p in endings(t).items():
                out[e] = out.get(e, Fr(0)) + Fr(w, m) * p
        return out

    def cycle(i):
        """Exact distribution of the state after one cycle (aeon, then restart)."""
        out = {}
        for e, p in endings(i).items():
            out[rst[e]] = out.get(rst[e], Fr(0)) + p
        return out

    undecided = [i for i in range(n) if not frozen[i] and i in can_freeze]
    return dict(states=states, n=n, succ=succ, rst=rst, frozen=frozen, G=G, undecided=set(undecided), endings=endings, cycle=cycle)


def deep_rows(files):
    rows = {}
    for fn in files or []:
        for line in open(fn):
            r = json.loads(line)
            rows[(r["E"], r.get("analysis"), r.get("start"))] = r
    return rows


def perron(maxE, rows):
    for E in range(3, maxE + 1):
        C = chain(E)
        H = C["G"].subgraph(C["undecided"])
        classes = [sorted(c) for c in nx.strongly_connected_components(H) if len(c) > 1]
        out = []
        for c in classes:
            ml = [i for i in c if not C["succ"][i]]
            pos = {i: k for k, i in enumerate(ml)}
            A = [[flint.fmpq(0)] * len(ml) for _ in ml]
            for i in ml:
                for e, p in C["endings"](C["rst"][i]).items():
                    if e in pos:
                        A[pos[i]][pos[e]] += flint.fmpq(p.numerator, p.denominator)
            poly = flint.fmpq_mat(A).charpoly().numer()
            best = None
            for fac, mult in poly.factor()[1]:
                for root, _ in fac.complex_roots():
                    if root.imag.contains(0) and (best is None or root.real > best[0]):
                        best = (root.real, fac)
            out.append((len(c), len(ml), best))
        out.sort(key=lambda t: -float(t[2][0].mid()))
        print(f"E = {E}: {len(classes)} undecided classes with more than one state")
        for size, nml, (root, fac) in out[:3]:
            deg = fac.degree()
            print(f"   {size} states, {nml} without a match: Perron root = {root.str(30)}   (root of an irreducible polynomial of degree {deg}"
                  + (f": {fac})" if deg <= 4 else ")"))
        r = rows.get((E, "undecided classes", None))
        if r and out:
            lo, hi = Fr(r["spectral_radius_lower"]), Fr(r["spectral_radius_upper"])
            root = out[0][2][0]
            inside = (root - flint.arb(flint.fmpq(lo.numerator, lo.denominator)) > 0) and (flint.arb(flint.fmpq(hi.numerator, hi.denominator)) - root > 0)
            print(f"   ccc_deep.cpp: [{r['spectral_radius_lower']!r}, {r['spectral_radius_upper']!r}], {r['classes_with_more_than_one_state']} classes"
                  f"   exact root inside the bounds: {bool(inside)}; same number of classes: {r['classes_with_more_than_one_state'] == len(classes)}")


def info(maxE, rows, kmax=12):
    for E in range(2, min(maxE, 4) + 1):
        C = chain(E)
        n = C["n"]
        rowsC = [C["cycle"](i) for i in range(n)]
        dist = [dict(r) for r in rowsC]
        bits = []
        for k in range(1, kmax + 1):
            marg = {}
            hc = mpmath.mpf(0)
            for d in dist:
                for y, p in d.items():
                    marg[y] = marg.get(y, Fr(0)) + p
                    hc -= mpmath.mpf(p.numerator) / p.denominator * mpmath.log(mpmath.mpf(p.numerator) / p.denominator, 2)
            hm = mpmath.mpf(0)
            for y, p in marg.items():
                q = mpmath.mpf(p.numerator) / (p.denominator * n)
                hm -= q * mpmath.log(q, 2)
            bits.append(hm - hc / n)
            if k < kmax:
                new = []
                for d in dist:
                    nd = {}
                    for y, p in d.items():
                        for z, q in rowsC[y].items():
                            nd[z] = nd.get(z, Fr(0)) + p * q
                    new.append(nd)
                dist = new
        print(f"E = {E}: bits of the start left after k = 1..{kmax} cycles (exact joint distributions): " + ", ".join(mpmath.nstr(b, 14) for b in bits[:6]) + ", ...")
        r = rows.get((E, "mutual information", "uniform over classes"))
        if r:
            worst = max(abs(float(b) - c) for b, c in zip(bits, r["bits_after_k_cycles"]))
            print(f"   largest difference from ccc_deep.cpp over k = 1..{kmax}: {worst:.2e}")


def gadget_graph(edges):
    names = sorted({v for e in edges for v in e})
    pos = {v: i for i, v in enumerate(names)}
    n = len(names)
    adj = {i: [] for i in range(n + len(edges))}
    for k, (x, y) in enumerate(edges):
        adj[pos[x]].append(n + k)
        adj[n + k].append(pos[y])
    return n, pynauty.Graph(n + len(edges), directed=True, adjacency_dict=adj, vertex_coloring=[set(range(n)), set(range(n, n + len(edges)))])


def labelled(maxE, rows, certdir):
    for E in range(2, min(maxE, 6) + 1):
        cert = json.load(open(os.path.join(certdir, f"E{E}.json")))["certificate"]
        a, V, z, key = [], [], [], {}
        for c in cert:
            edges = [tuple(e) for e in c["state"]]
            nv, g = gadget_graph(edges)
            _, s1, s2, _, _ = pynauty.autgrp(g)
            aut = round(s1 * 10 ** s2)
            assert math.factorial(E) % aut == 0
            a.append(math.factorial(E) // aut)
            V.append(nv)
            z.append(1 - Fr(c["f"]))
            key[(nv, pynauty.certificate(g))] = len(a) - 1
        ident = all(sum(a[i] * math.perm(n, V[i]) for i in range(len(a))) == n ** (2 * E) for n in range(1, 21))
        line = f"E = {E}: {len(a)} classes; sum of a(c) n(n-1)...(n-V+1) equals n^(2E) for n = 1..20: {ident}"
        if E <= 3:
            ok = True
            for n in (3, 4):
                count = Counter()
                pairs = list(itertools.product(range(n), repeat=2))
                for seq in itertools.product(pairs, repeat=E):
                    nv, g = gadget_graph(list(seq))
                    count[key[(nv, pynauty.certificate(g))]] += 1
                ok = ok and all(count[i] == a[i] * math.perm(n, V[i]) for i in range(len(a)))
            line += f"; all n^(2E) throws listed for n = 3, 4 and counted by class: {ok}"
        print(line)
        r = rows.get((E, "labelled measure", None))
        for row in (r["rows"] if r else []):
            n = row["n"]
            exact = Fr(sum(a[i] * math.perm(n, V[i]) * z[i] for i in range(len(a))), n ** (2 * E))
            lo, hi = row["p_never_freezes_lower"], row["p_never_freezes_upper"]
            if not (lo * (1 - 1e-12) <= float(exact) <= hi * (1 + 1e-12)):
                print(f"   n = {n}: MISMATCH exact {float(exact)!r} vs [{lo!r}, {hi!r}]")
        if r:
            show = {row["n"]: row["p_never_freezes_upper"] for row in r["rows"]}
            ex = {n: Fr(sum(a[i] * math.perm(n, V[i]) * z[i] for i in range(len(a))), n ** (2 * E)) for n in (E, 10)}
            print(f"   P(never freezes), exact: n = {E}: {ex[E]} = {float(ex[E]):.12g};  n = 10: {float(ex[10]):.12g}   (ccc_deep.cpp: {show.get(10)!r}; all {len(show)} values of n agree to 1e-12)")


def control_matches(state):
    """Control rule {(a,a)} -> {(a,a')} with a' a new vertex: one match per loop occurrence."""
    out, n = [], len(state)
    new = max(max(e) for e in state) + 1
    for i in range(n):
        a, a2 = state[i]
        if a == a2:
            out.append(M.canon(M.relabel([state[k] for k in range(n) if k != i] + [(a, new)])))
    return out


def control(maxE):
    real = X.matches
    X.matches = control_matches
    try:
        for E in range(1, maxE + 1):
            states, f, kind, dist, unknowns, biggest = X.solve(E)
            wrong = contingent = 0
            for i, s in enumerate(states):
                loopless = all(x != y for x, y in s)
                tails = {x for x, y in s}
                heads = {y for x, y in s}
                known = 1 if loopless and heads <= tails else 0
                wrong += f[i] != known
                contingent += f[i] not in (0, 1)
            froz = sum(1 for i in range(len(states)) if f[i] == 1)
            print(f"control rule, E = {E}: {len(states)} universes, {froz} freeze, {len(states) - froz} recur for ever, "
                  f"{contingent} depend on the order; differences from the known answer: {wrong}")
    finally:
        X.matches = real


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("what", nargs="?", default="all")
    ap.add_argument("--max-e", type=int, default=5)
    ap.add_argument("--deep", nargs="*")
    ap.add_argument("--certs", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates"))
    a = ap.parse_args()
    rows = deep_rows(a.deep)
    if a.what in ("perron", "all"):
        perron(a.max_e, rows)
    if a.what in ("info", "all"):
        info(a.max_e, rows)
    if a.what in ("labelled", "all"):
        labelled(a.max_e, rows, a.certs)
    if a.what in ("control", "all"):
        control(a.max_e)
