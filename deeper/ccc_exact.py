#!/usr/bin/env python3
"""Exact probabilities of freezing under a random update order, with a certificate.

For every state s with E edges (up to isomorphism) this computes, in exact
rational arithmetic, f(s) = P(the universe that starts at s ever freezes) when
each match is equally likely (sink restart), and writes a certificate that a
short independent checker can verify by substitution alone:

    state            its edges (a representative of the class)
    f                the probability, as an exact fraction "p/q"
    kind             F frozen, I immortal (no frozen state can be reached), T transient
    d                for F and T: the length of a shortest path to a frozen state

What the checker verifies (ccc_exact_check.py, ccc_exact_check.wl):
    F:  no match, restart changes nothing, f = 1, d = 0
    I:  f = 0 and every move leads to an I state            (so I is closed and never freezes)
    T:  some move leads to a state with smaller d            (so a frozen state can be reached)
        f = average of f over the matches, or f(restart) if there is no match
These local facts determine f: on the T states the chain is transient, so the
averaging equations have exactly one solution with the given values on F and I.

Method: the equations are solved on the matchless states, one strongly
connected component of the big-bang-to-big-bang graph at a time (python-flint).

Usage:  python3 ccc_exact.py E [OUT.json]      (E <= 6 in seconds; E = 7 in minutes)
"""
import json, sys, time
from collections import Counter, deque
from functools import lru_cache
import flint
import networkx as nx
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import ccc_crossover as M

Q = flint.fmpq


def matches(state):
    """Canonical successor of every match (loop occurrence, edge occurrence)."""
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


def solve(E):
    states = M.all_states(E)
    idx = {s: i for i, s in enumerate(states)}
    n = len(states)
    succ = [Counter(idx[t] for t in matches(s)) for s in states]           # weighted move graph
    rst = [idx[M.reseed_sink(s)] if not succ[i] else -1 for i, s in enumerate(states)]
    frozen = [(not succ[i]) and rst[i] == i for i in range(n)]
    nxt = [list(succ[i]) if succ[i] else [rst[i]] for i in range(n)]
    rev = [[] for _ in range(n)]
    for i in range(n):
        for t in nxt[i]:
            rev[t].append(i)
    dist = [-1] * n                                                        # shortest path to a frozen state
    dq = deque(i for i in range(n) if frozen[i])
    for i in dq:
        dist[i] = 0
    while dq:
        x = dq.popleft()
        for p in rev[x]:
            if dist[p] < 0:
                dist[p] = dist[x] + 1
                dq.append(p)
    kind = ["F" if frozen[i] else ("I" if dist[i] < 0 else "T") for i in range(n)]

    @lru_cache(maxsize=None)
    def endings(i):
        """Exact distribution of the matchless state in which the aeon from state i ends."""
        if not succ[i]:
            return {i: Q(1)}
        m = sum(succ[i].values())
        out = {}
        for t, w in succ[i].items():
            for e, p in endings(t).items():
                out[e] = out.get(e, Q(0)) + Q(w, m) * p
        return out

    U = [i for i in range(n) if kind[i] == "T" and not succ[i]]            # the unknowns
    G = nx.DiGraph()
    G.add_nodes_from(U)
    Uset = set(U)
    for u in U:
        for e in endings(rst[u]):
            if e in Uset:
                G.add_edge(u, e)
    C = nx.condensation(G)
    f = {}
    for i in range(n):
        if kind[i] == "F":
            f[i] = Q(1)
        elif kind[i] == "I":
            f[i] = Q(0)
    biggest = 0
    for comp in reversed(list(nx.topological_sort(C))):                    # successors first
        members = sorted(C.nodes[comp]["members"])
        pos = {u: k for k, u in enumerate(members)}
        m = len(members)
        biggest = max(biggest, m)
        A = [[Q(0)] * m for _ in range(m)]
        b = [Q(0)] * m
        for u in members:
            r = pos[u]
            A[r][r] += 1
            for e, p in endings(rst[u]).items():
                if e in pos:
                    A[r][pos[e]] -= p
                else:
                    b[r] += p * f[e]
        x = flint.fmpq_mat(A).solve(flint.fmpq_mat([[v] for v in b]))
        for u in members:
            f[u] = x[pos[u], 0]
    for i in range(n):
        if i not in f:
            f[i] = sum((p * f[e] for e, p in endings(i).items()), Q(0))
    return states, f, kind, dist, len(U), biggest


def main():
    E = int(sys.argv[1])
    t0 = time.time()
    states, f, kind, dist, unknowns, biggest = solve(E)
    n = len(states)
    mean = sum((f[i] for i in range(n)), Q(0)) / n
    digits = max(len(str(f[i].q)) for i in range(n))
    print(json.dumps({"E": E, "states": n, "unknowns": unknowns, "largest_component": biggest,
                      "p_freeze": f"{mean.p}/{mean.q}" if len(str(mean.q)) < 60 else None,
                      "p_freeze_decimal": str(mean.p * 10 ** 30 // mean.q), "p_freeze_denominator_digits": len(str(mean.q)),
                      "largest_denominator_digits": digits, "seconds": round(time.time() - t0, 1)}))
    if len(sys.argv) > 2:
        cert = [{"state": [list(e) for e in states[i]], "f": f"{f[i].p}/{f[i].q}", "kind": kind[i],
                 **({"d": dist[i]} if kind[i] != "I" else {})} for i in range(n)]
        json.dump({"E": E, "rule": "splice, sink restart, each match equally likely", "certificate": cert},
                  open(sys.argv[2], "w"), separators=(",", ":"))


if __name__ == "__main__":
    main()
