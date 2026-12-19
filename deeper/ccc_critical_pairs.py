#!/usr/bin/env python3
"""Where the update order matters: the critical pairs of the splice rule.

Two matches of a state interfere only if they share an edge occurrence (a
match reads nothing but its own two edges; two matches on four different
edges commute). So the minimal configurations in which two splices compete are

    S  one loop (a,a) shared by two edges (b,c), (b',c') that avoid a,
       in every way the four ends b, c, b', c' can coincide;
    E  one edge (b,c) shared by two loops on vertices a, a' that it avoids.

Splices terminate (each one consumes a loop: Termination.lean), so by Newman's
lemma the order of the splices cannot matter wherever every such pair can be
rejoined. For each pair this script reports three things:

    identical   the two results are the same labelled multigraph
    symmetric   the two results are isomorphic when the configuration stands alone
    in context  the smallest extra edge that breaks the symmetry, so that the two
                results are not isomorphic and, having no loop left, never rejoin

It then lists, from the complete state lists, the smallest universes in which
(1) an aeon has two different endings, and (2) the fate (freeze or recur for
ever) depends on the order.

Usage:  python3 ccc_critical_pairs.py
"""
import json
from collections import Counter
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
import ccc_crossover as M


def canon(edges):
    return M.canon(M.relabel(list(edges)))


def splice(state, i, j):
    a = state[i][0]
    b, c = state[j]
    return [e for k, e in enumerate(state) if k not in (i, j)] + [(a, b), (c, a)]


def matches(state):
    out = []
    for i, (a, a2) in enumerate(state):
        if a != a2:
            continue
        for j, (b, c) in enumerate(state):
            if j != i and b != c and a not in (b, c):
                out.append((i, j))
    return out


def descendants(state):
    seen, stack = {canon(state)}, [list(canon(state))]
    while stack:
        s = stack.pop()
        for i, j in matches(s):
            t = canon(splice(s, i, j))
            if t not in seen:
                seen.add(t)
                stack.append(list(t))
    return seen


def show(s):
    return " ".join(("(%d)" % x) if x == y else ("%d>%d" % (x, y)) for x, y in s)


PAIRS = [
    ("S1  two disjoint edges",            [(0, 0), (1, 2), (3, 4)]),
    ("S2  two edges out of one vertex",   [(0, 0), (1, 2), (1, 3)]),
    ("S3  two edges into one vertex",     [(0, 0), (1, 3), (2, 3)]),
    ("S4  a path of two edges",           [(0, 0), (1, 2), (2, 3)]),
    ("S5  two parallel edges",            [(0, 0), (1, 2), (1, 2)]),
    ("S6  a two-cycle",                   [(0, 0), (1, 2), (2, 1)]),
    ("E1  loops on two vertices",         [(0, 0), (1, 1), (2, 3)]),
    ("E2  two loops on one vertex",       [(0, 0), (0, 0), (1, 2)]),
]


def breaking_context(s, pair):
    """Smallest single extra edge (on old or new vertices) for which the two results differ for good."""
    n = max(v for e in s for v in e) + 1
    for x in range(n + 2):
        for y in range(n + 2):
            t = s + [(x, y)]
            r1, r2 = canon(splice(t, *pair[0])), canon(splice(t, *pair[1]))
            if r1 != r2 and not (descendants(r1) & descendants(r2)):
                return t
    return None


def main():
    rows = []
    print("Critical pairs: minimal configuration -> the two results")
    for name, s in PAIRS:
        ms = matches(s)
        if name.startswith("S"):
            pair = [m for m in ms if m[0] == 0][:2]
        else:
            pair = [m for m in ms if m[1] == 2][:2]
        l1, l2 = sorted(splice(s, *pair[0])), sorted(splice(s, *pair[1]))
        r1, r2 = canon(l1), canon(l2)
        identical, iso = l1 == l2, r1 == r2
        join = bool(descendants(r1) & descendants(r2))
        ctx = None if identical else (s if not join else breaking_context(s, pair))
        rows.append({"pair": name, "state": s, "result_1": list(r1), "result_2": list(r2), "identical": identical,
                     "symmetric_alone": iso, "rejoined_alone": join, "smallest_state_where_never_rejoined": ctx})
        verdict = "identical" if identical else ("ORDER MATTERS ALREADY HERE" if not join else
                                                 "symmetric alone; order matters in [" + show(ctx) + "]")
        print(f"  {name:32s} [{show(s)}]  ->  [{show(r1)}] | [{show(r2)}]   {verdict}")
    # the smallest universes with two endings, and with two fates
    print("\nSmallest universes whose aeon has more than one ending:")
    for E in (2, 3):
        states = M.all_states(E)
        multi = [s for s in states if len({t for t in descendants(s) if not matches(list(t))}) > 1]
        print(f"  E = {E}: {len(multi)} of {len(states)}" + ("" if not multi else ":  " + "   ".join("[" + show(s) + "]" for s in multi)))
    cert = json.load(open(os.path.join(HERE, "certificates", "E4.json")))["certificate"]
    cont = [c for c in cert if c["f"] not in ("0/1", "1/1")]
    strictly = Counter(len({v for e in c["state"] for v in e}) for c in cont)
    print(f"\nSmallest universes whose fate depends on the order: none for E <= 3; at E = 4, {len(cont)} states have "
          f"0 < P(freeze) < 1, by number of vertices {dict(sorted(strictly.items()))}")
    for c in sorted(cont, key=lambda c: (len({v for e in c['state'] for v in e}), c["state"]))[:6]:
        print("   [%s]  P(freeze) = %s" % (show([tuple(e) for e in c["state"]]), c["f"]))
    json.dump(rows, open(os.path.join(HERE, "results", "critical_pairs.json"), "w"))


if __name__ == "__main__":
    main()
