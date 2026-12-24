# Lists the rules L -> R with one or two edges on the left and three on the right, up to the names of the variables, in the
# format of rules.txt.  A right-hand side is stored as the least of its six orders of edges, with the created variables
# numbered by first appearance.  Usage: python3 gen_right3.py > rules.txt      (with an argument r: r edges on the right)
import sys
from itertools import permutations, combinations_with_replacement as multisets

def name(order, k):                                         # number the created variables by first appearance
    m = {}; out = []
    for e in order:
        out.append(tuple(v if v < k else m.setdefault(v, k + len(m)) for v in e))
    return tuple(out)
def rename(L, p): return tuple(sorted((p[a], p[b]) for a, b in L))
def rights(k, r):                                           # sequences of r edges, created variables introduced in order
    seqs = [((), k)]
    for _ in range(r):
        new = []
        for s, n in seqs:
            for a in range(n + 1):
                n1 = max(n, a + 1)
                for b in range(n1 + 1): new.append((s + ((a, b),), max(n1, b + 1)))
        seqs = new
    return {s for s, _ in seqs}

def rules(l, r):
    lefts = set()
    for L in multisets([(a, b) for a in range(2 * l) for b in range(2 * l)], l):
        V = sorted({v for e in L for v in e}); lefts.add(min(rename(L, dict(zip(V, p))) for p in permutations(range(len(V)))))
    found = set()
    for L in lefts:
        k = len({v for e in L for v in e})
        aut = [p for p in permutations(range(k)) if rename(L, p) == L]
        for R in rights(k, r):
            q = lambda v, p: p[v] if v < k else v
            found.add((L, min(name(o, k) for p in aut for o in permutations([(q(a, p), q(b, p)) for a, b in R]))))
    return sorted(found)

if __name__ == '__main__':
    rs = [int(sys.argv[1])] if len(sys.argv) > 1 else [3]
    for l in (1, 2):
        for r in rs:
            found = rules(l, r); print(l, "->", r, ":", len(found), "rules", file=sys.stderr)
            for L, R in found:
                old = {v for e in L for v in e}; every = old | {v for e in R for v in e}
                print(len(old), len(every), len(L), len(R), *[v for e in L + R for v in e])
