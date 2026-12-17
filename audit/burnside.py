#!/usr/bin/env python3
"""Count directed multigraphs with loops, E edges, V vertices, no isolated
vertex, up to isomorphism, by Burnside's lemma. No graph code at all.
Written fresh for the audit (2026-12-16).

b(V, E) = number of orbits of S_V on multisets of E ordered pairs from V x V
        = average over permutations of the number of fixed multisets.
A permutation with cycle lengths c_1..c_k splits V x V into orbits: the pairs
(i in cycle a, j in cycle b) fall into gcd(c_a, c_b) orbits of size
lcm(c_a, c_b). A fixed multiset takes whole orbits, so the number of fixed
multisets of size E is the coefficient of x^E in prod over orbits 1/(1 - x^size).
Graphs on V vertices with at least one isolated vertex are graphs on V - 1
vertices plus a point, so  a(V, E) = b(V, E) - b(V - 1, E).

Usage: python3 burnside.py MAX_E   -> JSON lines {"E":..,"states":..,"by_V":{..}}
"""
import json
import sys
from fractions import Fraction
from math import factorial, gcd


def partitions(n, largest=None):
    largest = largest or n
    if n == 0:
        yield []
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest


def b(V, E):
    if V == 0:
        return 1 if E == 0 else 0
    total = Fraction(0)
    for part in partitions(V):
        # number of permutations with this cycle type
        count = factorial(V)
        mult = {}
        for c in part:
            count //= c
            mult[c] = mult.get(c, 0) + 1
        for m in mult.values():
            count //= factorial(m)
        # orbit sizes on V x V
        sizes = {}
        for ca in part:
            for cb in part:
                L = ca * cb // gcd(ca, cb)
                sizes[L] = sizes.get(L, 0) + gcd(ca, cb)
        poly = [1] + [0] * E          # series in x up to x^E
        for size, k in sizes.items():
            for _ in range(k):        # multiply by 1/(1 - x^size)
                for d in range(size, E + 1):
                    poly[d] += poly[d - size]
        total += count * poly[E]
    total /= factorial(V)
    assert total.denominator == 1
    return int(total)


if __name__ == "__main__":
    max_e = int(sys.argv[1])
    for E in range(1, max_e + 1):
        by_v = {}
        prev = b(0, E)
        for V in range(1, 2 * E + 1):
            cur = b(V, E)
            by_v[str(V)] = cur - prev
            prev = cur
        print(json.dumps({"E": E, "states": sum(by_v.values()), "by_V": by_v}), flush=True)
