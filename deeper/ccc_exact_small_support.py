#!/usr/bin/env python3
"""Exact P(never freezes) when the universes that can reach a clock form no cycle.

For some numbers of edges (E = 8 is the first interesting one) every universe
that can still reach an immortal class does so, or loses the chance, within a
bounded number of moves: the fixed-point certificate of ccc_deep.cpp converges
after two sweeps and the states with qz > 0 contain no cycle outside the clock.
Then the probability is a finite sum and can be written down as a fraction.

Input: the certificate and move data written by ccc_deep --cert-dir (checked
state by state by ccc_cert_check.py). A state with qz = 0 never reaches a
clock (qz is an upper bound), so the recursion only visits states with qz > 0:
    z = 1                        on an immortal state
    z = z(restarted state)       on a state without a match
    z = sum of w z(t) / W        otherwise
The recursion fails loudly if it meets a cycle.

Usage:  python3 ccc_exact_small_support.py DIR E
"""
import sys
from fractions import Fraction
import numpy as np

sys.setrecursionlimit(100000)
d, E = sys.argv[1], int(sys.argv[2])
rec = np.dtype([("key", "u1", (2 * E,)), ("flags", "u1"), ("dist", "<u2"), ("qz", "<u8"), ("qf", "<u8")])
R = np.memmap(f"{d}/cert_E{E}.bin", dtype=rec, mode="r")
N = len(R)
soff = np.memmap(f"{d}/links_E{E}.soff", dtype="<u4", mode="r")
sdat = np.memmap(f"{d}/links_E{E}.sdat", dtype="<u4", mode="r")
swt = np.memmap(f"{d}/links_E{E}.swt", dtype="u1", mode="r")
rs = np.memmap(f"{d}/links_E{E}.rs", dtype="<u4", mode="r")
qz, flags = np.array(R["qz"]), np.array(R["flags"])
memo, active = {}, set()

def z(i):
    if qz[i] == 0:
        return Fraction(0)
    if flags[i] & 2:
        return Fraction(1)
    if i in memo:
        return memo[i]
    if i in active:
        raise SystemExit("cycle among the states that can reach a clock: no finite sum")
    active.add(i)
    lo, hi = int(soff[i]), int(soff[i + 1])
    if lo == hi:
        v = z(int(rs[i]))
    else:
        tot = sum(int(swt[k]) for k in range(lo, hi))
        v = sum(int(swt[k]) * z(int(sdat[k])) for k in range(lo, hi)) / tot
    active.discard(i)
    memo[i] = v
    return v

support = np.nonzero(qz)[0]
total = sum((z(int(i)) for i in support), Fraction(0))
p = total / N
one = 1 << 58
lo = Fraction(N * one - sum(int(x) for x in R["qf"]), N * one)
hi = Fraction(sum(int(x) for x in qz), N * one)
values = sorted({v for v in memo.values()} | {Fraction(1)})
print(f"E = {E}: {N} universes, {len(support)} can reach a clock ({int(((flags & 2) > 0).sum())} of them are in one)")
print(f"P(never freezes) = {p.numerator}/{p.denominator} = {float(p):.15e}  (1 in {float(1 / p):.3f})")
print(f"inside the certified interval [{float(lo):.15e}, {float(hi):.15e}]: {lo <= p <= hi}")
print(f"distinct values of P(never freezes) among them: {len(values)}; smallest {min(values)}, largest below 1: {max(v for v in values if v < 1) if len(values) > 1 else None}")
