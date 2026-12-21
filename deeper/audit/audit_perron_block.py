#!/usr/bin/env python3
"""Audit of 2026-12-20: Perron roots of ALL classes of the undecided universes
at once (the within-class operator is block diagonal, so one power iteration
with a separate normalisation and separate Collatz-Wielandt quotients per
class does every class together). A third route to the tail rate, independent
of ccc_deep.cpp and lighter than audit_chain.py, so that it reaches E = 10.

Usage: python3 audit_perron_block.py DIR E
"""
import sys, json, time, gc
import numpy as np, scipy.sparse as sp
from scipy.sparse.csgraph import connected_components
d, E = sys.argv[1], int(sys.argv[2]); t0 = time.time()
rec = np.dtype([("key", "u1", (2 * E,)), ("flags", "u1"), ("dist", "<u2"), ("qz", "<u8"), ("qf", "<u8")])
fl = np.array(np.memmap(f"{d}/cert_E{E}.bin", dtype=rec, mode="r")["flags"]); N = len(fl)
frozen = (fl & 1) > 0; immortal = (fl & 2) > 0; nomatch = (fl & 4) > 0; und = ~frozen & ~immortal
soff = np.fromfile(f"{d}/links_E{E}.soff", dtype="<u4").astype(np.int64)
sdat = np.fromfile(f"{d}/links_E{E}.sdat", dtype="<u4").astype(np.int32)
swt = np.fromfile(f"{d}/links_E{E}.swt", dtype="u1")
rs = np.fromfile(f"{d}/links_E{E}.rs", dtype="<u4").astype(np.int32)
deg = np.diff(soff).astype(np.int32); assert np.array_equal(deg == 0, nomatch)
L = len(sdat)
# strongly connected classes of the whole move graph (splices and restarts); frozen and immortal universes cannot lie on a cycle with an undecided one
rmask = nomatch & ~frozen; nr = int(rmask.sum())
newdeg = deg + rmask.astype(np.int32); noff = np.concatenate([[0], np.cumsum(newdeg, dtype=np.int64)])
ndat = np.empty(L + nr, dtype=np.int32)
shift = (noff[:-1] - soff[:-1]).astype(np.int32)                  # restart entries in earlier rows
CH = 1 << 22
for a in range(0, N, CH):
    b = min(N, a + CH); lo, hi = soff[a], soff[b]
    if hi > lo:
        pos = np.arange(lo, hi, dtype=np.int64) + np.repeat(shift[a:b], deg[a:b])
        ndat[pos] = sdat[lo:hi]
ridx = np.nonzero(rmask)[0]; ndat[noff[ridx]] = rs[ridx]
G = sp.csr_matrix((np.ones(L + nr, dtype=np.int8), ndat, noff), shape=(N, N))
ncomp, lab = connected_components(G, directed=True, connection='strong'); del G, ndat; gc.collect()
size = np.bincount(lab, minlength=ncomp)
big = (size[lab] > 1) & und                                       # undecided universes in classes with more than one state
assert not np.any((size[lab] > 1) & frozen)
nclasses = int(len(np.unique(lab[big])))
# keep the links inside a class
keep = np.zeros(L, dtype=bool)
for a in range(0, N, CH):
    b = min(N, a + CH); lo, hi = soff[a], soff[b]
    if hi > lo:
        rl = np.repeat(lab[a:b], deg[a:b]); cl = lab[sdat[lo:hi]]
        keep[lo:hi] = (rl == cl) & np.repeat(big[a:b], deg[a:b])
W = np.zeros(N)
for a in range(0, N, CH):
    b = min(N, a + CH); lo, hi = soff[a], soff[b]
    if hi > lo: W[a:b] = np.bincount(np.repeat(np.arange(b - a), deg[a:b]), weights=swt[lo:hi], minlength=b - a)
rows = np.repeat(np.arange(N, dtype=np.int32), deg)[keep]; cols = sdat[keep]; vals = swt[keep] / W[rows]
del keep; gc.collect()
# relabel the universes of the big classes, class by class
members = np.nonzero(big)[0]; order = members[np.argsort(lab[members], kind='stable')]
newid = -np.ones(N, dtype=np.int64); newid[order] = np.arange(len(order))
M = len(order); S = sp.csr_matrix((vals, (newid[rows], newid[cols])), shape=(M, M)); del rows, cols, vals; gc.collect()
clab = lab[order]; cstart = np.concatenate([[0], np.nonzero(np.diff(clab))[0] + 1]); 
mm = np.nonzero(nomatch[order])[0]                                # matchless members, in class order
r_new = newid[rs[order[mm]]]; same = (r_new >= 0)
same[same] = clab[r_new[same]] == clab[mm[same]]                  # the restart stays inside the class
mclass = np.searchsorted(cstart, mm, side='right') - 1            # class index of every matchless member
mstart = np.concatenate([[0], np.nonzero(np.diff(mclass))[0] + 1])
assert len(mstart) == len(cstart) == nclasses, (len(mstart), len(cstart), nclasses)
def Q(x):
    u = np.zeros(M); u[mm] = x
    for _ in range(E + 2):
        u2 = S @ u; u2[mm] = x
        if np.array_equal(u2, u): break
        u = u2
    return np.where(same, u[np.where(same, r_new, 0)], 0.0)
x = np.ones(len(mm)); it = 0
while it < 4000:
    it += 1
    y = Q(x); q = y / x
    lo = np.minimum.reduceat(q, mstart); hi = np.maximum.reduceat(q, mstart)
    lead = int(np.argmax(hi))
    # stop when the leading class has converged and every class that could still compete has too
    comp = hi >= 0.9 * lo[lead]
    if np.all((hi[comp] - lo[comp]) <= 3e-14 * hi[comp]) and not np.any((hi > lo[lead]) & (np.arange(len(hi)) != lead)): break
    x = y + 0.25 * np.repeat(hi, np.diff(np.concatenate([mstart, [len(mm)]]))) * x
    x /= np.repeat(np.add.reduceat(x, mstart), np.diff(np.concatenate([mstart, [len(mm)]])))
csize = np.diff(np.concatenate([cstart, [M]])); msize = np.diff(np.concatenate([mstart, [len(mm)]]))
top = np.argsort(-hi)[:3]
print(json.dumps(dict(E=E, undecided=int(und.sum()), classes_with_more_than_one_state=nclasses, states_in_them=int(M), iterations=it,
    leading=dict(states=int(csize[lead]), without_a_match=int(msize[lead]), root_lower=float(lo[lead]), root_upper=float(hi[lead])),
    next_two=[dict(states=int(csize[c]), without_a_match=int(msize[c]), root_lower=float(lo[c]), root_upper=float(hi[c])) for c in top[1:]],
    all_other_upper_bounds_below_leading_lower=bool(np.all(np.delete(hi, lead) < lo[lead])), seconds=round(time.time() - t0, 1))))
