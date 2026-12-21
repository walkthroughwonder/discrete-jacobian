#!/usr/bin/env python3
"""Audit of 2026-12-20: second implementations, in numpy/scipy, of results that
DEEPER.md marks "computed" with one program only. Input is the move data that
the independent nauty checkers verified (ccc_deep --cert-dir). Nothing here is
taken from ccc_deep.cpp or from the scripts in deeper/.

  perron E   classes of the undecided universes, Perron root of every class by
             power iteration with Collatz-Wielandt quotients
  qsd E      left Perron vector by a linear solve (no long iteration)
  info E     bits of the start left after k cycles, dense, E <= 6
  exact E    exact P(never freezes) by one pass when the universes that can
             reach an immortal one contain no cycle outside the immortal ones
"""
import sys, json, math, time
import numpy as np, scipy.sparse as sp
from scipy.sparse.csgraph import connected_components
from fractions import Fraction as F

def load(d, E):
    rec = np.dtype([("key", "u1", (2 * E,)), ("flags", "u1"), ("dist", "<u2"), ("qz", "<u8"), ("qf", "<u8")])
    R = np.fromfile(f"{d}/cert_E{E}.bin", dtype=rec); N = len(R)
    soff = np.fromfile(f"{d}/links_E{E}.soff", dtype="<u4").astype(np.int64)
    sdat = np.fromfile(f"{d}/links_E{E}.sdat", dtype="<u4").astype(np.int64)
    swt = np.fromfile(f"{d}/links_E{E}.swt", dtype="u1").astype(np.int64)
    rs = np.fromfile(f"{d}/links_E{E}.rs", dtype="<u4").astype(np.int64)
    assert len(soff) == N + 1 and len(rs) == N and len(sdat) == len(swt) == soff[-1]
    fl = R["flags"]; frozen = (fl & 1) > 0; immortal = (fl & 2) > 0; nomatch = (fl & 4) > 0
    deg = np.diff(soff)
    assert np.array_equal(deg == 0, nomatch), "matchless flag disagrees with the move data"
    assert not np.any(frozen & ~nomatch) and np.all(rs[frozen] == np.nonzero(frozen)[0])
    assert not np.any(nomatch & ~frozen & (rs == np.arange(N))), "a matchless state that is not frozen must change at the restart"
    rowid = np.repeat(np.arange(N), deg)
    W = np.bincount(rowid, weights=swt, minlength=N)
    keys = R["key"]; loops = (keys[:, 0::2] == keys[:, 1::2]).sum(axis=1)
    # a splice lowers the number of loops by exactly one (Lean: concreteStep_loops)
    assert np.all(loops[rowid] == loops[sdat] + 1), "a splice must lower the loop count by one"
    return dict(N=N, E=E, soff=soff, sdat=sdat, swt=swt, rs=rs, frozen=frozen, immortal=immortal, nomatch=nomatch, W=W, rowid=rowid, loops=loops)

def Smat(D, dtype=np.float64):
    return sp.csr_matrix((D['swt'] / D['W'][D['rowid']], D['sdat'], D['soff']), shape=(D['N'], D['N']), dtype=dtype)

def perron(d, E, out):
    D = load(d, E); N = D['N']; S = Smat(D)
    und = ~D['frozen'] & ~D['immortal']; uidx = np.nonzero(und)[0]; loc = -np.ones(N, dtype=np.int64); loc[uidx] = np.arange(len(uidx))
    Su = S[uidx][:, uidx].tocsr()
    m_und = uidx[D['nomatch'][uidx]]                       # undecided matchless states (global ids)
    r = D['rs'][m_und]; keep = und[r]
    G = (Su + sp.csr_matrix((np.ones(keep.sum()), (loc[m_und[keep]], loc[r[keep]])), shape=Su.shape)).tocsr()
    ncomp, lab = connected_components(G, directed=True, connection='strong')
    size = np.bincount(lab, minlength=ncomp); big = np.nonzero(size > 1)[0]
    order = np.argsort(lab, kind='stable'); starts = np.concatenate([[0], np.cumsum(size)])
    res = []
    for c in big:
        C = order[starts[c]:starts[c + 1]]                # local (undecided) ids of the class
        g = uidx[C]; inC = -np.ones(N, dtype=np.int64); inC[g] = np.arange(len(C))
        Sc = Su[C][:, C].tocsr()
        mm = np.nonzero(D['nomatch'][g])[0]               # positions of matchless states inside the class
        rr = inC[D['rs'][g[mm]]]                          # restart target inside the class, or -1
        def Q(x):
            u = np.zeros(len(C)); u[mm] = x
            for _ in range(E + 2):
                u2 = Sc @ u; u2[mm] = x
                if np.array_equal(u2, u): break
                u = u2
            y = np.where(rr >= 0, u[np.maximum(rr, 0)], 0.0)
            return y
        x = np.ones(len(mm)); lo = 0.0; hi = float('inf'); it = 0
        while it < 20000:
            it += 1
            y = Q(x); q = y / x; lo, hi = float(q.min()), float(q.max())
            if hi - lo <= 2e-14 * hi: break
            x = y + 0.25 * hi * x; x /= x.sum()
        res.append(dict(states=int(len(C)), without_a_match=int(len(mm)), root_lower=lo, root_upper=hi, iterations=it))
    res.sort(key=lambda z: -z['root_upper'])
    out.update(E=E, undecided=int(len(uidx)), classes_with_more_than_one_state=int(len(big)), leading=res[0] if res else None, second=res[1] if len(res) > 1 else None,
               all_roots_below_leading=all(z['root_upper'] < res[0]['root_lower'] for z in res[1:]) if res else None)
    return D, S, und, uidx, loc, lab, size, res

def ending_matrix(D, S, cols):
    """T[s, j] = probability that the aeon from s ends in the matchless state cols[j]; built level by level (loops)."""
    N = D['N']; col_of = -np.ones(N, dtype=np.int64); col_of[cols] = np.arange(len(cols))
    T = sp.csr_matrix((np.ones(len(cols)), (cols, np.arange(len(cols)))), shape=(N, len(cols)))
    Sm = S.copy()
    for _ in range(D['E'] + 1):
        T2 = (Sm @ T).tocsr()
        T2 = T2 + sp.csr_matrix((np.ones(len(cols)), (cols, np.arange(len(cols)))), shape=(N, len(cols)))
        if (abs(T2 - T)).sum() == 0: break
        T = T2
    return T.tocsr()

def qsd(d, E, out):
    D, S, und, uidx, loc, lab, size, res = perron(d, E, out)
    N = D['N']; lam = 0.5 * (res[0]['root_lower'] + res[0]['root_upper'])
    m_und = uidx[D['nomatch'][uidx]]
    T = ending_matrix(D, S, m_und)
    r = D['rs'][m_und]; ok = und[r]
    Q = T[r].tocsr(); Q = sp.diags(ok.astype(float)) @ Q          # rows: matchless undecided m; restart outside the undecided set loses the mass
    Q = Q.tocsr()
    # leading class = the class of largest root; its matchless members
    cl = np.bincount(lab, minlength=len(size))
    best = None
    for c in np.nonzero(size > 1)[0]:
        mem = uidx[lab == c]; k = int(D['nomatch'][mem].sum())
        if len(mem) == res[0]['states'] and k == res[0]['without_a_match']: best = c
    inlead = lab[loc[m_und]] == best
    Cidx = np.nonzero(inlead)[0]
    QCC = Q[Cidx][:, Cidx].tocsr()
    mu = np.ones(len(Cidx)) / len(Cidx)
    for _ in range(20000):
        nu = mu @ QCC; s = nu.sum(); nu2 = nu + 0.25 * s * mu; nu2 /= nu2.sum()
        if np.abs(nu2 - mu).sum() < 1e-15: mu = nu2; break
        mu = nu2
    lamC = float((mu @ QCC).sum() / mu.sum())
    # downstream of the leading class
    reach = np.zeros(Q.shape[0], dtype=bool); reach[Cidx] = True; frontier = Cidx
    QT = Q.tocsc()
    while len(frontier):
        nxt = np.unique(Q[frontier].indices); nxt = nxt[~reach[nxt]]; reach[nxt] = True; frontier = nxt
    Didx = np.nonzero(reach & ~inlead)[0]
    full = np.zeros(Q.shape[0]); full[Cidx] = mu
    if len(Didx):
        QDD = Q[Didx][:, Didx].tocsc(); b = (mu @ Q[Cidx][:, Didx])
        from scipy.sparse.linalg import spsolve
        A = (lamC * sp.identity(len(Didx), format='csc') - QDD.T).tocsc()
        muD = spsolve(A, np.asarray(b).ravel())
        full[Didx] = muD
    assert full.min() > -1e-15
    full = np.maximum(full, 0); full /= full.sum()
    resid = np.abs(full @ Q - lamC * full).sum()
    p = full[full > 0]
    out.update(lambda_from_left_vector=lamC, residual_l1=float(resid), entropy_bits=float(-(p * np.log2(p)).sum()), effective_number_of_states=float(1 / (p * p).sum()),
               share_inside_the_leading_class=float(full[Cidx].sum()), support=int((full > 0).sum()), matchless_undecided=int(len(m_und)))

def info(d, E, out, K=40):
    D = load(d, E); N = D['N']; S = Smat(D)
    mless = np.nonzero(D['nomatch'])[0]
    T = ending_matrix(D, S, mless)                      # N x (#matchless)
    nxt = np.where(D['frozen'][mless], mless, D['rs'][mless])
    Kc = (T @ sp.csr_matrix((np.ones(len(mless)), (np.arange(len(mless)), nxt)), shape=(len(mless), N))).tocsr()
    assert abs(Kc.sum(axis=1) - 1).max() < 1e-12
    def H(p):
        p = p[p > 0]; return float(-(p * np.log2(p)).sum())
    Dm = np.eye(N); bits = [math.log2(N)]; KT = Kc.T.tocsr()
    for k in range(1, K + 1):
        Dm = (KT @ Dm.T).T                              # rows: start universe, columns: universe after k cycles
        marg = Dm.mean(axis=0)
        logs = np.zeros_like(Dm); np.log2(Dm, out=logs, where=Dm > 0)
        cond = float(-(Dm * logs).sum() / N)
        bits.append(H(marg) - cond)
    out.update(E=E, states=N, bits=bits)

def exact(d, E, out):
    D = load(d, E); N = D['N']
    # graph of all moves: splices, and the restart of a matchless state that is not frozen
    nm = np.nonzero(D['nomatch'] & ~D['frozen'])[0]
    A = sp.csr_matrix((np.ones(len(D['sdat'])), D['sdat'], D['soff']), shape=(N, N)) + sp.csr_matrix((np.ones(len(nm)), (nm, D['rs'][nm])), shape=(N, N))
    AT = A.T.tocsr()
    can = D['immortal'].copy(); frontier = np.nonzero(can)[0]
    while len(frontier):
        nx = np.unique(AT[frontier].indices); nx = nx[~can[nx]]; can[nx] = True; frontier = nx
    U = np.nonzero(can & ~D['immortal'])[0]
    out.update(E=E, immortal=int(D['immortal'].sum()), can_reach_an_immortal_universe=int(can.sum()))
    if len(U) == 0:
        out.update(acyclic=True, p_never_freezes=str(F(int(D['immortal'].sum()), N))); return
    sub = A[U][:, U].tocsr(); ncomp, lab = connected_components(sub, directed=True, connection='strong')
    acyc = ncomp == len(U) and sub.diagonal().sum() == 0
    out.update(acyclic=bool(acyc), states_outside_the_immortal_ones_that_can_reach_them=int(len(U)))
    if not acyc: return
    z = {int(i): F(1) for i in np.nonzero(D['immortal'])[0]}
    # evaluate in order of dependencies, iteratively
    todo = [int(u) for u in U]; pending = set(todo)
    def succ(i):
        if D['nomatch'][i]: return [(int(D['rs'][i]), 1)], 1
        a, b = D['soff'][i], D['soff'][i + 1]
        return [(int(t), int(w)) for t, w in zip(D['sdat'][a:b], D['swt'][a:b])], int(D['W'][i])
    stack = []
    for s0 in todo:
        if s0 in z: continue
        stack.append(s0)
        while stack:
            i = stack[-1]; sc, Wt = succ(i); miss = [t for t, w in sc if can[t] and t not in z]
            if miss: stack.extend(miss); continue
            z[i] = sum((F(w, Wt) * z[t] for t, w in sc if can[t]), F(0)); stack.pop()
    tot = sum(z.values(), F(0)) / N
    out.update(p_never_freezes=str(tot), decimal=float(tot))

if __name__ == '__main__':
    what, d, E = sys.argv[1], sys.argv[2], int(sys.argv[3]); out = {}; t0 = time.time()
    if what == 'perron': perron(d, E, out)
    elif what == 'qsd': qsd(d, E, out)
    elif what == 'info': info(d, E, out, K=int(sys.argv[4]) if len(sys.argv) > 4 else 40)
    elif what == 'exact': exact(d, E, out)
    out['what'] = what; out['seconds'] = round(time.time() - t0, 1)
    print(json.dumps(out))
