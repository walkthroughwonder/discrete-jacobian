#!/usr/bin/env python3
"""Audit of 2026-12-20: a fresh Monte Carlo on labelled edge lists, written from
the rule text only. It follows single universes (one match chosen uniformly at
random, sink restart) and compares the share that never freezes, and the
number of big bangs before freezing, with the exact chain of DEEPER.md."""
import json, random, sys, math
from fractions import Fraction as F
import os
CL = os.path.normpath(os.path.dirname(os.path.abspath(__file__)) + '/../..')
def matches(s):
    out = []
    for i, (a, a2) in enumerate(s):
        if a != a2: continue
        for j, (b, c) in enumerate(s):
            if b != c and b != a and c != a: out.append((i, j))
    return out
def splice(s, i, j):
    a = s[i][0]; b, c = s[j]
    t = [e for k, e in enumerate(s) if k != i and k != j]
    t.append((a, b)); t.append((c, a)); return t
def restart(s):
    out = {}
    for (u, v) in s:
        if u != v: out[u] = out.get(u, 0) + 1
    return [((v, v) if (u != v and out.get(v, 0) == 0) else (u, v)) for (u, v) in s]
def run(s, rng, cap=80):
    bangs = 0
    while True:
        while True:
            m = matches(s)
            if not m: break
            i, j = m[rng.randrange(len(m))]; s = splice(s, i, j)
        t = restart(s)
        if sorted(t) == sorted(s): return bangs          # frozen
        bangs += 1; s = t
        if bangs >= cap: return -1                        # still going: counted as never freezing
def experiment(E, start, n_samples, seed):
    rng = random.Random(seed); never = 0; hist = {}
    reps = [[tuple(e) for e in x['state']] for x in json.load(open(CL + '/deeper/certificates/E%d.json' % E))['certificate']] if start == 'uniform' else None
    for _ in range(n_samples):
        if start == 'uniform': s = list(reps[rng.randrange(len(reps))])
        else: s = [(rng.randrange(start), rng.randrange(start)) for _ in range(E)]
        b = run(s, rng)
        if b < 0: never += 1
        else: hist[b] = hist.get(b, 0) + 1
    return never, hist
if __name__ == '__main__':
    n_samples = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    exactU = {3: F(23, 52), 4: F(7237081, 41718240)}
    for E in (5, 6):
        c = json.load(open(CL + '/deeper/certificates/E%d.json' % E))['certificate']; exactU[E] = 1 - sum(F(x['f']) for x in c) / len(c)
    deep = [json.loads(l) for l in open(CL + '/deeper/results/deep_E2_8.jsonl')]
    lab = {(r['E'], x['n']): x['p_never_freezes_upper'] for r in deep if r.get('analysis') == 'labelled measure' for x in r['rows']}
    pop = {r['E']: r for r in deep if r.get('analysis') == 'population' and r.get('start', '').startswith('uniform')}
    res = []
    for E in (3, 4, 5, 6):
        for start in ('uniform', E if (E, E) in lab else None, 10):
            if start is None: continue
            never, hist = experiment(E, start, n_samples, seed=20261220 + 97 * E + (0 if start == 'uniform' else start))
            p = float(exactU[E]) if start == 'uniform' else lab[(E, start)]
            se = math.sqrt(p * (1 - p) / n_samples); z = (never / n_samples - p) / se
            row = dict(E=E, start=('uniform over classes' if start == 'uniform' else 'labelled multigraph on %d points' % start), samples=n_samples, never_freezes_observed=never / n_samples, exact_chain=p, standard_error=se, deviation_in_standard_errors=z)
            if start == 'uniform':
                fk = pop[E]['frozen_after_exactly_k_big_bangs']; chi = 0.0; cells = 0
                for k in range(0, 12):
                    e = fk[k] * n_samples if k < len(fk) else 0
                    if e >= 20: chi += (hist.get(k, 0) - e) ** 2 / e; cells += 1
                row.update(chi_square_big_bangs_before_freezing=chi, cells=cells)
            res.append(row); print(json.dumps(row), flush=True)
