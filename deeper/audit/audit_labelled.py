#!/usr/bin/env python3
"""Audit: from the sums of audit_nauty.cpp (nauty automorphism counts, certified
bounds read from the certificate files) recompute the labelled measure for
every n, test the range claims of DEEPER.md section 2, the OEIS rows by number
of vertices, and the counts of frozen and immortal universes."""
import json, sys, math, re
from fractions import Fraction as F
import os
HERE = os.path.dirname(os.path.abspath(__file__)); W = HERE + '/results/'; CL = os.path.normpath(HERE + '/../..'); R = CL + '/deeper/results/'
ok = bad = 0
def chk(name, cond, detail=''):
    global ok, bad
    ok += bool(cond); bad += (not cond)
    if not cond: print('FAIL  ' + name + '   ' + str(detail))
ONE = 1 << 58
A136564 = {1: [1, 1], 2: [1, 5, 4, 1], 3: [1, 9, 21, 16, 4, 1], 4: [1, 18, 71, 108, 71, 22, 4, 1], 5: [1, 27, 194, 491, 557, 326, 101, 22, 4, 1],
           6: [1, 43, 476, 1903, 3353, 3062, 1587, 497, 111, 22, 4, 1], 7: [1, 59, 1030, 6298, 16644, 22352, 17035, 7982, 2433, 555, 111, 22, 4, 1]}
A052171 = [1, 2, 11, 52, 296, 1724, 11060, 74527, 533046, 3999187, 31412182]
A050929 = [1, 2, 11, 47, 198, 713, 2423, 7388, 21003, 55433, 137944]
def rows(fn): return [json.loads(l) for l in open(fn) if l.strip()]
deep = rows(R + 'deep_E2_8.jsonl') + rows(R + 'deep_E9_10.jsonl')
old = [r for r in rows(CL + '/ccc_random_results.jsonl') if 'E' in r]
def main(E): return [r for r in old if r['E'] == E and r.get('convention') == 'uniform over matches' and not r.get('analysis') and r.get('rule') == 'sink'][0]
def ff(n, k):
    r = 1
    for i in range(k): r *= (n - i)
    return r
P = {}
for E in range(2, 11):
    d = json.load(open(W + 'nauty_sums_E%d.json' % E)); bv = {int(k): v for k, v in d['by_vertices'].items()}
    chk('E=%d: %d records = A052171, none invalid, no two isomorphic' % (E, d['records']), d['records'] == A052171[E] and d['invalid_records'] == 0 and d['repeated_canonical_forms'] == 0 and d['aut_not_dividing_E_factorial'] == 0 and d['bounds_out_of_range'] == 0, d)
    cnt = [bv.get(V, {'universes': 0})['universes'] for V in range(1, 2 * E + 1)]
    chk('E=%d: counts by vertices sum to the total' % E, sum(cnt) == d['records'])
    if E in A136564: chk('E=%d: counts by number of vertices equal the row of A136564' % E, cnt == A136564[E], cnt)
    chk('E=%d: universes on at most four vertices equal A050929' % E, sum(cnt[:4]) == A050929[E], (sum(cnt[:4]), A050929[E]))
    for n in range(1, 31):
        chk('E=%d n=%d: sum a(c) n(n-1)...(n-V+1) = n^(2E)' % (E, n), sum(int(v['sum_a']) * ff(n, V) for V, v in bv.items()) == n ** (2 * E))
    m = main(E)
    chk('E=%d: frozen and immortal counts equal the all-orders analysis' % E, sum(v['frozen'] for v in bv.values()) == m['frozen_states'] and sum(v['immortal'] for v in bv.values()) == m['immortal'], (sum(v['frozen'] for v in bv.values()), m['frozen_states'], sum(v['immortal'] for v in bv.values()), m['immortal']))
    v3 = [r for r in rows(R + 'small_v3_E2_24.jsonl') if r['E'] == E][0]; v4 = [r for r in rows(R + 'small_v4_E2_16.jsonl') if r['E'] == E][0]
    im = lambda V: bv.get(V, {'immortal': 0})['immortal']
    chk('E=%d: immortal universes on 3 and on 4 vertices equal those of ccc_small_v.cpp' % E, v3['immortal'] == im(1) + im(2) + im(3) and v4['immortal_by_vertices'].get('4', 0) == im(4) and v4['immortal'] == im(1) + im(2) + im(3) + im(4), (v3['immortal'], v4['immortal_by_vertices'], [im(V) for V in range(1, 5)]))
    fr = lambda V: bv.get(V, {'frozen': 0})['frozen']
    chk('E=%d: frozen universes on at most 3 and at most 4 vertices equal those of ccc_small_v.cpp' % E, v3['frozen_states'] == sum(fr(V) for V in (1, 2, 3)) and v4['frozen_states'] == sum(fr(V) for V in (1, 2, 3, 4)), (v3['frozen_states'], v4['frozen_states']))
    def p(n, E=E, bv=bv):
        den = ONE * n ** (2 * E)
        return (F(sum(int(v['sum_a_one_minus_qf']) * ff(n, V) for V, v in bv.items()), den), F(sum(int(v['sum_a_qz']) * ff(n, V) for V, v in bv.items()), den))
    P[E] = p
    # compare with the rows of ccc_deep (weights from the enumeration)
    lm = [r for r in deep if r['E'] == E and r.get('analysis') == 'labelled measure'][0]
    for x in lm['rows']:
        lo, hi = p(x['n'])
        chk('E=%d n=%d: nauty-weight bounds agree with ccc_deep rows' % (E, x['n']), math.isclose(float(lo), x['p_never_freezes_lower'], rel_tol=1e-12, abs_tol=1e-300) and math.isclose(float(hi), x['p_never_freezes_upper'], rel_tol=1e-12, abs_tol=1e-300), (float(lo), x['p_never_freezes_lower'], float(hi), x['p_never_freezes_upper']))
print('labelled measure, n = E:   ' + '   '.join('E=%d %.4g' % (E, float(P[E](E)[1])) for E in range(2, 11)))
table = {}
for E in (8, 9, 10):
    vals = [(n, P[E](n)) for n in range(3, 101)]
    lo8 = min(float(v[0]) for n, v in vals if n >= 8); hi8 = max(float(v[1]) for n, v in vals if n >= 8)
    arg_hi = max((float(v[1]), n) for n, v in vals if n >= 8)[1]; arg_lo = min((float(v[0]), n) for n, v in vals if n >= 8)[1]
    print('E=%d, every n from 8 to 100: between %.4g (at n=%d) and %.4g (at n=%d); width of the certified interval at most %.1e (relative)' % (E, lo8, arg_lo, hi8, arg_hi, max(float((v[1] - v[0]) / v[1]) for n, v in vals)))
    table[E] = [dict(n=n, p_never_freezes_lower=float(v[0]), p_never_freezes_upper=float(v[1])) for n, v in vals]
    if E == 9:
        chk('E=9: between 1.0e-5 and 2.5e-5 for EVERY n from 8 to 100', all(F(10, 10 ** 6) <= v[0] and v[1] <= F(25, 10 ** 6) for n, v in vals if n >= 8), (lo8, hi8))
        first_version_9 = all(F(11, 10 ** 6) <= v[0] and v[1] <= F(24, 10 ** 6) for n, v in vals if n >= 8)
    if E == 10:
        chk('E=10: between 1.0e-5 and 1.8e-5 for EVERY n from 8 to 100', all(F(10, 10 ** 6) <= v[0] and v[1] <= F(18, 10 ** 6) for n, v in vals if n >= 8), (lo8, hi8))
        first_version_10 = all(F(11, 10 ** 6) <= v[0] and v[1] <= F(18, 10 ** 6) for n, v in vals if n >= 8)
    if E == 8:
        # "falls like a power of n": log-log slope between successive n
        import math as _m
        sl = [(_m.log(float(P[8](n2)[1])) - _m.log(float(P[8](n1)[1]))) / (_m.log(n2) - _m.log(n1)) for n1, n2 in ((10, 20), (20, 50), (50, 100), (100, 1000), (1000, 10000))]
        print('E=8 log-log slopes between n = 10, 20, 50, 100, 1000, 10000: ' + ', '.join('%.2f' % s for s in sl))
        chk('E=8: decreasing in n from 3 to 100', all(P[8](n + 1)[1] < P[8](n)[0] for n in range(3, 100)))
print('E=8 at n=8: %.4g; E=9 at n=9: %.4g; E=10 at n=10: %.4g' % (float(P[8](8)[1]), float(P[9](9)[1]), float(P[10](10)[1])))
u8 = F(77322349043, 596789889696000)
print('E=8: %.0f times smaller than the uniform figure on 8 points, %.0f times on 10 points' % (float(u8 / P[8](8)[1]), float(u8 / P[8](10)[1])))
print('ranges as first published (1.1e-5 to 2.4e-5 at E=9, 1.1e-5 to 1.8e-5 at E=10) hold strictly: %s, %s' % (first_version_9, first_version_10))
json.dump(dict(what='P(never freezes) for a random labelled multigraph on n points, n = 3..100, from nauty automorphism counts and the certified bounds',
               factor_at_E8=dict(on_8_points=float(u8 / P[8](8)[1]), on_10_points=float(u8 / P[8](10)[1])), rows={str(E): table[E] for E in table}),
          open(W + 'labelled_every_n.json', 'w'), indent=0)
print('\nlabelled audit: %d passed, %d failed' % (ok, bad))
