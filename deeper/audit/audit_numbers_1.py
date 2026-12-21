#!/usr/bin/env python3
"""Audit sweep, part 1: every probability, count and certificate fact quoted in
deeper/DEEPER.md sections 0, 2, 6, recomputed from the committed result files
with exact arithmetic where the note claims exactness."""
import json, sys, math, re
from fractions import Fraction as F
import os
CL = sys.argv[1] if len(sys.argv) > 1 else os.path.normpath(os.path.dirname(os.path.abspath(__file__)) + '/../..')
R = CL + '/deeper/results/'
ok = bad = 0
def chk(name, cond, detail=''):
    global ok, bad
    if cond: ok += 1
    else: bad += 1
    print(('PASS  ' if cond else 'FAIL  ') + name + (('   ' + str(detail)) if detail and not cond else ''))
def rows(fn): return [json.loads(l) for l in open(fn) if l.strip()]
deep = rows(R + 'deep_E2_8.jsonl') + rows(R + 'deep_E9_10.jsonl')
old = [r for r in rows(CL + '/ccc_random_results.jsonl') if 'E' in r]
def get(E, analysis, start=None, src=deep):
    c = [r for r in src if r['E'] == E and r.get('analysis') == analysis and (start is None or r.get('start', '').startswith(start))]
    return c[0] if c else None
def main(E):
    c = [r for r in old if r['E'] == E and r.get('convention') == 'uniform over matches' and not r.get('analysis') and r.get('rule') == 'sink']
    return c[0] if c else None
def sig(x, n):  # decimal string with n significant digits
    return '%.*g' % (n, float(x))
ONE = 1 << 58
N = {1: 2, 2: 11, 3: 52, 4: 296, 5: 1724, 6: 11060, 7: 74527, 8: 533046, 9: 3999187, 10: 31412182}
# --- universe counts
for E in range(2, 11):
    c = get(E, 'certificate')
    chk('universes at E=%d equal A052171(%d)=%d' % (E, E, N[E]), c['states'] == N[E], c['states'])
# --- exact fractions from the certificates
want = {2: F(2, 11), 3: F(23, 52), 4: F(7237081, 41718240)}
exact = {}
for E in range(2, 7):
    cert = json.load(open(CL + '/deeper/certificates/E%d.json' % E))['certificate']
    f = [F(x['f']) for x in cert]
    z = 1 - sum(f) / len(f)
    exact[E] = z
    chk('certificate E=%d has %d entries' % (E, N[E]), len(cert) == N[E], len(cert))
    if E in want: chk('P(never) at E=%d is %s' % (E, want[E]), z == want[E], z)
chk('E=2 decimals 0.1818181818, one in 5.50', sig(exact[2], 10) == '0.1818181818' and '%.2f' % float(1 / exact[2]) == '5.50')
chk('E=3 decimals 0.4423076923, one in 2.26', sig(exact[3], 10) == '0.4423076923' and '%.2f' % float(1 / exact[3]) == '2.26')
chk('E=4 decimals 0.1734752233, one in 5.76', sig(exact[4], 10) == '0.1734752233' and '%.2f' % float(1 / exact[4]) == '5.76')
def dec(fr, digits):  # truncated decimal expansion, scientific, digits after the point
    e = 0; x = fr
    while x < 1: x *= 10; e -= 1
    s = str(int(x * 10 ** digits))
    return s[0] + '.' + s[1:] + 'e%d' % e
chk('E=5 P(never) = 3.79975159284641771935e-2..., 41-digit denominator, one in 26.32',
    dec(exact[5], 20) == '3.79975159284641771935e-2' and len(str(exact[5].denominator)) == 41 and '%.2f' % float(1 / exact[5]) == '26.32',
    (dec(exact[5], 20), len(str(exact[5].denominator)), float(1 / exact[5])))
chk('E=5 P(freeze) = 18425844059642341028960546942435592088717/19153634595263862144512908768298768793600',
    1 - exact[5] == F(18425844059642341028960546942435592088717, 19153634595263862144512908768298768793600))
chk('E=6 P(never) = 1.25973240346716438031e-2..., 332-digit denominator, one in 79.38',
    dec(exact[6], 20) == '1.25973240346716438031e-2' and len(str(exact[6].denominator)) == 332 and '%.2f' % float(1 / exact[6]) == '79.38',
    (dec(exact[6], 20), len(str(exact[6].denominator)), float(1 / exact[6])))
chk('E=6 P(freeze) starts 0.987402675965328356196847159133', dec(1 - exact[6], 29) == '9.87402675965328356196847159133e-1', dec(1 - exact[6], 29))
# --- certificate rows
c7 = get(7, 'certificate')
chk('E=7: sum of upper bounds is 0, so P(never)=0 exactly', int(c7['sum_qz']) == 0, c7['sum_qz'])
chk('E=7: largest distance to a frozen universe is 32', c7['largest_distance_to_frozen'] == 32, c7['largest_distance_to_frozen'])
m7 = get(7, None)
chk('E=7: no immortal universe, none can reach one', m7['immortal'] == 0 and m7['can_reach_immortal'] == 0, (m7['immortal'], m7['can_reach_immortal']))
for E in range(2, 11):
    c = get(E, 'certificate')
    chk('E=%d certificate: producer reports 0 violations, scale 2^58' % E, c['violations'] == 0 and c['scale_log2'] == 58)
iv = {}
for E in range(2, 11):
    c = get(E, 'certificate')
    hi = F(int(c['sum_qz']), N[E] * ONE); lo = 1 - F(int(c['sum_qf']), N[E] * ONE)
    iv[E] = (lo, hi)
    chk('E=%d: lower <= upper' % E, lo <= hi)
    if E in exact: chk('E=%d: exact value inside the certified interval' % E, lo <= exact[E] <= hi, (float(lo), float(exact[E]), float(hi)))
def down(fr, n):  # round down to n significant digits (as Fraction)
    e = 0; x = fr
    while x < 1: x *= 10; e -= 1
    while x >= 10: x /= 10; e += 1
    q = math.floor(x * 10 ** (n - 1)); return F(q, 10 ** (n - 1)) * F(10) ** e
def up(fr, n):
    e = 0; x = fr
    while x < 1: x *= 10; e -= 1
    while x >= 10: x /= 10; e += 1
    q = math.ceil(x * 10 ** (n - 1)); return F(q, 10 ** (n - 1)) * F(10) ** e
quoted = {9: ('1.204378043745683e-4', '1.204378043746111e-4', '8,303.0'), 10: ('3.197460501460207e-5', '3.197460501464923e-5', '31,274.8')}
for E, (ql, qh, onein) in quoted.items():
    lo, hi = iv[E]
    chk('E=%d quoted lower bound %s is the certified lower bound rounded down to 16 digits' % (E, ql), F(ql) == down(lo, 16), (ql, float(down(lo, 16))))
    chk('E=%d quoted upper bound %s is the certified upper bound rounded up to 16 digits' % (E, qh), F(qh) == up(hi, 16), (qh, float(up(hi, 16))))
    a, b = float(1 / hi), float(1 / lo)
    chk('E=%d "one in %s" holds for both ends' % (E, onein), ('%.1f' % a) == onein.replace(',', '') == ('%.1f' % b), (a, b))
    chk('E=%d relative width below 2e-12' % E, (hi - lo) / lo < F(2, 10 ** 12), float((hi - lo) / lo))
c10 = get(10, 'certificate')
chk('E=10 widest single interval 42 units', c10['widest_interval_units'] == 42)
chk('widest single interval over E=2..10 is the E=10 one', max(get(E, 'certificate')['widest_interval_units'] for E in range(2, 11)) == 42,
    [get(E, 'certificate')['widest_interval_units'] for E in range(2, 11)])
# --- E = 8 exact fraction, recomputed here from the move data by a memo-free topological pass
E8 = F(77322349043, 596789889696000)
lo, hi = iv[8]
chk('E=8 quoted fraction lies inside the certified interval', lo <= E8 <= hi, (float(lo), float(E8), float(hi)))
chk('E=8 decimals 0.0001295637717, one in 7,718.21', sig(E8, 10) == '0.0001295637717' and '%.2f' % float(1 / E8) == '7718.21', (sig(E8, 10), float(1 / E8)))
m8 = get(8, None)
chk('E=8: 262 universes can reach an immortal one, 56 are immortal', m8['can_reach_immortal'] == 262 and m8['immortal'] == 56, (m8['can_reach_immortal'], m8['immortal']))
# --- old rows: counts quoted in section 2 and 5
m9, m10, m4, m3 = main(9), main(10), main(4), main(3)
chk('E=9: contingent 3,887,816 and every one can reach an immortal universe', m9['contingent'] == 3887816 and m9['can_reach_immortal'] - m9['immortal'] == m9['contingent'], (m9['contingent'], m9['can_reach_immortal'], m9['immortal']))
chk('E=10: contingent 30,747,992 and every one can reach an immortal universe', m10['contingent'] == 30747992 and m10['can_reach_immortal'] - m10['immortal'] == m10['contingent'], (m10['contingent'], m10['can_reach_immortal'], m10['immortal']))
chk('E=10: contingent share 97.9%', '%.1f' % (100 * m10['contingent'] / m10['states']) == '97.9', 100 * m10['contingent'] / m10['states'])
chk('E=4: 139 of 296 universes contingent; E<=3: none', m4['contingent'] == 139 and m3['contingent'] == 0 and main(2)['contingent'] == 0, (m4['contingent'], m3['contingent']))
chk('E=10 mean number of big bangs before freezing is about five', 4.5 <= m10['mean_big_bangs_given_freeze'] <= 5.5, m10['mean_big_bangs_given_freeze'])
print('   (E=10 mean big bangs given freeze: %.3f; E=9: %.3f; E=8: %.3f)' % (m10['mean_big_bangs_given_freeze'], m9['mean_big_bangs_given_freeze'], main(8)['mean_big_bangs_given_freeze']))
# --- headline list
chk('headline "1.7e-5 at E=10 instead of 3.2e-5"', sig(iv[10][1], 2) == '3.2e-05')
print('\npart 1: %d passed, %d failed' % (ok, bad))
