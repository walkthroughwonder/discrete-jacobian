#!/usr/bin/env python3
"""Audit sweep, part 2: the tables of deeper/DEEPER.md, parsed from the note
itself and compared cell by cell with the committed result files."""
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
    if not cond: print('FAIL  ' + name + '   ' + str(detail))
def rows(fn): return [json.loads(l) for l in open(fn) if l.strip()]
deep = rows(R + 'deep_E2_8.jsonl') + rows(R + 'deep_E9_10.jsonl')
old = [r for r in rows(CL + '/ccc_random_results.jsonl') if 'E' in r]
def get(E, analysis, start=None):
    c = [r for r in deep if r['E'] == E and r.get('analysis') == analysis and (start is None or r.get('start', '').startswith(start))]
    return c[0] if c else None
def main(E):
    return [r for r in old if r['E'] == E and r.get('convention') == 'uniform over matches' and not r.get('analysis') and r.get('rule') == 'sink'][0]
doc = open(CL + '/deeper/DEEPER.md').read().split('\n')
def tables():
    out, cur = [], None
    for ln in doc:
        if ln.startswith('|'):
            cells = [c.strip() for c in ln.strip().strip('|').split('|')]
            if cur is None: cur = []; out.append(cur)
            if not all(set(c) <= set('-: ') for c in cells): cur.append(cells)
        else: cur = None
    return out
T = tables()
def find(header_start):
    for t in T:
        if t[0][0].startswith(header_start[0]) and (len(header_start) == 1 or t[0][1].startswith(header_start[1])): return t
    raise SystemExit('table not found: %r' % (header_start,))
def num(s): return float(s.replace(',', '').replace('%', '').replace('*', ''))
def g(x, n): return '%.*g' % (n, x)
def same_sig(quoted, value, tol_digits=None):
    """quoted (string) equals value rounded to the number of significant digits quoted"""
    q = quoted.replace(',', '')
    digits = len(re.sub(r'[^0-9]', '', re.sub(r'e[-+]?\d+$', '', q)).lstrip('0')) or 1
    return math.isclose(float(q), float(g(value, digits)), rel_tol=1e-12, abs_tol=0)
# ---------- section 2, table by E
t = find(('E', 'every universe equally likely'))
labn = {}
for E in range(2, 11):
    r = get(E, 'labelled measure')
    for x in r['rows']: labn[(E, x['n'])] = (x['p_never_freezes_lower'], x['p_never_freezes_upper'])
for E in (7, 8, 9):
    d = json.load(open(R + 'labelled_nauty_E%d.json' % E))
    for x in d['rows']:
        a = (x['p_never_freezes_lower'], x['p_never_freezes_upper'])
        if (E, x['n']) in labn:
            b = labn[(E, x['n'])]
            chk('nauty weights agree with enumeration weights, E=%d n=%d' % (E, x['n']), math.isclose(a[0], b[0], rel_tol=1e-9, abs_tol=1e-300) and math.isclose(a[1], b[1], rel_tol=1e-9, abs_tol=1e-300), (a, b))
        else: labn[(E, x['n'])] = a
ONE = 1 << 58
def uni(E):
    c = get(E, 'certificate'); return (1 - int(c['sum_qf']) / (c['states'] * ONE), int(c['sum_qz']) / (c['states'] * ONE))
for row in t[1:]:
    E = int(row[0]); u = uni(E); l = labn.get((E, E))
    chk('sec2 E-table uniform column E=%d (%s)' % (E, row[1]), same_sig(row[1], u[1]) and same_sig(row[1], max(u[0], 0)), (row[1], u))
    chk('sec2 E-table labelled column E=%d (%s) [n=E available: %s]' % (E, row[2], l is not None), l is not None and same_sig(row[2], l[0]) and same_sig(row[2], l[1]), (row[2], l))
    if row[3]:
        chk('sec2 E-table ratio E=%d (%s)' % (E, row[3]), l is not None and same_sig(row[3], l[1] / u[1]), (row[3], l and l[1] / u[1]))
# ---------- section 2, table by n
t = find(('n', '3'))
ns = [int(x) for x in t[0][1:]]
for row in t[1:]:
    E = int(row[0].split('=')[1])
    for n, cell in zip(ns, row[1:]):
        l = labn.get((E, n))
        chk('sec2 n-table E=%d n=%d (%s)' % (E, n, cell), l is not None and same_sig(cell, l[0]) and same_sig(cell, l[1]), (cell, l))
# ---------- section 4: closed classes
cc = rows(R + 'closed_classes_E2_10.jsonl')
t = find(('E', 'class'))
got = []
for r in cc:
    if r.get('summary'): chk('closed classes summary: 12 = 11 clocks + 1', r['closed_classes'] == 12 and r['doubling_clocks'] == 11 and r['others'] == 1, r); continue
    chk('closed classes E=%d: clocks found = clocks expected' % r['E'], r['doubling_clocks'] == r['clocks_expected_from_E_equals_k_times_2_to_n_plus_1'], r['E'])
    for c in r['classes']:
        name = ('clock %d x %d' % (c['doubling_clock'][0], 2 ** c['doubling_clock'][1] + 1)) if c.get('doubling_clock') else 'the exception'
        got.append((r['E'], name, c['states'], ','.join(map(str, c['vertices'])), c['big_bangs_per_lap']))
want = [(int(r[0]), r[1], int(r[2]), r[3], int(r[4])) for r in t[1:]]
chk('sec4 class table equals results (as multisets)', sorted(got) == sorted(want), (sorted(got), sorted(want)))
# clocks: lap length n+1
for (E, name, states, verts, laps) in want:
    if name.startswith('clock'):
        k, m = name.split()[1], int(name.split()[3]); n = int(math.log2(m - 1))
        chk('sec4 %s at E=%d: k*m=E and n+1=%d big bangs per lap' % (name, E, n + 1), int(k) * m == E and laps == n + 1, (name, E, laps))
# ---------- section 4: four vertices
A050929 = [1, 2, 11, 47, 198, 713, 2423, 7388, 21003, 55433, 137944, 324659, 729022, 1567139, 3242954, 6479759, 12547894]
v4 = {r['E']: r for r in rows(R + 'small_v4_E2_16.jsonl')}
for E in range(2, 17): chk('four vertices: states at E=%d equal A050929(%d)' % (E, E), v4[E]['states'] == A050929[E], (v4[E]['states'], A050929[E]))
t = find(('E', 'states on at most 4 vertices'))
def nclocks(E): return sum(1 for n in range(0, 8) if E % (2 ** n + 1) == 0)
for row in t[1:]:
    E = int(row[0]); r = v4[E]
    chk('sec4 four-vertex table row E=%d' % E, (num(row[1]), num(row[2]), num(row[3]), num(row[4]), num(row[5])) == (r['states'], r['immortal'], r['clocks_predicted'], r['clocks_found'], r['other_closed_classes']),
        (row, r['states'], r['immortal'], r['clocks_predicted'], r['clocks_found'], r['other_closed_classes']))
    chk('four vertices E=%d: predicted = number of ways E = k(2^n+1)' % E, r['clocks_predicted'] == nclocks(E), (r['clocks_predicted'], nclocks(E)))
for E in range(2, 17):
    r = v4[E]
    if E != 4: chk('four vertices E=%d: only clocks, as many as predicted' % E, r['other_closed_classes'] == 0 and r['clocks_found'] == nclocks(E), r['E'])
    else: chk('four vertices E=4: the exception shows up', r['other_closed_classes'] == 1 and r['clocks_found'] == 1, (r['other_closed_classes'], r['clocks_found']))
v3 = {r['E']: r for r in rows(R + 'small_v3_E2_24.jsonl')}
chk('three vertices: E=2..24 all present', sorted(v3) == list(range(2, 25)))
chk('three vertices: only clocks, 27 of them', sum(r['clocks_found'] for r in v3.values()) == 27 and all(r['other_closed_classes'] == 0 and r['clocks_found'] == nclocks(E) for E, r in v3.items()), sum(r['clocks_found'] for r in v3.values()))
clk = rows(CL + '/ccc_clocks_results.jsonl')
# immortal counts on <= 3 and <= 4 vertices against the all-orders analysis by_V of ccc_random_results (E <= 10)
for E in range(2, 11):
    m = main(E)
    # by_V: {V: [count, share that freezes?]} -- only counts used here if available
    r3, r4 = v3[E], v4[E]
    chk('E=%d: every immortal universe on <=3 vertices is counted the same by both small-vertex programs' % E, sum(r4['immortal_by_vertices'][str(v)] for v in (1, 2, 3)) == r3['immortal'], (r3['immortal'], r4['immortal_by_vertices']))
# ---------- section 6: checker coverage
cpp = rows(R + 'cert_check_cpp.jsonl'); py = rows(R + 'cert_check_python.jsonl')
for E in range(2, 11):
    rs = [r for r in cpp if r['E'] == E]
    chk('C++ checker E=%d: every universe, no failure' % E, sum(r['universes_checked'] for r in rs) == rs[0]['universes_in_file'] == get(E, 'certificate')['states'] and all(r['failures'] == 0 for r in rs) and sorted(r['part'] for r in rs) == ['%d/%d' % (i + 1, len(rs)) for i in range(len(rs))], [(r['part'], r['universes_checked']) for r in rs])
rs = [r for r in cpp if r['E'] == 10]
chk('C++ checker E=10: 218,460,407 matches and 161,225,993 links', sum(r['matches_recomputed'] for r in rs) == 218460407 and sum(r['links_checked'] for r in rs) == 161225993, (sum(r['matches_recomputed'] for r in rs), sum(r['links_checked'] for r in rs)))
for E in range(2, 9):
    rs = [r for r in py if r['E'] == E]
    chk('Python checker E=%d: every universe, no failure' % E, sum(r['universes_checked'] for r in rs) == rs[0]['universes_in_file'] and all(r['failures'] == 0 for r in rs), [(r['part'], r['universes_checked']) for r in rs])
rs = [r for r in py if r['E'] == 9]
chk('Python checker E=9: 1,999,594 universes (parts 1/4 and 2/4), no failure', sum(r['universes_checked'] for r in rs) == 1999594 and sorted(r['part'] for r in rs) == ['1/4', '2/4'] and all(r['failures'] == 0 for r in rs), [(r['part'], r['universes_checked']) for r in rs])
for E in range(2, 10):
    a = [r for r in cpp if r['E'] == E]; b = [r for r in py if r['E'] == E]
    if E <= 8: chk('E=%d: both checkers recomputed the same numbers of matches and links' % E, sum(r['matches_recomputed'] for r in a) == sum(r['matches_recomputed'] for r in b) and sum(r['links_checked'] for r in a) == sum(r['links_checked'] for r in b))
# ---------- section 7: Perron table
t = find(('E', 'undecided classes with more than one state'))
for row in t[1:]:
    E = int(row[0]); r = get(E, 'undecided classes'); lead = max(r['classes'], key=lambda c: c['root_upper'])
    chk('sec7 E=%d number of classes' % E, num(row[1]) == r['classes_with_more_than_one_state'], (row[1], r['classes_with_more_than_one_state']))
    m = re.match(r'([\d,]+) \(([\d,]+)\)', row[2])
    chk('sec7 E=%d leading class sizes' % E, (num(m.group(1)), num(m.group(2))) == (lead['states'], lead['without_a_match']), (row[2], lead['states'], lead['without_a_match']))
    lo, hi = F(row[3]), F(row[4]); jl, jh = F(repr(r['spectral_radius_lower'])), F(repr(r['spectral_radius_upper']))
    chk('sec7 E=%d quoted bounds enclose the computed ones and differ by at most 1 unit of the 16th digit' % E, lo <= F(r['spectral_radius_lower']) and hi >= F(r['spectral_radius_upper']) and F(r['spectral_radius_lower']) - lo < F(1, 10 ** 16) and hi - F(r['spectral_radius_upper']) < F(1, 10 ** 16), (row[3], r['spectral_radius_lower'], row[4], r['spectral_radius_upper']))
    chk('sec7 E=%d leading class carries the spectral radius' % E, lead['root_lower'] == r['spectral_radius_lower'] and lead['root_upper'] == r['spectral_radius_upper'])
    chk('sec7 E=%d 1-lambda column' % E, '%.2f%%' % (100 * (1 - r['spectral_radius_upper'])) == row[5] == '%.2f%%' % (100 * (1 - r['spectral_radius_lower'])), (row[5], 100 * (1 - r['spectral_radius_upper'])))
    # every other class root strictly below the leading lower bound
    others = [c for c in r['classes'] if c is not lead]
    chk('sec7 E=%d: listed competing classes have upper bound below the leading lower bound' % E, all(c['root_upper'] < r['spectral_radius_lower'] for c in others), [(c['root_upper']) for c in others][:3])
s13 = math.sqrt(13)
chk('lambda(4) = (1+sqrt 13)/6 inside the bounds', get(4, 'undecided classes')['spectral_radius_lower'] <= (1 + s13) / 6 <= get(4, 'undecided classes')['spectral_radius_upper'])
chk('lambda(5) = 0.744668189194847591 inside the bounds', get(5, 'undecided classes')['spectral_radius_lower'] <= 0.744668189194847591 <= get(5, 'undecided classes')['spectral_radius_upper'])
chk('1 - lambda(10) = 27.164%', '%.3f' % (100 * (1 - get(10, 'undecided classes')['spectral_radius_lower'])) == '27.164')
for E in (6, 9):
    r = get(E, 'undecided classes'); rt = sorted((c['root_upper'] for c in r['classes']), reverse=True)
    chk('E=%d: a competing class within 1.5%% of the leading one' % E, 0 < 1 - rt[1] / rt[0] < 0.015, 1 - rt[1] / rt[0])
    print('   E=%d second root %.6f, leading %.6f, gap %.2f%%' % (E, rt[1], rt[0], 100 * (1 - rt[1] / rt[0])))
# ---------- section 7: QSD table and convergence
t = find(('E', 'effective number of states'))
for row in t[1:]:
    E = int(row[0]); p = get(E, 'population', 'uniform'); q = p['quasi_stationary']; pl = get(E, 'population', 'labelled'); ql = pl['quasi_stationary']
    keys = list(q.keys())
    share = [k for k in keys if 'share' in k][0]
    chk('sec7 QSD row E=%d' % E, same_sig(row[1], q['effective_number_of_states']) and '%.2f' % q['entropy_bits'] == row[2] and '%.1f%%' % (100 * q[share]) == row[3], (row, q['effective_number_of_states'], q['entropy_bits'], q[share]))
    chk('E=%d: labelled start gives the same limit (entropy, effective number, share)' % E, math.isclose(q['entropy_bits'], ql['entropy_bits'], rel_tol=1e-9) and math.isclose(q['effective_number_of_states'], ql['effective_number_of_states'], rel_tol=1e-9) and math.isclose(q[share], ql[share], rel_tol=1e-8), (q['entropy_bits'], ql['entropy_bits'], q['effective_number_of_states'], ql['effective_number_of_states'], q[share], ql[share]))
    u = get(E, 'undecided classes')
    for nm, pp in (('uniform', p), ('labelled', pl)):
        chk('E=%d %s start: survival ratio after removal equals lambda to 13 digits' % (E, nm), abs(pp['ratio_after_removal'] / u['spectral_radius_lower'] - 1) < 5e-13, (pp['ratio_after_removal'], u['spectral_radius_lower']))
        chk('E=%d %s start: one more big bang changes the distribution by < 1e-13' % (E, nm), pp['change_in_one_more_step'] < 1e-13, pp['change_in_one_more_step'])
    chk('E=%d uniform start followed for 400 big bangs' % E, p['aeons'] == 401, p['aeons'])
print('   keys of quasi_stationary:', list(get(10, 'population', 'uniform')['quasi_stationary'].keys()))
print('   labelled-start run lengths (aeons):', [get(E, 'population', 'labelled')['aeons'] for E in range(4, 11)])
# ---------- section 8: bits
t = find(('E', 'at the start'))
ks = [0, 1, 2, 3, 5, 10, 20, 40]
mi = {}
for row in t[1:]:
    E = int(row[0]); r = get(E, 'mutual information'); b = [r['bits_at_start']] + r['bits_after_k_cycles']; mi[E] = b
    chk('sec8 bits row E=%d' % E, all('%.3f' % b[k] == cell for k, cell in zip(ks, row[1:])), (row[1:], ['%.3f' % b[k] for k in ks]))
    chk('sec8 E=%d: start bits = log2(number of universes)' % E, abs(b[0] - math.log2(r['states'])) < 1e-9)
    chk('sec8 E=%d: bits never increase' % E, all(b[i + 1] <= b[i] + 1e-12 for i in range(len(b) - 1)))
print('   first cycle keeps: ' + ', '.join('E=%d %.1f%%' % (E, 100 * mi[E][1] / mi[E][0]) for E in sorted(mi)))
print('   second keeps of the rest: ' + ', '.join('E=%d %.1f%%' % (E, 100 * mi[E][2] / mi[E][1]) for E in sorted(mi)))
print('   after five cycles: ' + ', '.join('E=%d %.3f' % (E, mi[E][5]) for E in sorted(mi)))
print('   after 40: ' + ', '.join('E=%d %.4f' % (E, mi[E][40]) for E in sorted(mi)) + ' ; fall in the last cycle: ' + ', '.join('%.6f' % (mi[E][39] - mi[E][40]) for E in sorted(mi)))
chk('sec8 "9.52 of 16.19 at E=7"', '%.2f' % mi[7][1] == '9.52' and '%.2f' % mi[7][0] == '16.19')
chk('sec8 second cycle keeps between 70% and 84% (E=4..7)', all(70 <= 100 * mi[E][2] / mi[E][1] <= 84 for E in (4, 5, 6, 7)), [100 * mi[E][2] / mi[E][1] for E in (4, 5, 6, 7)])
chk('sec8 after five cycles between 3.1 and 3.6 bits (E=4..7)', all(3.1 <= mi[E][5] <= 3.6 for E in (4, 5, 6, 7)), [mi[E][5] for E in (4, 5, 6, 7)])
first_version = all(71 <= 100 * mi[E][2] / mi[E][1] <= 83 for E in (4, 5, 6, 7)) and all(3.2 <= mi[E][5] <= 3.6 for E in (4, 5, 6, 7))
print('   ranges as first published (71%% to 83%%, 3.2 to 3.6 bits) hold strictly: %s' % first_version)
chk('sec8 at 40 cycles between 2.6 and 2.95 bits (E=3..7)', all(2.6 <= mi[E][40] <= 2.95 for E in (3, 4, 5, 6, 7)), [mi[E][40] for E in (3, 4, 5, 6, 7)])
chk('sec8 still falling by about 0.00002 per cycle at 40', all(0 <= mi[E][39] - mi[E][40] < 5e-5 for E in (3, 4, 5, 6, 7)), [mi[E][39] - mi[E][40] for E in (3, 4, 5, 6, 7)])
chk('sec10 "6.7 of 16.2 bits gone after one cycle at E=7, all but about 3 after ten"', '%.1f' % (mi[7][0] - mi[7][1]) == '6.7' and '%.1f' % mi[7][0] == '16.2' and 2.9 < mi[7][10] < 3.2, (mi[7][0] - mi[7][1], mi[7][10]))
# ---------- section 11
fp = json.load(open(R + 'fingerprint_python.json')); fw = json.load(open(R + 'fingerprint_wolfram.json'))
quoted = {'classes': [2, 11, 52, 296, 1724, 11060], 'matchless': [2, 10, 36, 161, 758, 4363], 'frozen': [1, 3, 7, 25, 83, 398], 'matches': [0, 1, 24, 296, 3024, 28790], 'endings': [2, 11, 54, 400, 3690, 42480]}
for k, v in quoted.items():
    chk('sec11 fingerprint %s' % k, [x[k] for x in fp] == v == [x[k] for x in fw], ([x[k] for x in fp], v))
chk('sec11 fingerprint hashes equal', [x['hash'] for x in fp] == [x['hash'] for x in fw])
chk('sec5: exactly two of the 52 universes with 3 edges have two endings, none with 2 edges', fp[2]['endings_hist'] == [[1, 50], [2, 2]] and fp[1]['endings_hist'] == [[1, 11]], (fp[2]['endings_hist'], fp[1]['endings_hist']))
pb = json.load(open(R + 'planted_bugs.json'))
t = find(('planted bug',))
for row, b in zip(t[1:], pb):
    own = [int(x) for x in row[1].split(',')]; a = [int(x) for x in row[2].split(',')]; c = [int(x) for x in row[3].split(',')]
    chk('sec11 planted bug %d row' % b['bug'], own == b['own_check_violations_E2_to_E6'] and a == [b['python_checker'][str(E)]['failures'] for E in (3, 4, 5, 6)] and c == [b['cpp_checker'][str(E)]['failures'] for E in (3, 4, 5, 6)], (row, b))
    chk('planted bug %d: both checkers exit non-zero for E=3..6' % b['bug'], all(b['python_checker'][str(E)]['exit'] != 0 and b['cpp_checker'][str(E)]['exit'] != 0 for E in (3, 4, 5, 6)))
print('   planted bugs at E=2 (python failures):', [b['python_checker']['2']['failures'] for b in pb])
sc = json.load(open(R + 'sim_compare.json'))
s9, s10 = sc[0], sc[1]
chk('sec11 simulation numbers', s9['samples'] == s10['samples'] == 40000000 and '%.1f' % s9['chi_square'] == '39.5' and '%.1f' % s10['chi_square'] == '60.9' and s9['cells_compared'] == s10['cells_compared'] == 52 and '%.1f' % max(s9['largest_abs_z'], s10['largest_abs_z']) == '2.5' and s9['still_running_after_60_observed'] == 853 and s10['still_running_after_60_observed'] == 627 and '%.1f' % s9['expected'] == '865.9' and '%.1f' % s10['expected'] == '672.9', sc)
ew = json.load(open(R + 'exact_python_vs_wolfram.json'))
chk('sec11 Wolfram exact solve equals Python for E=2..5', all(x['equal'] is True for x in ew if x['E'] <= 5) and [x['python_ccc_exact']['distinctValues'] for x in ew if x['E'] <= 5] == [2, 2, 38, 459] and [x['python_ccc_exact']['meanPfreeze'] for x in ew if x['E'] <= 4] == ['9/11', '29/52', '34481159/41718240'])
wc = json.load(open(R + 'wolfram_certificate_check.json'))
chk('sec11 Wolfram certificate check E=2..6: no failures, same means', [x['E'] for x in wc] == [2, 3, 4, 5, 6] and all(x['wolfram_checkCertificate']['failures'] == 0 and x['equal'] is True for x in wc), wc)
print('\npart 2: %d passed, %d failed' % (ok, bad))
