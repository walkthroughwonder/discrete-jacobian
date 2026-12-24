# Compares the sweep of July 2026 (../../phase1) with the exact results for the 1501 rules in this folder.
# Run it inside the repository discrete-jacobian:  cd schedulers/code; python3 july_sweep.py
#
# Two notions differ.  (1) The gate "semantically D1" of July also counts readings of the result that no step can have
# produced, because an old vertex plays the part of a created one; "locally invertible" in the paper does not count them.
# (2) The July searcher ignores collisions of two states that can reach each other; the paper counts them.
import json, collections
from itertools import permutations
JULY = '../../phase1/'

def least(rule):
    L, R = [[tuple(e) for e in side] for side in rule]
    old = sorted({v for e in L for v in e}); new = sorted({v for e in R for v in e} - set(old)); best = None
    for p in permutations(range(len(old))):
        for q in permutations(range(len(old), len(old) + len(new))):
            m = dict(zip(old, p)); m.update(zip(new, q))
            c = (tuple(sorted((m[a], m[b]) for a, b in L)), tuple(sorted((m[a], m[b]) for a, b in R)))
            if best is None or c < best: best = c
    return best
side = lambda E: ' '.join(chr(97 + a) + chr(97 + b) for a, b in E)
name = lambda r: side(r[0]) + ' -> ' + side(r[1])
names = lambda S: ', '.join(sorted(map(name, S))) or 'none'

rules = {least(r) for r in json.load(open('rules_python.json'))}
size = {least(c[1]): c[2] for c in json.load(open('certs.json'))['certs']}      # first failing size of the 1466 rules
invertible = {least(r) for r in json.load(open('local_inverse.json'))}
def adds_piece(r):                                                              # R = L + N, no old vertex in N
    d = collections.Counter(r[1]) - collections.Counter(r[0]); old = {v for e in r[0] for v in e}
    return not collections.Counter(r[0]) - collections.Counter(r[1]) and all(v not in old for e in d for v in e)
always = {r for r in rules if adds_piece(r)}; some = rules - always - set(size)
assert (len(rules), len(always), len(some), len(size), len(invertible)) == (1501, 17, 18, 1466, 248)

sweep = [x for x in map(json.loads, open(JULY + 'maxsweep_log.jsonl')) if x['stage'] == 1]
for x in sweep: x['key'] = least(x['rule'])
listed = {x['key'] for x in sweep}; assert listed <= rules
gate = [x for x in sweep if x['status'] == 'swept']; passed = {x['key'] for x in gate}; assert passed <= invertible
print(f"rules in the sweep: {len(sweep)} entries, {len(listed)} different rules")
print(f"passed the July gate: {len(gate)} entries, {len(passed)} different rules, all of them locally invertible")
print(f"locally invertible, changing something, and in the sweep, but stopped by the gate: "
      f"{len({r for r in listed & invertible if r[0] != r[1]} - passed)}")

def tier(title, max_edges, entries):
    hit = {x['key'] for x in entries if x['genuine']}; miss = {x['key'] for x in entries} - hit
    print(f"\n{title}: {len(entries)} entries, {len(hit | miss)} different rules")
    print(f"  collide under f_min: {sum(bool(x['genuine']) for x in entries)} entries, {len(hit)} different rules")
    print(f"    reversible under every scheduler: {names(hit & always)}")
    print(f"    reversible under some other scheduler: {names(hit & some)}")
    print(f"  do not collide in range: {len(miss)} different rules")
    print(f"    reversible under every scheduler: {names(miss & always)}")
    print(f"    reversible under some scheduler: {names(miss & some)}")
    late = miss & set(size); by_size = dict(sorted(collections.Counter(size[r] for r in late).items()))
    print(f"    no reversible scheduler: {len(late)}, by first failing size: {by_size}")
    small = {r for r in late if size[r] <= max_edges}
    ignored = {x['key'] for x in entries if x['key'] in small and x['artifacts']}
    print(f"      failing within the range of edges: {len(small)}, of these with ignored collisions in the July log: {len(ignored)}")
    if 'ambiguous' in entries[0]:
        calm = [x for x in entries if not x['ambiguous']]
        print(f"  not ambiguous in range: {len(calm)} entries" + (f", {names({x['key'] for x in calm})}" if len(calm) < 5 else ""))
tier('sweep, at most 4 vertices and 3 edges', 3, gate)
for file, v, e in (('stress_5_3.jsonl', 5, 3), ('stress_4_4.jsonl', 4, 4), ('holdouts_5_4.jsonl', 5, 4)):
    entries = [dict(x, key=least(x['rule'])) for x in map(json.loads, open(JULY + file))]
    tier(f'{file}, at most {v} vertices and {e} edges', e, entries)
