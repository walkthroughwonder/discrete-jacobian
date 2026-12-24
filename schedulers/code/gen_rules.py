# Lists all rules L -> R with one or two edges on each side, up to the names of the variables, and writes them to
# rules_python.json (pairs of edge lists) and rules.txt (for the C++ programs: number of old variables, number of all
# variables, |L|, |R|, then the edges).  Variables are numbered with the old ones first; each rule is stored in its
# lexicographically least form.
import json
from itertools import permutations, combinations_with_replacement as multisets

def least(L, R):
    old = sorted({v for e in L for v in e}); new = sorted({v for e in R for v in e} - set(old)); best = None
    for p in permutations(range(len(old))):
        for q in permutations(range(len(old), len(old) + len(new))):
            m = dict(zip(old, p)); m.update(zip(new, q))
            c = (sorted((m[a], m[b]) for a, b in L), sorted((m[a], m[b]) for a, b in R))
            if best is None or c < best: best = c
    return best

found = set()
for l in (1, 2):
    left = {tuple(least(L, [])[0]) for L in multisets([(a, b) for a in range(2 * l) for b in range(2 * l)], l)}
    for L in left:                                              # one representative of each left-hand side
        k = len({v for e in L for v in e})                      # its variables are 0, ..., k-1
        for r in (1, 2):
            n = k + 2 * r                                       # at most 2r created variables
            for R in multisets([(a, b) for a in range(n) for b in range(n)], r):
                x, y = least(L, R); found.add((len(x), tuple(x), len(y), tuple(y)))
rules = [[[list(e) for e in x], [list(e) for e in y]] for _, x, _, y in sorted(found)]
print(len(rules), "rules")
json.dump(rules, open('rules_python.json', 'w'))
with open('rules.txt', 'w') as f:
    for L, R in rules:
        old = {v for e in L for v in e}; every = old | {v for e in R for v in e}
        f.write(' '.join(map(str, [len(old), len(every), len(L), len(R)] + [v for e in L + R for v in e])) + '\n')
