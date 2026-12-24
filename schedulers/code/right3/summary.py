# The numbers about rules with three edges on the right that the paper quotes (Sects. 6 and 9).
import re
line = re.compile(r'(.*)\| L (\d) R (\d) forgets (\d) local (\d) first (\d)')
def read(name): return {m[1].strip(): tuple(map(int, m.groups()[1:])) for m in map(line.match, open(name)) if m}
six, seven = read('size6.txt'), read('size7.txt')
left6 = {r for r, x in six.items() if x[4] == 0}; assert left6 == set(seven)
left = {r for r, x in seven.items() if x[4] == 0}
for l in (1, 2):
    R = [r for r in six if six[r][0] == l]
    print(f"{l} -> 3: {len(R)} rules, {sum(r in left6 for r in R)} without a certificate up to six edges, {sum(r in left for r in R)} up to seven")
print("rules that forget a vertex:", sum(x[2] for x in six.values()), "  largest first failing size among them:", max(x[4] for x in six.values() if x[2]), "  without a certificate:", sum(six[r][2] for r in left))
print("not locally invertible and without a certificate:", sorted(r for r in left if not seven[r][3]))
def connected(r):
    E = r.split('->')[0].split(); seen = set(E[0])
    for _ in E:
        for e in E:
            if set(e) & seen: seen |= set(e)
    return seen == set(''.join(E))
print("... with a connected left-hand side:", [r for r in left if not seven[r][3] and connected(r)])
