# Writes ../lean/Sched/Places.lean: a decision tree that finds the place of a rule in the list from its key.  The key is the
# function `key` of ../lean/Sched/Key.lean; it does not depend on the names of the variables or on the order of the edges.
# The list is the one in ../lean/Sched/Table.lean: the 1466 rules of certs.json, then `sometimes`, then `always`.
import json, re
def code(L, R):
    w = [v for e in list(L) + list(R) for v in e]; n = 1
    for d in [len(L)] + [w.index(x) for x in w]: n = 8 * n + d
    return n
orders = lambda G: [G, G[::-1]] if len(G) == 2 else [G]
key = lambda L, R: min(code(l, r) for l in orders(L) for r in orders(R))
rules = [r for _, r, _, _, _ in json.load(open('certs.json'))['certs']]
lists = open('../lean/Sched/Lists.lean').read()
for name in ('sometimes', 'always'):
    part = lists[lists.index('def ' + name + ' '):].split('def ')[1]
    for l, r in re.findall(r'⟨\[(.*?)\], \[(.*?)\]⟩', part):
        rules.append([[tuple(map(int, e)) for e in re.findall(r'\((\d+),(\d+)\)', s)] for s in (l, r)])
keys = [key(L, R) for L, R in rules]; assert len(keys) == len(set(keys)) == 1501
pairs = sorted((k, i) for i, k in enumerate(keys))
def tree(p):
    if len(p) == 1: return f"(.leaf {p[0][1]})"
    m = len(p) // 2; return f"(.node {p[m][0]} {tree(p[:m])} {tree(p[m:])})"
def wrap(s, w=150):
    out = []; line = ""
    for tok in s.split(" "):
        if len(line) + 1 + len(tok) > w: out.append(line); line = tok
        else: line = (line + " " + tok) if line else tok
    out.append(line); return "\n  ".join(out)
parts = []
def split(p, d):
    if d == 0: parts.append(p); return f"tree{len(parts)-1:02d}"
    m = len(p) // 2; k = p[m][0]; a = split(p[:m], d - 1); b = split(p[m:], d - 1); return f"(.node {k} {a} {b})"
top = split(pairs, 4)
o = open('../lean/Sched/Places.lean', 'w')
o.write("""/-
  Sched/Places.lean -- data: a decision tree that finds the place of a rule in the list from its key.
  Written by code/gen_tree.py; checked in Sched/Distinct.lean.
-/
namespace Sched

inductive Tree where
  | leaf (n : Nat) : Tree
  | node (k : Nat) (l r : Tree) : Tree

def Tree.get : Tree → Nat → Nat
  | .leaf n, _ => n
  | .node k l r, x => bif Nat.blt x k then l.get x else r.get x

""")
for i, p in enumerate(parts): o.write(f"def tree{i:02d} : Tree :=\n  {wrap(tree(p))}\n")
o.write(f"\ndef places : Tree :=\n  {wrap(top)}\n\nend Sched\n"); o.close()
