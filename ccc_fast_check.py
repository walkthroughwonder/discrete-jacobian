"""Checks for the fast engine ccc_fast.cpp (see CCC_CROSSOVER.md).

1. The engine reproduces every number published from the Python scripts
   (ccc_crossover_E6.jsonl, ccc_crossover_E7.jsonl), field by field.
2. Its canonical form equals the brute-force canon of ccc_crossover.py on
   random multigraphs with up to 9 edges, and is unchanged by relabeling on
   highly symmetric graphs where brute force is too slow.
3. Its number of states, split by vertex count, equals an independent count
   by Burnside's lemma that uses no graph code.
4. Its all-orders classification (doomed / contingent / immortal) and the
   mirror symmetry of the rule are re-derived for E <= 6 in plain Python on
   top of ccc_crossover.py.

Build first:  g++ -O2 -std=c++17 -o ccc_fast ccc_fast.cpp
Usage:        python3 ccc_fast_check.py [MAX_E]     (default 8; about 30 s)
Needs ccc_crossover.py and the two published .jsonl files in this folder.
"""
import json
import math
import os
import random
import subprocess
import sys
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ccc_crossover as cc  # noqa: E402

ENGINE = os.path.join(HERE, "ccc_fast")


def run_engine(args, stdin=None):
    return subprocess.run([ENGINE] + args, input=stdin, capture_output=True, text=True, check=True).stdout


# ------------------------------------------------ 1. published numbers
def check_published():
    new = {}
    for line in run_engine(["7"]).splitlines():
        r = json.loads(line)
        new[(r["E"], r["rule"])] = r
    fields = ["states", "bits_initial", "bits_after_cycle", "bits_forgotten_total", "attractors",
              "attractor_states", "periods", "dead_attractors", "share_ending_dead", "live_attractors",
              "largest_basin", "longest_transient_cycles", "share_ending_live"]
    rows = bad = 0
    for name in ("ccc_crossover_E6.jsonl", "ccc_crossover_E7.jsonl"):
        for line in open(os.path.join(HERE, name)):
            old = json.loads(line)
            rows += 1
            for f in fields:
                if old[f] != new[(old["E"], old["rule"])][f]:
                    bad += 1
                    print("  MISMATCH", old["E"], old["rule"], f)
    print(f"1. published rows: {rows} rows x {len(fields)} fields, mismatches: {bad}")
    return bad


# ------------------------------------------------ 2. canonical form
def class_perms(state):
    sig = {}
    for x, y in state:
        sig.setdefault(x, [0, 0, 0])
        sig.setdefault(y, [0, 0, 0])
        if x == y:
            sig[x][2] += 1
        else:
            sig[x][0] += 1
            sig[y][1] += 1
    p = 1
    for k in Counter(tuple(v) for v in sig.values()).values():
        p *= math.factorial(k)
    return p


def rand_state(E):
    style, nv, edges = random.random(), random.randint(1, 2 * E), []
    for _ in range(E):
        if style < 0.25 and edges and random.random() < 0.5:
            edges.append(random.choice(edges))
        elif style > 0.8 and random.random() < 0.6:
            a = random.randrange(nv)
            edges.append((a, a))
        else:
            edges.append((random.randrange(nv), random.randrange(nv)))
    return edges


def shuffled(edges):
    vs = list({v for e in edges for v in e})
    mp = dict(zip(vs, random.sample(range(22), len(vs))))
    out = [(mp[a], mp[b]) for a, b in edges]
    random.shuffle(out)
    return out


def engine_canon(batch):
    text = "\n".join(f"{len(e)} " + " ".join(f"{a} {b}" for a, b in e) for e in batch) + "\n"
    res = []
    for line in run_engine(["--canon"], text).strip().split("\n"):
        xs = list(map(int, line.split()))
        res.append(tuple((xs[i], xs[i + 1]) for i in range(0, len(xs), 2)))
    return res


def check_canon():
    random.seed(20261212)
    cases = []
    for E in range(1, 10):
        want, got, tries = (3000 if E <= 7 else 1500), 0, 0
        while got < want and tries < want * 40:
            tries += 1
            st = rand_state(E)
            if class_perms(st) <= 5000:
                cases.append(shuffled(st))
                got += 1
    bad = sum(cc.canon(cc.relabel(st)) != e for st, e in zip(cases, engine_canon(cases)))
    sym = []
    for k in range(2, 10):
        sym += [[(2 * i, 2 * i + 1) for i in range(k)], [(0, i + 1) for i in range(k)],
                [(i + 1, 0) for i in range(k)], [(i, (i + 1) % k) for i in range(k)], [(i, i) for i in range(k)]]
        if k <= 8:
            sym.append([(2 * i, 2 * i + 1) for i in range(k)] + [(20, 20)])
        if k <= 4:
            sym.append([(0, 1 + 2 * i) for i in range(k)] + [(1 + 2 * i, 2 + 2 * i) for i in range(k)])
    batch, owner = [], []
    for i, g in enumerate(sym):
        for _ in range(30):
            batch.append(shuffled(g))
            owner.append(i)
    forms = {}
    for i, e in zip(owner, engine_canon(batch)):
        forms.setdefault(i, set()).add(e)
    unstable = sum(len(s) != 1 for s in forms.values())
    print(f"2. canonical form: {len(cases)} random graphs vs brute force, mismatches: {bad}; "
          f"{len(sym)} symmetric graphs x 30 relabelings, not invariant: {unstable}")
    return bad + unstable


# ------------------------------------------------ 3. Burnside count
def partitions(n, largest=None):
    if largest is None:
        largest = n
    if n == 0:
        yield []
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest


def unlabeled(n, E):
    """Directed multigraphs with loops, E edges, on n unlabeled vertices (isolated vertices allowed)."""
    if n == 0:
        return 1 if E == 0 else 0
    total = Fraction(0)
    for lam in partitions(n):
        orbit = {}
        for idx, i in enumerate(lam):
            orbit[i] = orbit.get(i, 0) + i                   # ordered pairs inside one cycle
            for j in lam[idx + 1:]:
                L = i * j // math.gcd(i, j)
                orbit[L] = orbit.get(L, 0) + 2 * math.gcd(i, j)  # both orders of two cycles
        series = [1] + [0] * E
        for L, m in orbit.items():
            for _ in range(m if L <= E else 0):              # multiply by 1 / (1 - x^L)
                for d in range(L, E + 1):
                    series[d] += series[d - L]
        z = 1
        for i, m in Counter(lam).items():
            z *= i ** m * math.factorial(m)
        total += Fraction(series[E], z)
    assert total.denominator == 1
    return total.numerator


def check_counts(max_E):
    eng = {}
    for line in run_engine([str(max_E)]).splitlines():
        r = json.loads(line)
        eng[r["E"]] = {int(k): v for k, v in r["states_by_V"].items()}
    bad = 0
    for E in range(2, max_E + 1):
        vals = [unlabeled(n, E) for n in range(2 * E + 1)]
        byV = {V: vals[V] - vals[V - 1] for V in range(1, 2 * E + 1)}
        ok = byV == eng[E]
        bad += not ok
        print(f"   E={E}: {vals[2 * E]} states by Burnside, engine agrees for every vertex count: {ok}")
    print(f"3. state counts: mismatching sizes: {bad}")
    return bad


# ------------------------------------------------ 4. all update orders
def mirror(s):
    return cc.canon(cc.relabel(tuple((b, a) for a, b in s)))


def classify(E, rule):
    """0 doomed, 1 contingent, 2 immortal, on the graph of all moves."""
    states = cc.all_states(E)
    out = {}
    for s in states:
        succ = cc.successors(s)
        out[s] = sorted(succ) if succ else [cc.RESEEDS[rule](s)]
    frozen = {s for s in states if not cc.successors(s) and out[s] == [s]}
    back = {}
    for s, ts in out.items():
        for t in ts:
            back.setdefault(t, []).append(s)
    can_freeze, stack = set(frozen), list(frozen)
    while stack:
        for p in back.get(stack.pop(), []):
            if p not in can_freeze:
                can_freeze.add(p)
                stack.append(p)
    alive = {s: sum(t not in frozen for t in out[s]) for s in states if s not in frozen}
    gone = {s for s, k in alive.items() if k == 0}
    stack = list(gone)
    while stack:
        for p in back.get(stack.pop(), []):
            if p in frozen or p in gone:
                continue
            alive[p] -= 1
            if alive[p] == 0:
                gone.add(p)
                stack.append(p)
    return states, {s: 0 if (s in frozen or s in gone) else (1 if s in can_freeze else 2) for s in states}, len(frozen)


def check_all_orders():
    eng = {}
    for line in run_engine(["6", "2", "--multiway"]).splitlines():
        r = json.loads(line)
        if r.get("analysis") == "all update orders" and r["rule"] == "sink":
            eng[r["E"]] = (r["doomed"], r["contingent"], r["immortal"], r["frozen_states"])
    bad = 0
    for E in range(2, 7):
        states, sink, frozen = classify(E, "sink")
        _, source, _ = classify(E, "source")
        counts = tuple(sum(v == k for v in sink.values()) for k in range(3)) + (frozen,)
        succ_bad = sum(sorted(mirror(t) for t in cc.successors(s)) != sorted(cc.successors(mirror(s))) for s in states)
        cls_bad = sum(source[mirror(s)] != sink[s] for s in states)
        ok = counts == eng[E] and succ_bad == 0 and cls_bad == 0
        bad += not ok
        print(f"   E={E}: doomed / contingent / immortal / frozen = {counts}, engine agrees: {counts == eng[E]}; "
              f"mirror violations: {succ_bad + cls_bad}")
    print(f"4. all update orders: mismatching sizes: {bad}")
    return bad


if __name__ == "__main__":
    max_E = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    problems = check_published() + check_canon() + check_counts(max_E) + check_all_orders()
    print("ALL CHECKS PASSED" if problems == 0 else f"PROBLEMS: {problems}")
