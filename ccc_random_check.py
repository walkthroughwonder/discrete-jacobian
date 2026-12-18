#!/usr/bin/env python3
"""Checks for ccc_random.cpp (the crossover map under a random update order;
see "If the order is left to chance" in CCC_CROSSOVER.md).

Fresh runs of the program, E <= MAX_E:
1. Exact. For E <= 4 the probability of freezing is solved in exact rational
   arithmetic on top of ccc_crossover.py (its states, its canonical form, its
   restart rule; matches counted one by one) and compared with the program's
   value for every state.
2. Direct solve. For E = 5 and 6 the same exact coefficients go into one
   linear solve (numpy) instead of the program's iteration.
3. Simulation. Universes followed one random match at a time on labelled
   graphs (no states, no canonical forms, no chain) must have "at most k big
   bangs" as often as the chain says, for every k.
4. The fresh rows equal the published rows in ccc_random_results.jsonl.

Published rows, every E in the file (2 to 10):
5. The numbers of frozen, doomed, contingent and immortal states, and of
   states that can reach an immortal one, equal those of the all-orders
   analysis in ccc_fast_results.jsonl (another program, audited separately).
6. Mirror symmetry: the source rule gives the same probability as the sink
   rule on the mirrored state, for every state.
7. The lower and upper bounds on P(freeze) meet, and the shares collected by
   the closed classes add up to P(recur forever).
8. The published simulations (40 million universes each for E = 4 to 7,
   200 million each for E = 8, 9, 10) agree with the published chain.
9. The closed classes on three vertices are the ones ccc_clocks.py finds in
   the three-vertex sub-universe (ccc_clocks_results.jsonl).

Build first:  g++ -O3 -march=native -fopenmp -std=c++17 -o ccc_random ccc_random.cpp
Usage:        python3 ccc_random_check.py [MAX_E]     (default 8: about 20 seconds; 9: about 2 minutes;
                                                       10 needs 4.4 GB and about half an hour)
Needs ccc_crossover.py, ccc_fast_results.jsonl, ccc_random_results.jsonl and
ccc_clocks_results.jsonl in this folder, and numpy for check 2.
"""
import json
import math
import os
import struct
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ccc_crossover as M  # noqa: E402

ENGINE = os.path.join(HERE, "ccc_random")
MAX_E = int(sys.argv[1]) if len(sys.argv) > 1 else 8
EXACT_E, LINEAR_E = 4, 6
SIM_SAMPLES, SIM_CYCLES = 2000000, 60

fails = 0


def report(ok, text):
    global fails
    fails += not ok
    print(("ok    " if ok else "FAIL  ") + text, flush=True)


def load(path):
    chain, succ, mirror, classes, sims = {}, {}, {}, {}, []
    for line in open(path):
        r = json.loads(line)
        if "about" in r:
            continue
        if r.get("convention") == "uniform over matches":
            chain[r["E"]] = r
        elif r.get("convention") == "uniform over successor states":
            succ[r["E"]] = r
        elif r.get("analysis") == "mirror check":
            mirror[r["E"]] = r
        elif r.get("analysis") == "immortal closed classes":
            classes[r["E"]] = r
        elif r.get("analysis") == "simulation":
            sims.append(r)
    return chain, succ, mirror, classes, sims


# ---------------------------------------------------------------- exact side

def weighted_successors(state):
    """Canonical successor -> number of matches (loop occurrence, edge occurrence) that lead to it."""
    out = Counter()
    n = len(state)
    for i in range(n):
        a, a2 = state[i]
        if a != a2:
            continue
        for j in range(n):
            if j == i:
                continue
            b, c = state[j]
            if b == c or a in (b, c):
                continue
            out[M.canon(M.relabel([state[k] for k in range(n) if k not in (i, j)] + [(a, b), (c, a)]))] += 1
    return out


@lru_cache(maxsize=None)
def endings(state):
    """Exact distribution of the matchless state in which the aeon from `state` ends."""
    succ = weighted_successors(state)
    if not succ:
        return {state: Fraction(1)}
    total = sum(succ.values())
    out = {}
    for t, w in succ.items():
        for e, p in endings(t).items():
            out[e] = out.get(e, 0) + Fraction(w, total) * p
    return out


def setup(E):
    states = M.all_states(E)
    succ = {s: weighted_successors(s) for s in states}
    nxt = {s: (list(succ[s]) if succ[s] else [M.reseed_sink(s)]) for s in states}
    frozen = {s for s in states if not succ[s] and nxt[s] == [s]}
    rev = {s: [] for s in states}
    for s, ts in nxt.items():
        for t in ts:
            rev[t].append(s)
    can_freeze, stack = set(frozen), list(frozen)
    while stack:
        x = stack.pop()
        for p in rev[x]:
            if p not in can_freeze:
                can_freeze.add(p)
                stack.append(p)
    unknown = [s for s in states if not succ[s] and s not in frozen and s in can_freeze]
    return states, frozen, unknown


def program_values(dump, E, n):
    raw = open(os.path.join(dump, f"pfreeze_E{E}.bin"), "rb").read()
    assert len(raw) == 8 * n, (len(raw), n)
    return struct.unpack(f"<{n}d", raw)


def exact_solve(E):
    states, frozen, unknown = setup(E)
    idx = {s: k for k, s in enumerate(unknown)}
    n = len(unknown)
    # x_t = sum_e P(restart(t) ends in e) * x_e ;  x = 1 on frozen states, 0 where freezing is impossible
    A = [[Fraction(0)] * (n + 1) for _ in range(n)]
    for t in unknown:
        r = idx[t]
        A[r][r] += 1
        for e, p in endings(M.reseed_sink(t)).items():
            if e in frozen:
                A[r][n] += p
            elif e in idx:
                A[r][idx[e]] -= p
    for c in range(n):                      # Gauss-Jordan, exact
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        inv = 1 / A[c][c]
        A[c] = [v * inv for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [v - f * w for v, w in zip(A[r], A[c])]
    x = {t: A[idx[t]][n] for t in unknown}
    for s in frozen:
        x[s] = Fraction(1)
    return states, [sum(p * x.get(e, 0) for e, p in endings(s).items()) for s in states]


def linear_solve(E):
    import numpy as np
    states, frozen, unknown = setup(E)
    idx = {s: k for k, s in enumerate(unknown)}
    n = len(unknown)
    A = np.eye(n)
    b = np.zeros(n)
    for t in unknown:
        r = idx[t]
        for e, p in endings(M.reseed_sink(t)).items():
            if e in frozen:
                b[r] += float(p)
            elif e in idx:
                A[r, idx[e]] -= float(p)
    x = np.linalg.solve(A, b)
    val = {t: float(x[idx[t]]) for t in unknown}
    for s in frozen:
        val[s] = 1.0
    return states, [math.fsum(float(p) * val.get(e, 0.0) for e, p in endings(s).items()) for s in states], n


# ---------------------------------------------------------------- simulation side

def compare_simulation(r, chain_row):
    """Largest deviation of 'frozen after at most k big bangs' over all k, in standard errors,
    and the same for the universes still running at the end."""
    n, h = r["samples"], chain_row["h"]

    def H(k):
        return h[k] if k < len(h) else chain_row["p_freeze"]
    cum, worst, worst_k = 0, 0.0, 0
    for k, c in enumerate(r["big_bangs"]):
        cum += c
        p = H(k)
        z = (cum / n - p) / math.sqrt(max(p * (1 - p), 1e-12) / n)
        if abs(z) > abs(worst):
            worst, worst_k = z, k
    K = len(r["big_bangs"]) - 1
    expect = n * (1 - H(K))
    tail_z = (r["more"] - expect) / math.sqrt(expect) if expect > 25 else 0.0
    return worst, worst_k, K, expect, tail_z


def close(a, b, tol):
    return abs(a - b) <= tol


def same_row(new, old):
    """Fresh chain row against the published one."""
    bad = [k for k in ("states", "frozen_states", "doomed", "contingent", "immortal", "can_reach_immortal",
                       "contingent_p_recur_below_1e-9") if new[k] != old[k]]
    bad += [k for k in ("p_freeze", "p_recur_forever", "contingent_mean_p_freeze", "contingent_min_p_freeze") if not close(new[k], old[k], 1e-10)]
    if not close(new["mean_big_bangs_given_freeze"], old["mean_big_bangs_given_freeze"], 1e-7):
        bad.append("mean_big_bangs_given_freeze")
    if any(not close(a, b, 1e-10) for a, b in zip(new["h"], old["h"])):
        bad.append("h")
    if new["contingent_p_freeze_hist"]["counts"] != old["contingent_p_freeze_hist"]["counts"]:
        bad.append("contingent_p_freeze_hist")
    if set(new["by_V"]) != set(old["by_V"]) or any(new["by_V"][v][0] != old["by_V"][v][0] or not close(new["by_V"][v][1], old["by_V"][v][1], 1e-10)
                                                   for v in new["by_V"]):
        bad.append("by_V")
    return bad


def main():
    if not os.path.exists(ENGINE):
        sys.exit("build the program first:  g++ -O3 -march=native -fopenmp -std=c++17 -o ccc_random ccc_random.cpp")
    pub_chain, pub_succ, pub_mirror, pub_classes, pub_sims = load(os.path.join(HERE, "ccc_random_results.jsonl"))

    print(f"Fresh run, E = 2..{MAX_E}")
    with tempfile.TemporaryDirectory() as tmp:
        rows = os.path.join(tmp, "rows.jsonl")
        with open(rows, "w") as f:
            subprocess.run([ENGINE, str(MAX_E), "--source-check", "--dump", tmp, "--dump-max-e", str(LINEAR_E)],
                           stdout=f, stderr=subprocess.DEVNULL, check=True)
        chain, succ, mirror, classes, _ = load(rows)

        # 1 and 2
        for E in sorted(chain):
            if E <= EXACT_E:
                states, fx = exact_solve(E)
                prog = program_values(tmp, E, len(states))
                worst = max(abs(float(a) - b) for a, b in zip(fx, prog))
                mean = sum(fx) / len(fx)
                report(worst < 1e-11 and abs(float(mean) - chain[E]["p_freeze"]) < 1e-12,
                       f"1. E = {E}: exact rational solve on {len(states)} states; P(freeze) = {mean.numerator}/{mean.denominator} "
                       f"= {float(mean):.12f}; largest difference from the program {worst:.1e}")
            elif E <= LINEAR_E:
                states, fl, n = linear_solve(E)
                prog = program_values(tmp, E, len(states))
                worst = max(abs(a - b) for a, b in zip(fl, prog))
                mean = math.fsum(fl) / len(fl)
                report(worst < 1e-9 and abs(mean - chain[E]["p_freeze"]) < 1e-10,
                       f"2. E = {E}: one linear solve with {n} unknowns from exact coefficients; P(freeze) = {mean:.12f}; "
                       f"largest difference from the program {worst:.1e}")

        # 3
        for E in range(4, MAX_E + 1):
            out = subprocess.run([ENGINE, "--simulate", str(E), str(SIM_SAMPLES), "--cycles", str(SIM_CYCLES), "--seed", str(100 + E)],
                                 capture_output=True, text=True, check=True).stdout
            r = json.loads(out.strip().splitlines()[-1])
            worst, worst_k, K, expect, tail_z = compare_simulation(r, chain[E])
            report(abs(worst) < 4.5 and abs(tail_z) < 4.5,
                   f"3. E = {E}: {r['samples']} simulated universes; largest deviation of 'frozen after at most k big bangs' over k = 0..{K}: "
                   f"{worst:+.2f} standard errors (k = {worst_k}); still running after {K}: {r['more']}, chain expects {expect:.1f}")

        # 4
        for E in sorted(chain):
            bad = same_row(chain[E], pub_chain[E]) + ["other convention: " + k for k in same_row(succ[E], pub_succ[E])]
            a, b = classes[E], pub_classes[E]
            if [(c["size"], c["vertices"], c["states"]) for c in a.get("classes", [])] != [(c["size"], c["vertices"], c["states"]) for c in b.get("classes", [])]:
                bad.append("closed classes")
            if any(not close(x["share_of_all_universes"], y["share_of_all_universes"], 1e-10) for x, y in zip(a.get("classes", []), b.get("classes", []))):
                bad.append("class shares")
            report(not bad, f"4. E = {E}: fresh rows equal the published rows" + ("" if not bad else " EXCEPT " + ", ".join(bad)))

    print("\nPublished rows, E = %d..%d" % (min(pub_chain), max(pub_chain)))
    # 5
    fast = {}
    for line in open(os.path.join(HERE, "ccc_fast_results.jsonl")):
        r = json.loads(line)
        if r.get("analysis") == "all update orders":
            fast[r["E"]] = r
    keys = ("states", "frozen_states", "doomed", "contingent", "immortal", "can_reach_immortal")
    bad = [(E, k) for E in sorted(pub_chain) for k in keys for row in (pub_chain[E], pub_succ[E]) if row[k] != fast[E][k]]
    bad += [(E, "sum") for E in pub_chain if pub_chain[E]["doomed"] + pub_chain[E]["contingent"] + pub_chain[E]["immortal"] != pub_chain[E]["states"]]
    report(not bad, f"5. state classes equal the all-orders analysis of ccc_fast.cpp for E = {min(pub_chain)}..{max(pub_chain)} "
                    f"({len(keys)} counts per E, both conventions)" + ("" if not bad else f": MISMATCH {bad}"))
    # 6
    worst = max(pub_mirror[E]["largest_difference_f_source_of_mirror_vs_f_sink"] for E in pub_mirror)
    worst_p = max(abs(pub_mirror[E]["p_freeze_source"] - pub_chain[E]["p_freeze_lower"]) for E in pub_mirror)
    report(sorted(pub_mirror) == sorted(pub_chain) and worst < 1e-12 and worst_p < 1e-11,
           f"6. mirror symmetry: largest |f_source(mirror s) - f_sink(s)| over all states of all E: {worst:.1e}")
    # 7
    gap = max(r["p_freeze_upper"] - r["p_freeze_lower"] for r in list(pub_chain.values()) + list(pub_succ.values()))
    gap_state = max(r["gap_max"] for r in list(pub_chain.values()) + list(pub_succ.values()))
    share = 0.0
    for E in pub_chain:
        cl = pub_classes[E].get("classes", [])
        total = sum(c["share_of_all_universes"] for c in cl)
        share = max(share, abs(total - pub_chain[E]["p_recur_forever"]))
        if (pub_chain[E]["immortal"] == 0) != (len(cl) == 0) or (pub_chain[E]["immortal"] == 0) != (pub_chain[E]["p_recur_forever"] == 0):
            share = 1.0
    report(gap < 1e-11 and gap_state < 1e-9 and share < 1e-10,
           f"7. bounds on P(freeze) meet (largest gap of the mean {gap:.1e}, of a single state {gap_state:.1e}); "
           f"class shares add up to P(recur forever) within {share:.1e}")
    # 8
    for r in pub_sims:
        worst, worst_k, K, expect, tail_z = compare_simulation(r, pub_chain[r["E"]])
        report(abs(worst) < 4.5 and abs(tail_z) < 4.5,
               f"8. E = {r['E']}: {r['samples']} simulated universes; largest deviation over k = 0..{K}: {worst:+.2f} standard errors (k = {worst_k}); "
               f"still running after {K}: {r['more']}, chain expects {expect:.1f} ({tail_z:+.2f} standard errors)")
    # 9
    clocks = {}
    for line in open(os.path.join(HERE, "ccc_clocks_results.jsonl")):
        r = json.loads(line)
        if "E" in r:
            clocks[r["E"]] = r
    bad, other = [], []
    for E in sorted(pub_classes):
        cl = pub_classes[E].get("classes", [])
        three = sorted(c["size"] for c in cl if c["vertices"] == [3, 3])
        other += [(E, c["size"], c["vertices"][0]) for c in cl if c["vertices"] != [3, 3]]
        if three != sorted(c["size"] for c in clocks[E]["closed_classes"]) or not clocks[E]["classes_are_exactly_the_predicted_clocks"]:
            bad.append(E)
    report(not bad, f"9. closed classes on three vertices equal the doubling clocks of ccc_clocks.py for E = {min(pub_classes)}..{max(pub_classes)}"
                    + ("" if not bad else f": MISMATCH at E = {bad}") + f"; classes on more vertices (E, states, vertices): {other}")

    print("\nALL CHECKS PASSED" if fails == 0 else f"\n{fails} CHECK(S) FAILED")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
