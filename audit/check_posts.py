#!/usr/bin/env python3
"""Audit of the numbers in Community posts 1 to 3 (E <= 7), from the Python
reference (post 1) and the independent auditor's rows (posts 2 and 3).

Usage: python3 check_posts.py REPO_DIR AUDIT_ROWS_JSONL [AUDIT_ROWS_JSONL ...]
"""
import json, math, sys
from collections import Counter
from functools import lru_cache
if len(sys.argv) < 3:
    sys.exit("usage: python3 check_posts.py REPO_DIR AUDIT_ROWS_JSONL [AUDIT_ROWS_JSONL ...]   (rows for E = 2..7 with --live)")
sys.path.insert(0, sys.argv[1])
import ccc_crossover as M

fails = 0
def report(ok, text):
    global fails
    fails += not ok
    print(("ok    " if ok else "CHECK ") + text, flush=True)

aud = {}
for fn in sys.argv[2:]:
    for l in open(fn):
        r = json.loads(l)
        aud[(r["E"], r.get("rule"), r.get("policy") or r.get("analysis"))] = r

def nverts(s): return len({v for e in s for v in e})
def H(counter):
    tot = sum(counter.values())
    return -sum(c / tot * math.log2(c / tot) for c in counter.values())
@lru_cache(maxsize=None)
def endings(state):
    nxt = M.successors(state)
    if not nxt: return frozenset([state])
    out = set()
    for t in nxt: out |= endings(t)
    return frozenset(out)

print("=== Post 1 (original post, one aeon, min-successor policy)")
claimed_loopfree = {3: (15, 28), 4: (126, 166), 5: (914, 1036), 6: (6473, 6849)}
claimed_peak = {3: (4, 6, 4, 2, 0.667), 4: (4, 63, 30, 6, 1.276), 5: (4, 337, 100, 10, 2.044), 6: (4, 1432, 304, 17, 2.669)}
claimed_free_v3 = {3: 0.46, 4: 1.20, 5: 1.59, 6: 1.90}
peaks = {}
for E in range(3, 7):
    states = M.all_states(E)
    looped = [s for s in states if M.loops(s) > 0]
    free = sum(1 for s in looped if M.loops(M.aeon(s)) == 0)
    report((free, len(looped)) == claimed_loopfree[E], f"E = {E}: {free} of {len(looped)} states with a loop end loop-free ({100*free/len(looped):.1f}%); post says {claimed_loopfree[E][0]} / {claimed_loopfree[E][1]}")
    best = None; v2 = None
    for V in sorted({nverts(s) for s in looped}):
        sec = [s for s in looped if nverts(s) == V]
        T = Counter(M.aeon(s) for s in sec)
        lost = math.log2(len(sec)) - H(T)
        if V == 2: v2 = lost
        if best is None or lost > best[4] + 1e-12: best = (V, len(sec), len(T), max(T.values()), lost)
    peaks[E] = best
    c = claimed_peak[E]
    report(best[:4] == c[:4] and round(best[4], 3) == c[4], f"E = {E}: peak sector V = {best[0]}: {best[1]} states with a loop, {best[2]} terminal states, largest fiber {best[3]}, {best[4]:.3f} bits lost; post says {c}")
    report(v2 is not None and abs(v2) < 1e-12, f"E = {E}: the V = 2 sector loses {v2:.3g} bits (post: exactly zero)")
    sec = [s for s in looped if nverts(s) == 3 and len(endings(s)) == 1]
    T = Counter(next(iter(endings(s))) for s in sec)
    lost = math.log2(len(sec)) - H(T)
    report(round(lost, 2) == claimed_free_v3[E], f"E = {E}: policy-free variant, V = 3: {lost:.3f} bits over {len(sec)} order-independent states; post says {claimed_free_v3[E]}")
E2 = M.all_states(2)
v2 = [s for s in E2 if M.loops(s) > 0 and nverts(s) == 2]
print(f"      (E = 2, V = 2: {len(v2)} states with a loop, {len(set(M.aeon(s) for s in v2))} terminal states)")
ys = [peaks[E][4] for E in range(3, 7)]
slope = sum((x - 4.5) * (y - sum(ys) / 4) for x, y in zip(range(3, 7), ys)) / 5
print(f"      growth per added edge: end to end {(ys[3]-ys[0])/3:.3f}, least-squares slope {slope:.3f} bits (post: 'roughly 0.65')")
s65 = [s for s in M.all_states(6) if nverts(s) == 5]
dep = sum(1 for s in s65 if len(endings(s)) > 1)
report((dep, len(s65)) == (1929, 3353), f"E = 6, V = 5: {dep} of {len(s65)} states have order-dependent endpoints; post says 1929 of 3353")

print("\n=== Post 2 (crossover map, E <= 6)")
for E in range(3, 7):
    for rule in ("sink", "source"):
        Hs = [round(h, 3) for h in aud[(E, rule, "min")]["H"]]
        loss = [round(Hs[i] - Hs[i + 1], 3) for i in range(len(Hs) - 1)]
        mono = all(loss[i] >= loss[i + 1] for i in range(len(loss) - 1))
        first_most = all(loss[0] > x for x in loss[1:])
        print(f"      E = {E} {rule}: bits lost per cycle {loss}  first is largest: {first_most}; each later one smaller than the one before: {mono}")
a6 = aud[(6, "sink", "min")]; b6 = aud[(6, "source", "min")]
report(a6["dead_attractors"] == 398 and b6["dead_attractors"] == 398 and a6["dead_with_loops"] == 46 and b6["dead_with_loops"] == 46,
       f"E = 6: {a6['dead_attractors']} frozen attractors under both rules, {a6['dead_attractors'] - a6['dead_with_loops']} loop-free + {a6['dead_with_loops']} with stranded loops; post says 398 = 352 + 46, 'of roughly 410' (actual totals {a6['attractors']} / {b6['attractors']})")
pa = sorted(Counter(x["period"] for x in a6["live"]).items()); pb = sorted(Counter(x["period"] for x in b6["live"]).items())
report(a6["live_attractors"] == 11 and b6["live_attractors"] == 16, f"E = 6: live attractors {a6['live_attractors']} (sink) and {b6['live_attractors']} (source); periods sink {pa}, source {pb}; post says 11 and 16, periods 1, 2, 3 and one of period 7 under source")
for E in range(3, 7):
    a = aud[(E, "sink", "min")]; b = aud[(E, "source", "min")]
    print(f"      E = {E}: frozen share sink {100*a['dead_basin']/a['states']:.2f}%, source {100*b['dead_basin']/b['states']:.2f}%; settle within {a['longest_transient_cycles']} / {b['longest_transient_cycles']} cycles")

print("\n=== Post 3 (E = 7)")
for E in (5, 6, 7):
    b = aud[(E, "source", "min")]
    print(f"      E = {E}: source recurring share {100*b['live_basin']/b['states']:.2f}% ; longest transient {b['longest_transient_cycles']}")
b7 = aud[(7, "source", "min")]; a7 = aud[(7, "sink", "min")]
dense = sum(v for k, v in b7["states_by_V"].items() if int(k) <= 7)
report(dense == 63419, f"E = 7: {dense} of {b7['states']} states have V <= 7; post says 63,419 of 74,527")
for E in (6, 7):
    b = aud[(E, "source", "min")]
    print(f"      E = {E} source, share ending live by V: " + ", ".join(f"V={k}: {100*b['live_by_V'][k]/b['states_by_V'][k]:.1f}%" for k in sorted(b["states_by_V"], key=int)))
mx = max(a7["live_by_V"][k] / a7["states_by_V"][k] for k in a7["states_by_V"])
report(mx <= 0.03, f"E = 7 sink: largest live share at any vertex count is {100*mx:.2f}%; post says none exceeds 3%")
tot = 0; splices = set(); fixedV = True; permax = 0
for E in range(2, 8):
    for rule in ("sink", "source"):
        for x in aud[(E, rule, "min")]["live"]:
            tot += 1; splices |= set(x["splices"]); fixedV &= len(set(x["V"])) == 1; permax = max(permax, x["period"])
report(tot == 92 and fixedV and min(splices) == 1 and max(splices) == 4, f"E <= 7: {tot} live attractors, vertex count fixed on every orbit: {fixedV}, splices per aeon from {min(splices)} to {max(splices)}, longest period {permax}; post says 92, fixed, one to four")
print("\nposts 1 to 3: every checked number agrees" if fails == 0 else f"\n{fails} item(s) to look at")
