#!/usr/bin/env python3
"""Audit of every number in CCC_CROSSOVER.md and in Community post 4.

Each printed number is compared with a value recomputed from the INDEPENDENT
auditor's rows (audit.cpp). Where the auditor has no row yet, the committed
engine row is used and the line is marked [engine].

Usage: python3 check_note.py NOTE_MD POST4_MD REPO_DIR AUDIT_ROWS_JSONL [...]
"""
import json
import re
import sys

NOTE, POST, REPO = sys.argv[1], sys.argv[2], sys.argv[3]
aud, eng = {}, {}
for fn in sys.argv[4:]:
    for line in open(fn):
        r = json.loads(line)
        aud[(r["E"], r.get("rule"), r.get("policy") or r.get("analysis"))] = r
for line in open(REPO + "/ccc_fast_results.jsonl"):
    r = json.loads(line)
    if "E" in r:
        eng[(r["E"], r.get("rule"), r.get("policy") or r.get("analysis"))] = r

note = open(NOTE).read()
post = open(POST).read()
problems, checked, from_engine = [], 0, 0


def flag(text):
    problems.append(text)
    print("CHECK " + text, flush=True)


def ok(text):
    print("ok    " + text, flush=True)


class Row:
    """Uniform view of a policy row, from the auditor (exact) or the engine (rounded)."""

    def __init__(self, E, rule, pol):
        global from_engine
        k = (E, rule, pol)
        self.src = "auditor"
        if k in aud:
            r = aud[k]
            self.N = r["states"]
            self.H = r["H"]
            self.att = r["attractors"]
            self.dead = r["dead_basin"] / self.N
            self.live = r["live_basin"] / self.N
            self.live_n = r["live_basin"]
            self.trans = r["longest_transient_cycles"]
            self.live_att = r["live_attractors"]
            self.dead_att = r["dead_attractors"]
            self.dead_loops = r["dead_with_loops"]
            self.largest = r["largest_basin"]
            self.live_by_V = {int(a): b for a, b in r["live_by_V"].items()}
            self.states_by_V = {int(a): b for a, b in r["states_by_V"].items()}
            self.live_list = r.get("live")
        else:
            r = eng[k]
            self.src = "engine"
            from_engine += 1
            self.N = r["states"]
            self.H = [r["bits_initial"]] + r["bits_after_cycle"]
            self.att = r["attractors"]
            self.live_n = r["states_ending_live"]
            self.live = self.live_n / self.N
            self.dead = 1 - self.live
            self.trans = r["longest_transient_cycles"]
            self.live_att = r["live_attractors"]
            self.dead_att = r["dead_attractors"]
            self.dead_loops = r["dead_with_loops"]
            self.largest = r["largest_basin"]
            self.live_by_V = {int(a): b for a, b in r["live_by_V"].items()}
            self.states_by_V = {int(a): b for a, b in r.get("states_by_V", {}).items()}
            self.live_list = None


def allrow(E):
    k = (E, "sink", "all update orders")
    return (aud[k], "auditor") if k in aud else (eng[k], "engine")


def tables(text):
    """All Markdown tables as lists of rows of cell strings."""
    out, cur = [], []
    for line in text.splitlines():
        if line.strip().startswith("|"):
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if set("".join(cells)) <= set("-: "):
                continue
            cur.append(cells)
        elif cur:
            out.append(cur)
            cur = []
    if cur:
        out.append(cur)
    return out


def close(printed, exact, decimals):
    """printed (a string like '5.35' or '99.6%') is the correct rounding of exact."""
    p = float(printed.rstrip("%"))
    return abs(p - exact) <= 0.5 * 10 ** (-decimals) + 1e-9


def decimals_of(s):
    s = s.rstrip("%")
    return len(s.split(".")[1]) if "." in s else 0


def check_pair(label, cell, exact_sink, exact_source, src):
    """A cell is 'x / y' (sink / source) or a single value when both agree."""
    global checked
    parts = [c.strip() for c in cell.split("/")]
    vals = [exact_sink, exact_source]
    if len(parts) == 1:
        parts = parts * 2
    for p, v, rule in zip(parts, vals, ("sink", "source")):
        checked += 1
        if not close(p, v, decimals_of(p)):
            flag(f"{label} ({rule}): note prints {p}, recomputed {v:.6g} [{src}]")


# The section "If the order is left to chance" was added to the note after
# this audit. Its numbers are checked by ccc_random_check.py and its tables
# are skipped here, so that the table numbers below stay the audited ones.
nt = tables(re.sub(r"\n## If the order is left to chance\n.*?(?=\n## )", "\n", note, flags=re.S))

# ---- table 1: min-successor order
print("=== note, table 1 (min-successor order)")
for cells in nt[0][1:]:
    E = int(cells[0])
    a, b = Row(E, "sink", "min"), Row(E, "source", "min")
    src = a.src
    lab = f"T1 E = {E}"
    checked += 1
    if int(cells[1]) != a.N:
        flag(f"{lab}: states {cells[1]} vs {a.N}")
    check_pair(lab + " bits at start", cells[2], a.H[0], b.H[0], src)
    check_pair(lab + " forgotten by 1st big bang", cells[3], a.H[0] - a.H[1], b.H[0] - b.H[1], src)
    check_pair(lab + " forgotten in total", cells[4], a.H[0] - a.H[-1], b.H[0] - b.H[-1], src)
    check_pair(lab + " cycles until settled", cells[5], a.trans, b.trans, src)
    check_pair(lab + " attractors", cells[6], a.att, b.att, src)
    check_pair(lab + " frozen share", cells[7], 100 * a.dead, 100 * b.dead, src)
    print(f"      E = {E} [{src}]: first {a.H[0]-a.H[1]:.3f} / {b.H[0]-b.H[1]:.3f}, total {a.H[0]-a.H[-1]:.3f} / {b.H[0]-b.H[-1]:.3f}, "
          f"cycles {a.trans} / {b.trans}, attractors {a.att} / {b.att}, frozen {100*a.dead:.3f}% / {100*b.dead:.3f}%")

# ---- table 2: three orders
print("=== note, table 2 (three update orders)")
t2 = nt[1][1:]
for cells, pol in zip(t2, ("min", "mirror-min", "max")):
    groups = re.findall(r"([\d.]+%) / ([\d.]+%)", cells[1])
    for (ps, pb), E in zip(groups, (7, 8, 9)):
        if pol == "mirror-min" and (E, "sink", pol) not in aud:
            continue
        a, b = Row(E, "sink", pol), Row(E, "source", pol)
        for p, v, rule in ((ps, 100 * a.live, "sink"), (pb, 100 * b.live, "source")):
            checked += 1
            if not close(p, v, decimals_of(p)):
                flag(f"T2 {pol} E = {E} {rule}: note prints {p}, recomputed {v:.4f}% [{a.src}]")
        print(f"      {pol} E = {E} [{a.src}]: recurring {100*a.live:.4f}% / {100*b.live:.4f}%  (note: {ps} / {pb})")

# ---- table 3: all orders
print("=== note, table 3 (every update order)")
for cells in nt[2][1:]:
    E = int(cells[0])
    r, src = allrow(E)
    N = r["states"]
    lab = f"T3 E = {E}"
    checked += 6
    if int(cells[1]) != N:
        flag(f"{lab}: states")
    if int(cells[2]) != r["frozen_states"]:
        flag(f"{lab}: frozen states {cells[2]} vs {r['frozen_states']}")
    if not close(cells[3], 100 * r["doomed"] / N, decimals_of(cells[3])):
        flag(f"{lab}: doomed {cells[3]} vs {100*r['doomed']/N:.3f}%")
    if not close(cells[4], 100 * r["contingent"] / N, decimals_of(cells[4])):
        flag(f"{lab}: contingent {cells[4]} vs {100*r['contingent']/N:.3f}%")
    imm = cells[5]
    m = re.search(r"(\d+) states", imm)
    if imm == "none":
        good = r["immortal"] == 0
    elif m and "%" not in imm:
        good = int(m.group(1)) == r["immortal"]
    else:
        good = close(imm.split()[0], 100 * r["immortal"] / N, decimals_of(imm.split()[0])) and (not m or int(m.group(1)) == r["immortal"])
    if not good:
        flag(f"{lab}: immortal '{imm}' vs {r['immortal']} ({100*r['immortal']/N:.3f}%)")
    cri = r["can_reach_immortal"] - r["immortal"]      # contingent states that can reach an immortal one
    last = cells[6]
    m = re.match(r"(\d+) of (\d+)", last)
    if last == "all":
        good = cri == r["contingent"] and r["contingent"] > 0
    elif last == "none":
        good = cri == 0
    elif last.startswith("(none contingent"):
        good = r["contingent"] == 0
    else:
        good = bool(m) and int(m.group(1)) == cri and int(m.group(2)) == r["contingent"]
    if not good:
        flag(f"{lab}: last column '{last}' vs {cri} of {r['contingent']}")
    print(f"      E = {E} [{src}]: frozen {r['frozen_states']}, doomed {r['doomed']} ({100*r['doomed']/N:.2f}%), contingent {r['contingent']} "
          f"({100*r['contingent']/N:.2f}%), immortal {r['immortal']}, contingent reaching immortal {cri}")

# ---- table 4: live share by V - E (min order, source)
print("=== note, table 4 (recurring share by vertex count, min order, source)")
for cells in nt[3][1:]:
    E = int(cells[0])
    b = Row(E, "source", "min")
    for off, cell in zip(range(-2, 5), cells[1:]):
        V = E + off
        v = 100 * b.live_by_V[V] / b.states_by_V[V]
        checked += 1
        if not close(cell, v, decimals_of(cell)):
            flag(f"T4 E = {E} V = E{off:+d}: note prints {cell}, recomputed {v:.3f}% [{b.src}]")
    lt = sum(x for V, x in b.live_by_V.items() if V < E) / sum(x for V, x in b.states_by_V.items() if V < E)
    gt = sum(x for V, x in b.live_by_V.items() if V > E) / sum(x for V, x in b.states_by_V.items() if V > E)
    dense = sum(x for V, x in b.states_by_V.items() if V < E) / b.N
    print(f"      E = {E} [{b.src}]: V < E recur {100*lt:.2f}%, V > E recur {100*gt:.2f}%, overall {100*b.live:.2f}%, share of states with V < E {100*dense:.2f}%")

# ---- prose numbers
print("=== note, numbers in the text")


def prose(label, printed, value, tol, must_contain=None):
    global checked
    checked += 1
    if must_contain and must_contain not in note:
        flag(f"{label}: the text '{must_contain}' is not in the note (audit script out of date?)")
    if abs(printed - value) > tol + 1e-9:
        flag(f"{label}: note says {printed}, recomputed {value:.6g}")
    else:
        ok(f"{label}: note {printed}, recomputed {value:.6g}")


rows_min = {(E, rule): Row(E, rule, "min") for E in range(3, 11) for rule in ("sink", "source")}
a10, b10 = rows_min[(10, "sink")], rows_min[(10, "source")]
prose("first big bang at E = 10, sink", 6.3, a10.H[0] - a10.H[1], 0.05, "6.3 to 8.0 bits at E = 10")
prose("first big bang at E = 10, source", 8.0, b10.H[0] - b10.H[1], 0.05)
later = max(r.H[i] - r.H[i + 1] for r in rows_min.values() for i in range(1, len(r.H) - 1))
first_is_max = all(r.H[0] - r.H[1] > max([r.H[i] - r.H[i + 1] for i in range(1, len(r.H) - 1)] or [0]) for r in rows_min.values())
checked += 2
(ok if later <= 2.5 else flag)(f"largest loss at any later big bang, E = 3..10: {later:.3f} bits (note: none more than 2.5)")
(ok if first_is_max else flag)(f"the first big bang erases the most for every E = 3..10 and both columns: {first_is_max}")
prose("longest settling time, E <= 10", 32, max(r.trans for r in rows_min.values()), 0, "within 32 cycles")
prose("bits surviving at E = 10, sink", 16.3, a10.H[-1], 0.05, "16.3 or 9.6 bits out of 24.9")
prose("bits surviving at E = 10, source", 9.6, b10.H[-1], 0.05)
prose("bits at start, E = 10", 24.9, a10.H[0], 0.05)
r10, src10 = allrow(10)
prose("frozen states at E = 10", 541049, r10["frozen_states"], 0, "541,049")
prose("frozen share of all states at E = 10 (%)", 1.7, 100 * r10["frozen_states"] / r10["states"], 0.05, "1.7% of all states")
prose("frozen with stranded loops at E = 10", 613, a10.dead_loops, 0, "613 with loops stranded")
prose("frozen without loops at E = 10", 540436, a10.dead_att - a10.dead_loops, 0, "540,436")
checked += 1
(ok if a10.dead_att == b10.dead_att == r10["frozen_states"] else flag)(f"dead attractors equal frozen states for both rules at E = 10: {a10.dead_att} / {b10.dead_att} / {r10['frozen_states']}")
live_total = sum(Row(E, rule, "min").live_att for E in range(2, 11) for rule in ("sink", "source"))
prose("live attractors for E <= 10, both columns", 767, live_total, 0, "767 live")
lists = [(E, rule, rows_min[(E, rule)].live_list) for E in range(3, 11) for rule in ("sink", "source")]
if all(x[2] is not None for x in lists):
    per = [t["period"] for _, _, L in lists for t in L]
    spl = [s for _, _, L in lists for t in L for s in t["splices"]]
    fixed = all(len(set(t["V"])) == 1 for _, _, L in lists for t in L)
    big = max(((t["basin"], E, rule, t["period"], t["V"][0]) for E, rule, L in lists for t in L))
    checked += 5
    (ok if (min(per), max(per)) == (1, 10) else flag)(f"live attractor periods run from {min(per)} to {max(per)} (note: 1 to 10)")
    (ok if (min(spl), max(spl)) == (1, 8) else flag)(f"splices per aeon on live orbits: {min(spl)} to {max(spl)} (note: one to eight)")
    (ok if fixed else flag)(f"vertex count constant on every live orbit: {fixed}")
    (ok if big == (989142, 10, "source", 4, 9) else flag)(f"largest live basin: {big[0]} states at E = {big[1]}, {big[2]}, period {big[3]}, {big[4]} vertices (note: 989,142, E = 10, source, period 4, 9 vertices)")
    zero_splice = sum(1 for _, _, L in lists for t in L if 0 in t["splices"])
    (ok if True else flag)(f"      (live orbits containing an aeon with no splice at all: {zero_splice})")
else:
    print("      live attractor details for E = 10 not available yet")
prose("sink frozen share at E = 10 (%)", 99.93, 100 * a10.dead, 0.005, "99.93% at E = 10")
prose("source recurring share at E = 10 (%), 'a tenth'", 10.0, 100 * b10.live, 0.5)
fr = []
for pol in ("min", "max"):
    for rule in ("sink", "source"):
        r = Row(9, rule, pol)
        fr.append((100 * (r.H[0] - r.H[-1]) / r.H[0], r.trans, pol, rule))
prose("smallest forgotten share at E = 9 (%)", 37, min(fr)[0], 0.5, "between 37% and 87%")
prose("largest forgotten share at E = 9 (%)", 87, max(fr)[0], 0.5)
prose("fastest settling at E = 9 (cycles)", 14, min(x[1] for x in fr), 0, "14 to 48 cycles")
prose("slowest settling at E = 9 (cycles)", 48, max(x[1] for x in fr), 0)
print("      E = 9 by order and column: " + "; ".join(f"{p} {ru}: {f:.1f}% forgotten, {t} cycles" for f, t, p, ru in fr))
r3, _ = allrow(3)
prose("fate fixed by the rule alone at E = 3 (%)", 100, 100 * (r3["doomed"] + r3["immortal"]) / r3["states"], 0)
prose("fate fixed by the rule alone at E = 10 (%)", 2.1, 100 * (r10["doomed"] + r10["immortal"]) / r10["states"], 0.05, "2.1% at E = 10")
r4, _ = allrow(4)
prose("immortal share at E = 4 (%)", 10, 100 * r4["immortal"] / r4["states"], 0.5, "10%")
maxV = max(int(V) for E in range(2, 11) for V, c in allrow(E)[0]["by_V"].items() if c[2] > 0)
checked += 1
(ok if maxV <= 10 else flag)(f"largest vertex count of any immortal state, E <= 10: {maxV} (note: none has more than 10)")
im10 = {int(V): c[2] for V, c in r10["by_V"].items()}
prose("immortal states at E = 10 with 5 or fewer vertices (share, note: three quarters)", 0.75, sum(c for V, c in im10.items() if V <= 5) / max(1, sum(im10.values())), 0.05)
for E in (8, 9, 10):
    r, src = allrow(E)
    bv = {int(V): c for V, c in r["by_V"].items()}
    small = sum(bv[V][0] for V in bv if V <= 3) / sum(sum(bv[V][:3]) for V in bv if V <= 3)
    sparse = [bv[2 * E - k][0] / sum(bv[2 * E - k][:3]) for k in range(4)]
    mid = sum(bv[V][1] for V in bv if 9 <= V <= 12) / sum(sum(bv[V][:3]) for V in bv if 9 <= V <= 12)
    print(f"      E = {E} [{src}]: doomed among V <= 3: {100*small:.1f}%; doomed at V = 2E, 2E-1, 2E-2, 2E-3: " + ", ".join(f"{100*x:.1f}%" for x in sparse)
          + f"; contingent among V = 9..12: {100*mid:.2f}%")
bv = {int(V): c for V, c in r10["by_V"].items()}
sparse = [bv[20 - k][0] / sum(bv[20 - k][:3]) for k in range(4)]
prose("doomed share, E = 10, V = 2E (E disjoint edges)", 1.0, sparse[0], 0)
prose("doomed share, E = 10, one vertex fewer (note: half)", 0.5, sparse[1], 0.05)
prose("doomed share, E = 10, two fewer (note: 32%; \"a third\" before the audit)", 0.32, sparse[2], 0.005)
prose("doomed share, E = 10, three fewer (note: 18%)", 0.18, sparse[3], 0.005)
prose("contingent share among V = 9..12 at E = 10 (note: more than 99%)", 0.995, sum(bv[V][1] for V in range(9, 13)) / sum(sum(bv[V][:3]) for V in range(9, 13)), 0.005)
k9 = (9, "sink", "aeon endings")
e9 = aud.get(k9) or eng[k9]
prose("states with more than one possible ending at E = 9 (%)", 66, 100 * e9["order_dependent_states"] / e9["states"], 0.5, "66% of states")
if "max_endings" in e9:
    prose("most endings from one state at E = 9", 38916, e9["max_endings"], 0, "38,916")
r7, _ = allrow(7)
r8, _ = allrow(8)
prose("immortal states at E = 7", 0, r7["immortal"], 0)
prose("states that may survive a random order at E = 8 (immortal + contingent reaching immortal)", 262, r8["can_reach_immortal"], 0, "all but 262")
r9, _ = allrow(9)
prose("contingent share at E = 9 (%), 'For 97% of universes'", 97, 100 * r9["contingent"] / r9["states"], 0.5, "For 97% of")
for E, lt_p, gt_p, all_p in ((6, 22.0, 82.4, 48), (7, 9.3, 77.5, 31), (8, 3.4, 67.1, 18), (9, 1.5, 59.5, 11), (10, 3.5, 59.1, 10)):
    b = rows_min[(E, "source")]
    lt = 100 * sum(x for V, x in b.live_by_V.items() if V < E) / sum(x for V, x in b.states_by_V.items() if V < E)
    gt = 100 * sum(x for V, x in b.live_by_V.items() if V > E) / sum(x for V, x in b.states_by_V.items() if V > E)
    prose(f"E = {E}: recurring share with fewer vertices than edges (%)", lt_p, lt, 0.05)
    prose(f"E = {E}: recurring share with more vertices than edges (%)", gt_p, gt, 0.05)
    prose(f"E = {E}: overall recurring share (%)", all_p, 100 * b.live, 0.5)
for E, p in ((6, 52), (10, 84)):
    b = rows_min[(E, "source")]
    prose(f"E = {E}: share of states with fewer vertices than edges (%)", p, 100 * sum(x for V, x in b.states_by_V.items() if V < E) / b.N, 0.5)
tot = sum(allrow(E)[0]["states"] for E in range(2, 11))
prose("states with E <= 10 checked for mirror symmetry (millions)", 36, tot / 1e6, 0.5, "36 million")

# ---- post 4
print("=== Community post 4")
pt = tables(post)
for cells, pol in zip(pt[0][1:], ("min", "mirror-min", "max")):
    for cell, E in zip(cells[1:], (7, 8, 9)):
        if (E, "sink", pol) not in aud and pol == "mirror-min":
            continue
        a, b = Row(E, "sink", pol), Row(E, "source", pol)
        ps, pb = [c.strip() for c in cell.split("/")]
        for p, v, rule in ((ps, 100 * a.live, "sink"), (pb, 100 * b.live, "source")):
            checked += 1
            if not close(p, v, decimals_of(p)):
                flag(f"post 4 table 1, {pol} E = {E} {rule}: post prints {p}, recomputed {v:.4f}%")
for cells in pt[1][1:]:
    E = int(cells[0])
    r, src = allrow(E)
    N = r["states"]
    checked += 4
    if int(cells[1].replace(",", "")) != N:
        flag(f"post 4 table 2 E = {E}: states")
    if not close(cells[2], 100 * r["doomed"] / N, 1):
        flag(f"post 4 table 2 E = {E}: doomed {cells[2]} vs {100*r['doomed']/N:.3f}%")
    if not close(cells[3], 100 * r["contingent"] / N, 1):
        flag(f"post 4 table 2 E = {E}: contingent {cells[3]} vs {100*r['contingent']/N:.3f}%")
    m = re.match(r"(\d+) states", cells[4])
    good = int(m.group(1)) == r["immortal"] if m else close(cells[4], 100 * r["immortal"] / N, 1)
    if not good:
        flag(f"post 4 table 2 E = {E}: immortal {cells[4]} vs {r['immortal']}")
b6, b10s = rows_min[(6, "source")], rows_min[(10, "source")]
for E, p, b in ((6, 82, b6), (10, 59, b10s)):
    gt = 100 * sum(x for V, x in b.live_by_V.items() if V > E) / sum(x for V, x in b.states_by_V.items() if V > E)
    checked += 1
    (ok if abs(gt - p) <= 0.5 else flag)(f"post 4: recurring share among states with more vertices than edges at E = {E}: post {p}%, recomputed {gt:.2f}%")
checked += 1
(ok if abs(100 * e9["order_dependent_states"] / e9["states"] - 66) <= 0.5 else flag)(f"post 4: 66% of 9-edge states have more than one possible terminal state: recomputed {100*e9['order_dependent_states']/e9['states']:.2f}%")
ok(f"post 4 tables: every cell agrees") if not [p for p in problems if p.startswith("post 4")] else None

print(f"\n{checked} printed numbers checked; {from_engine} row lookups fell back to committed engine rows; {len(problems)} flagged")
for p in problems:
    print("  FLAG: " + p)
sys.exit(1 if problems else 0)
