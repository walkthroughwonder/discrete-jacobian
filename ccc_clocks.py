#!/usr/bin/env python3
"""Where a splice universe can recur forever: fat paths and doubling clocks.

Companion to ccc_random.cpp and the section "If the order is left to chance"
of CCC_CROSSOVER.md.

Under a random update order a universe recurs forever exactly when it falls
into a closed class of the move graph that contains no frozen state. For
E <= 10 the full computation finds 12 such classes, 11 of them on three
vertices. This script studies the three-vertex ones for any E.

Vertex counts never grow (a splice keeps every vertex, a restart can only
drop one), so the universes with at most three vertices are a closed
sub-universe for every E, small enough to enumerate far beyond E = 10. A
closed class found there is a closed class of the full system.

A FAT PATH (k, j, l) is k parallel edges a -> b, j parallel edges b -> c and
l loops on the middle vertex b (k, j >= 1, l >= 0, k + j + l = E). It has no
match. The sink restart turns the j edges into j loops on c, and the aeon
that follows has ONE possible ending whatever the update order:

    l >= j                ->  fat path (k, 2j, l - j)
    l <  j,  j - l >= k   ->  fat path (k + 2l, k, j - k - l)
    l <  j,  j - l <  k   ->  a loop-free triangle with all three bundles
                              present, which is frozen

(Why: after the restart the only matches are "loop on c with an edge a -> b",
which makes b -> c and c -> a, and "loop on b with an edge c -> a", which
makes b -> c and a -> b. With p and q of them done the state is fixed by
(p, q), and exactly one (p, q) has no match left.)

A DOUBLING CLOCK is the cycle (k, k, E - 2k) -> (k, 2k, E - 3k) -> ... ->
(k, k 2^n, 0) -> back, which closes only if the loops run out exactly:
E = k (2^n + 1).

Checks, all exact:
  1. the closed form above against a search over every update order, for
     every fat path with E <= BRUTE_E;
  2. the cycles of the fat-path map for E <= MAP_E are exactly the doubling
     clocks, one for every way of writing E = k (2^n + 1);
  3. for E in the given range, the closed classes without a frozen state
     among ALL universes with at most three vertices are exactly those
     clocks, and every aeon inside one has a single possible ending.

Usage:
  python3 ccc_clocks.py                 checks 1 and 2, and check 3 for E = 2..12 (a few seconds)
  python3 ccc_clocks.py MIN_E MAX_E     check 3 only, one JSON row per E (E = 22 takes about a minute and 1 GB)
"""
import json
import sys
from itertools import permutations

BRUTE_E = 14
MAP_E = 400

PERMS = list(permutations(range(3)))
PERM_MAPS = [tuple(3 * p[u] + p[v] for u in range(3) for v in range(3)) for p in PERMS]


# ----------------------------------------------------------------- states
# A state is a tuple of 9 counts, m[3 * u + v] = number of edges u -> v.

def canon(m):
    return min(tuple(m[i] for i in pm) for pm in PERM_MAPS)


def splices(m):
    """Every match of a labelled state: yields the labelled successor and the number of matches behind it."""
    for a in range(3):
        if not m[4 * a]:
            continue
        b, c = [x for x in range(3) if x != a]
        for (b, c) in ((b, c), (c, b)):
            if m[3 * b + c]:
                n = list(m)
                n[4 * a] -= 1
                n[3 * b + c] -= 1
                n[3 * a + b] += 1
                n[3 * c + a] += 1
                yield tuple(n), m[4 * a] * m[3 * b + c]


def successors(m):
    """Canonical successor -> number of matches."""
    out = {}
    for n, w in splices(m):
        t = canon(n)
        out[t] = out.get(t, 0) + w
    return out


def reseed_sink(m):
    n = list(m)
    for v in range(3):
        if sum(m[3 * v + w] for w in range(3) if w != v) == 0:
            for u in range(3):
                if u != v and m[3 * u + v]:
                    n[4 * v] += m[3 * u + v]
                    n[3 * u + v] = 0
    return canon(n)


def all_states(E):
    seen = set()

    def rec(pos, left, cur):
        if pos == 8:
            cur.append(left)
            seen.add(canon(cur))
            cur.pop()
            return
        for x in range(left + 1):
            cur.append(x)
            rec(pos + 1, left - x, cur)
            cur.pop()
    rec(0, E, [])
    return sorted(seen)


def nvert(m):
    return sum(1 for v in range(3) if any(m[3 * v + w] or m[3 * w + v] for w in range(3)))


def fat_path(m):
    """(k, j, l) if m is k edges a -> b, j edges b -> c, l loops on b and nothing else; otherwise None."""
    tot = sum(m)
    for a, b, c in PERMS:
        k, j, l = m[3 * a + b], m[3 * b + c], m[4 * b]
        if k and j and k + j + l == tot:
            return (k, j, l)
    return None


def frozen_triangle(m):
    if m[0] or m[4] or m[8]:
        return False
    for a, b, c in ((0, 1, 2), (0, 2, 1)):
        x, y, z = m[3 * a + b], m[3 * b + c], m[3 * c + a]
        if x and y and z and x + y + z == sum(m):
            return True
    return False


# ----------------------------------------------------------------- the map

def phi(k, j, l):
    """One restart and one aeon applied to the fat path (k, j, l); None = frozen."""
    if l >= j:
        return (k, 2 * j, l - j)
    if j - l >= k:
        return (k + 2 * l, k, j - k - l)
    return None


def clocks(E):
    """All (k, n) with k (2^n + 1) = E."""
    out, n = [], 0
    while 2 ** n + 1 <= E:
        if E % (2 ** n + 1) == 0:
            out.append((E // (2 ** n + 1), n))
        n += 1
    return sorted(out)


def clock_states(E, k, n):
    return [(k, k * 2 ** i, E - k - k * 2 ** i) for i in range(n + 1)]


def brute_endings(k, j, l):
    """All aeon endings after the restart of the fat path, over every update order (labelled states)."""
    m = [0] * 9
    m[0 * 3 + 1] = k       # a -> b
    m[1 * 3 + 1] = l       # loops on b
    m[2 * 3 + 2] = j       # the j edges b -> c, already turned into loops on c
    start = tuple(m)
    seen, stack, ends = {start}, [start], set()
    while stack:
        s = stack.pop()
        moved = False
        for t, _ in splices(s):
            moved = True
            if t not in seen:
                seen.add(t)
                stack.append(t)
        if not moved:
            ends.add(s)
    return ends


def check_closed_form(max_e):
    checked = bad = 0
    for E in range(2, max_e + 1):
        for k in range(1, E):
            for j in range(1, E - k + 1):
                l = E - k - j
                ends = brute_endings(k, j, l)
                want = phi(k, j, l)
                checked += 1
                if len(ends) != 1:
                    bad += 1
                    continue
                (e,) = ends
                ok = frozen_triangle(e) if want is None else fat_path(e) == want
                bad += not ok
    print(f"1. closed form against every update order, E = 2..{max_e}: {checked} fat paths, {bad} disagreements")
    return bad


def check_map_cycles(max_e):
    wrong, without, total = [], [], 0
    for E in range(2, max_e + 1):
        done, cycles = set(), set()
        for k in range(1, E):
            for j in range(1, E - k + 1):
                path, pos, x = [], {}, (k, j, E - k - j)
                while x is not None and x not in done and x not in pos:
                    pos[x] = len(path)
                    path.append(x)
                    x = phi(*x)
                if x is not None and x in pos:
                    cyc = path[pos[x]:]
                    r = cyc.index(min(cyc))
                    cycles.add(tuple(cyc[r:] + cyc[:r]))
                done.update(path)
        want = set()
        for k, n in clocks(E):
            cyc = clock_states(E, k, n)
            r = cyc.index(min(cyc))
            want.add(tuple(cyc[r:] + cyc[:r]))
        total += len(cycles)
        if cycles != want:
            wrong.append(E)
        if not cycles:
            without.append(E)
    print(f"2. cycles of the fat-path map, E = 2..{max_e}: {total} cycles; E where they are not exactly the doubling clocks: "
          f"{wrong if wrong else 'none'}")
    print("   E with no clock: " + ", ".join(map(str, without[:24])) + (" ..." if len(without) > 24 else ""))
    return len(wrong)


# ----------------------------------------------------------------- the sub-universe

def analyse(E):
    """Closed classes without a frozen state among all universes with at most three vertices."""
    states = all_states(E)
    index = {s: i for i, s in enumerate(states)}
    nxt, frozen, dead = [], [], []
    for s in states:
        su = successors(s)
        if su:
            nxt.append([index[t] for t in su])
            frozen.append(False)
            dead.append(False)
        else:
            r = index[reseed_sink(s)]
            nxt.append([r])
            frozen.append(r == index[s])
            dead.append(True)
    n = len(states)
    rev = [[] for _ in range(n)]
    for i, ts in enumerate(nxt):
        for t in ts:
            rev[t].append(i)
    can = list(frozen)
    stack = [i for i in range(n) if frozen[i]]
    while stack:
        x = stack.pop()
        for p in rev[x]:
            if not can[p]:
                can[p] = True
                stack.append(p)
    immortal = [i for i in range(n) if not can[i]]
    classes, done = [], set()
    for i in immortal:
        if i in done:
            continue
        seen, st = {i}, [i]
        while st:
            x = st.pop()
            for t in nxt[x]:
                if t not in seen:
                    seen.add(t)
                    st.append(t)
        back, st = {i}, [i]              # i is in a closed class iff everything it reaches can reach it
        while st:
            x = st.pop()
            for p in rev[x]:
                if p in seen and p not in back:
                    back.add(p)
                    st.append(p)
        if back == seen:
            classes.append(sorted(seen))
            done |= seen
        else:
            done.add(i)
    row = {"E": E, "states_with_at_most_3_vertices": n, "frozen_states": sum(frozen), "immortal": len(immortal), "closed_classes": []}
    found = []
    for cl in classes:
        matchless = [i for i in cl if dead[i]]
        fats = sorted(f for f in (fat_path(states[i]) for i in matchless) if f)
        one_ending = True
        for i in matchless:                   # the aeon after each restart inside the class
            start = nxt[i][0]
            seen, st, ends = {start}, [start], set()
            while st:
                x = st.pop()
                if dead[x]:
                    ends.add(x)
                    continue
                for t in nxt[x]:
                    if t not in seen:
                        seen.add(t)
                        st.append(t)
            one_ending = one_ending and len(ends) == 1
        clock = None
        if fats and len(fats) == len(matchless):
            k, nn = fats[0][0], len(fats) - 1
            if k * (2 ** nn + 1) == E and fats == sorted(clock_states(E, k, nn)):
                clock = [k, nn]
                found.append((k, nn))
        row["closed_classes"].append({"size": len(cl), "vertices": sorted({nvert(states[i]) for i in cl}),
                                      "single_path": all(len(nxt[i]) == 1 for i in cl), "big_bangs_per_lap": len(matchless),
                                      "fat_paths_k_j_l": [list(f) for f in fats], "doubling_clock_k_n": clock,
                                      "every_aeon_has_one_ending": one_ending})
    row["predicted_k_n"] = [list(x) for x in clocks(E)]
    row["classes_are_exactly_the_predicted_clocks"] = sorted(found) == clocks(E) and len(found) == len(classes)
    return row


def main():
    if len(sys.argv) == 3:
        bad = 0
        for E in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
            row = analyse(E)
            bad += not row["classes_are_exactly_the_predicted_clocks"]
            bad += not all(c["every_aeon_has_one_ending"] for c in row["closed_classes"])
            print(json.dumps(row), flush=True)
        sys.exit(1 if bad else 0)
    bad = check_closed_form(BRUTE_E) + check_map_cycles(MAP_E)
    rows = [analyse(E) for E in range(2, 13)]
    wrong = [r["E"] for r in rows if not r["classes_are_exactly_the_predicted_clocks"]
             or not all(c["every_aeon_has_one_ending"] for c in r["closed_classes"])]
    n_classes = sum(len(r["closed_classes"]) for r in rows)
    print(f"3. all universes with at most 3 vertices, E = 2..12: {sum(r['states_with_at_most_3_vertices'] for r in rows)} states, "
          f"{n_classes} closed classes without a frozen state; E where they are not exactly the clocks: {wrong if wrong else 'none'}")
    print("   E with none: " + ", ".join(str(r["E"]) for r in rows if not r["closed_classes"]))
    bad += len(wrong)
    print("\nALL CHECKS PASSED" if not bad else "\nFAILED")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
