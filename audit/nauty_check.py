#!/usr/bin/env python3
"""Third-party check of the state lists with nauty (B. McKay), via pynauty.

Each state (a directed multigraph with loops) is turned into a coloured simple
UNDIRECTED graph: original vertices in colour 0, and for every edge u -> v two
extra vertices t (colour 1) and h (colour 2) joined as u - t - h - v. Direction
and multiplicity are kept by the colours, and nauty runs in its fast undirected
mode. (A directed encoding with one extra vertex per edge is correct too and
was also run for E <= 9, but it takes up to 20 s per state on the most
symmetric 10-edge states.) nauty's canonical
labelling gives a canonical edge list of the state that owes nothing to the
audit code or to the engine. If a state list is a correct set of
representatives, all keys are distinct and their number equals Burnside's count.

Usage:
  python3 nauty_check.py keys  STATES_BIN E OUT_KEYS [START END]
  python3 nauty_check.py count E KEYS_FILE [KEYS_FILE ...]
"""
import sys

import numpy as np
import pynauty


def keys(path, E, out, start=None, end=None):
    W = 2 * E
    data = np.memmap(path, dtype=np.uint8, mode="r").reshape(-1, W)
    start = 0 if start is None else start
    end = len(data) if end is None else min(end, len(data))
    res = np.empty((end - start, W), dtype=np.uint8)
    for r in range(start, end):
        s = data[r].tolist()
        V = max(s) + 1
        adj = {}
        for k in range(E):
            t, h = V + 2 * k, V + 2 * k + 1
            adj.setdefault(s[2 * k], []).append(t)
            adj[t] = [h]
            adj[h] = [s[2 * k + 1]]
        g = pynauty.Graph(V + 2 * E, directed=False, adjacency_dict=adj,
                          vertex_coloring=[set(range(V)), set(range(V, V + 2 * E, 2)), set(range(V + 1, V + 2 * E, 2))])
        lab = pynauty.canon_label(g)
        pos = [0] * (V + 2 * E)
        for i, x in enumerate(lab):
            pos[x] = i
        pairs = sorted((pos[s[2 * k]], pos[s[2 * k + 1]]) for k in range(E))
        if pairs[-1][0] >= V or max(p[1] for p in pairs) >= V:
            raise SystemExit("colour classes were not kept in order")
        res[r - start] = [x for p in pairs for x in p]
    res.tofile(out)
    print(f"{out}: {len(res)} keys (states {start}..{end})", flush=True)


def count(E, files):
    W = 2 * E
    arr = np.concatenate([np.fromfile(f, dtype=np.uint8) for f in files]).reshape(-1, W)
    v = np.ascontiguousarray(arr).view(np.dtype((np.void, W))).ravel()
    v.sort()
    distinct = 1 + int(np.count_nonzero(v[1:] != v[:-1])) if len(v) else 0
    print(f"E = {E}: {len(v)} states, {distinct} distinct under nauty, duplicates {len(v) - distinct}", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "keys":
        a = sys.argv
        keys(a[2], int(a[3]), a[4], int(a[5]) if len(a) > 5 else None, int(a[6]) if len(a) > 6 else None)
    else:
        count(int(sys.argv[2]), sys.argv[3:])
