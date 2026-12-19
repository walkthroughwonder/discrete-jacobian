// ccc_deep.cpp -- the random-order crossover map, with certificates.
//
// This is ccc_random.cpp (same universe, same chain, same output rows for the
// old analyses) plus what DEEPER.md needs. Everything new is switched on by
// --deep:
//
//   certificate        integer vectors qz, qf with
//                          1 - qf/2^58  <=  P(never freezes)  <=  qz/2^58
//                      for every state, exact by construction (integer
//                      arithmetic, rounded up) and checked by substitution;
//                      with --cert-dir the vectors and the move data are
//                      written out for the independent checker
//                      (deeper/ccc_cert_check.py, which shares no code with
//                      this file and uses nauty for every isomorphism)
//   labelled measure   the same probabilities for a random labelled
//                      multigraph: E arrows thrown on n labelled points
//   undecided classes  strongly connected classes of the states that are
//                      neither frozen nor immortal, each with rigorous
//                      Collatz-Wielandt bounds on its Perron root; the largest
//                      is the long-run survival factor per big bang
//   population         the distribution followed aeon by aeon; its limit is
//                      the quasi-stationary distribution
//   mutual information bits of the starting state left after k cycles (E <= 7)
//
// The chain: at every step one match of the current state is picked uniformly
// at random. A match is a loop together with a non-loop edge that avoids the
// loop's vertex; parallel copies of an edge are different matches. A state
// without a match is restarted (sink rule: every non-loop edge into a vertex
// with no outgoing non-loop edge becomes a loop there). A big bang is a
// restart that changes the state; a state the restart leaves alone is frozen.
//
// Build:  g++ -O2 -fopenmp -frounding-math -std=c++17 -o ccc_deep ccc_deep.cpp
//         (-frounding-math: the Perron bounds switch the rounding direction)
//         -DPLANT_BUG=1|2|3 builds a deliberately wrong program for the tests
//         of the tests: 1 counts parallel copies as one match, 2 lets loops
//         count as outgoing edges in the restart, 3 writes the second new
//         edge of a splice the wrong way round.
// Usage:  ./ccc_deep MAX_E [--min-e K] [--threads T] [--deep] [--skip-old]
//                    [--cert-dir DIR] [--cert-dump-max-e E] [--info-max-e E]
//                    [--info-k K] [--forward-steps S] [--perron-iter I]
//                    [--forward-labelled N]   (may be repeated)
//                    and every option of ccc_random.cpp
//         ./ccc_deep --simulate E SAMPLES [--labelled N] [--min-e K]
//                    [--cycles C] [--seed S] [--threads T]
//   --skip-old     leave out the analyses ccc_random.cpp already prints
//   --labelled N   simulation only: start from E arrows thrown on N labelled
//                  points instead of a uniformly chosen class
// Output: one JSON object per line on stdout; progress on stderr.

#ifndef PLANT_BUG
#define PLANT_BUG 0
#endif

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cfenv>
#include <cstring>
#include <map>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

static const int MAXV = 24;   // labels that may appear before compaction
static const int MAXE = 10;
static const u32 NONE = 0xFFFFFFFFu;

static void die(const char* msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    fflush(stderr);
    _Exit(2);
}
static double now() {
    return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}
static inline void sortDesc(u8* a, int k) {
    for (int i = 1; i < k; ++i) {
        u8 x = a[i];
        int j = i - 1;
        while (j >= 0 && a[j] < x) { a[j + 1] = a[j]; --j; }
        a[j + 1] = x;
    }
}

// ---------------------------------------------------------------------------
// Canonical form, as defined by ccc_crossover.canon: the lexicographically
// smallest sorted edge list over all relabelings that keep every vertex inside
// its (out-degree, in-degree, loops) class, classes in ascending order.
//
// For lists of equal length, "smallest sorted edge list" is the same as
// "largest multiplicity matrix read row by row". Labels are assigned in order.
// Once the vertex for label j is fixed, row j is largest when, inside every
// block of still interchangeable vertices, the multiplicities from that vertex
// are in descending order; that splits the blocks (forced refinement). Ties
// between candidates for label j are all explored, depth first. A finished
// labelling that reproduces the best matrix so far yields an automorphism that
// fixes the common prefix, so the search jumps back to the point of divergence.
// ---------------------------------------------------------------------------
struct Canonizer {
    int n;
    u8 m[MAXV][MAXV];
    u8 best[MAXV][MAXV], cur[MAXV][MAXV];
    u8 bestOrd[MAXV];
    u8 ord[MAXV + 1][MAXV];
    u32 starts[MAXV + 1];
    bool haveBest;
    u64 version;
    u64 leaves = 0, calls = 0;

    inline bool twins(int u, int w) const {
        if (m[u][u] != m[w][w] || m[u][w] != m[w][u]) return false;
        for (int x = 0; x < n; ++x) {
            if (x == u || x == w) continue;
            if (m[u][x] != m[w][x] || m[x][u] != m[x][w]) return false;
        }
        return true;
    }

    // returns -1, or the level to jump back to
    int rec(int j, bool better) {
        if (j == n) {
            ++leaves;
            if (!haveBest || better) {
                for (int i = 0; i < n; ++i) memcpy(best[i], cur[i], n);
                memcpy(bestOrd, ord[n], n);
                haveBest = true;
                ++version;
                return -1;
            }
            int a = 0;
            while (a < n && ord[n][a] == bestOrd[a]) ++a;
            return a < n ? a : -1;
        }
        const u8* o = ord[j];
        const u32 st = starts[j];
        int e = j + 1;
        while (e < n && !((st >> e) & 1u)) ++e;
        const int cnt = e - j;
        u8 rows[MAXV][MAXV];
        for (int q = 0; q < cnt; ++q) {
            const int v = o[j + q];
            u8* r = rows[q];
            for (int i = 0; i < j; ++i) r[i] = m[v][o[i]];
            r[j] = m[v][v];
            int p = j + 1;
            for (int t = j; t < e; ++t)
                if (t != j + q) r[p++] = m[v][o[t]];
            sortDesc(r + j + 1, e - j - 1);
            int cs = e;
            while (cs < n) {
                int ce = cs + 1;
                while (ce < n && !((st >> ce) & 1u)) ++ce;
                for (int t = cs; t < ce; ++t) r[t] = m[v][o[t]];
                sortDesc(r + cs, ce - cs);
                cs = ce;
            }
        }
        int bi = 0;
        for (int q = 1; q < cnt; ++q)
            if (memcmp(rows[q], rows[bi], n) > 0) bi = q;
        if (haveBest && !better) {
            int c = memcmp(rows[bi], best[j], n);
            if (c < 0) return -1;
            if (c > 0) better = true;
        }
        memcpy(cur[j], rows[bi], n);
        int tried[MAXV];
        int nt = 0;
        for (int q = 0; q < cnt; ++q) {
            if (q != bi && memcmp(rows[q], rows[bi], n) != 0) continue;
            const int v = o[j + q];
            bool skip = false;
            for (int t = 0; t < nt; ++t)
                if (twins(tried[t], v)) { skip = true; break; }
            if (skip) continue;
            tried[nt++] = v;
            u8* o2 = ord[j + 1];
            memcpy(o2, o, n);
            o2[j] = (u8)v;
            {
                int p = j + 1;
                for (int t = j; t < e; ++t)
                    if (t != j + q) o2[p++] = o[t];
            }
            u32 st2 = st | (1u << j);
            auto refine = [&](int cs, int ce) {
                for (int a = cs + 1; a < ce; ++a) {
                    u8 w = o2[a];
                    u8 k = m[v][w];
                    int b = a - 1;
                    while (b >= cs && m[v][o2[b]] < k) { o2[b + 1] = o2[b]; --b; }
                    o2[b + 1] = w;
                }
                st2 |= 1u << cs;
                for (int a = cs + 1; a < ce; ++a)
                    if (m[v][o2[a]] != m[v][o2[a - 1]]) st2 |= 1u << a;
            };
            if (e > j + 1) refine(j + 1, e);
            int cs = e;
            while (cs < n) {
                int ce = cs + 1;
                while (ce < n && !((st >> ce) & 1u)) ++ce;
                refine(cs, ce);
                cs = ce;
            }
            starts[j + 1] = st2;
            const u64 ver = version;
            int r = rec(j + 1, better);
            if (version != ver) better = false;   // the best now lies below this node
            if (r >= 0 && r < j) return r;
        }
        return -1;
    }

    // in: E edges as (u,v) byte pairs with any labels < MAXV; out: canonical pairs, sorted
    void run(const u8* in, int E, u8* out) {
        ++calls;
        int id[MAXV];
        for (int i = 0; i < MAXV; ++i) id[i] = -1;
        n = 0;
        for (int k = 0; k < 2 * E; ++k) {
            if (in[k] >= MAXV) die("label too large");
            if (id[in[k]] < 0) id[in[k]] = n++;
        }
        for (int i = 0; i < n; ++i) memset(m[i], 0, n);
        for (int k = 0; k < E; ++k) ++m[id[in[2 * k]]][id[in[2 * k + 1]]];
        int sg[MAXV];
        for (int v = 0; v < n; ++v) {
            int so = 0, si = 0;
            for (int w = 0; w < n; ++w)
                if (w != v) { so += m[v][w]; si += m[w][v]; }
            sg[v] = (so << 16) | (si << 8) | m[v][v];
        }
        u8* o = ord[0];
        for (int v = 0; v < n; ++v) o[v] = (u8)v;
        for (int i = 1; i < n; ++i) {
            u8 x = o[i];
            int j = i - 1;
            while (j >= 0 && sg[o[j]] > sg[x]) { o[j + 1] = o[j]; --j; }
            o[j + 1] = x;
        }
        u32 st = n ? 1u : 0u;
        for (int i = 1; i < n; ++i)
            if (sg[o[i]] != sg[o[i - 1]]) st |= 1u << i;
        starts[0] = st;
        haveBest = false;
        version = 0;
        rec(0, true);
        int p = 0;
        for (int i = 0; i < n; ++i)
            for (int k = 0; k < n; ++k)
                for (int c = 0; c < best[i][k]; ++c) { out[p++] = (u8)i; out[p++] = (u8)k; }
    }
};


// ---------------------------------------------------------------------------
// All states with E edges: flat array of 2E bytes each, sorted, with a hash index
// ---------------------------------------------------------------------------
struct Layer {
    int E = 0, W = 0;
    size_t N = 0;
    vector<u8> data;
    vector<u32> table;
    u64 mask = 0;
    const u8* key(size_t i) const { return data.data() + i * (size_t)W; }
    static u64 hashKey(const u8* k, int W) {
        u64 h = 0x9E3779B97F4A7C15ULL;
        int i = 0;
        for (; i + 8 <= W; i += 8) {
            u64 c;
            memcpy(&c, k + i, 8);
            h = (h ^ c) * 0xff51afd7ed558ccdULL;
            h ^= h >> 32;
        }
        u64 c = 0;
        if (i < W) memcpy(&c, k + i, W - i);
        h = (h ^ c) * 0xc4ceb9fe1a85ec53ULL;
        h ^= h >> 29;
        return h;
    }
    void rebuild(size_t cap) {
        table.assign(cap, 0);
        mask = cap - 1;
        for (size_t i = 0; i < N; ++i) {
            u64 h = hashKey(key(i), W) & mask;
            while (table[h]) h = (h + 1) & mask;
            table[h] = (u32)i + 1;
        }
    }
    u32 find(const u8* k) const {
        u64 h = hashKey(k, W) & mask;
        while (true) {
            u32 t = table[h];
            if (!t) return NONE;
            if (!memcmp(key(t - 1), k, W)) return t - 1;
            h = (h + 1) & mask;
        }
    }
    u32 insertGet(const u8* k) {
        if ((N + 1) * 2 > table.size()) rebuild(table.size() * 2);
        u64 h = hashKey(k, W) & mask;
        while (true) {
            u32 t = table[h];
            if (!t) break;
            if (!memcmp(key(t - 1), k, W)) return t - 1;
            h = (h + 1) & mask;
        }
        data.insert(data.end(), k, k + W);
        table[h] = (u32)(N + 1);
        return (u32)(N++);
    }
    void insert(const u8* k) {
        if ((N + 1) * 2 > table.size()) rebuild(table.size() * 2);
        u64 h = hashKey(k, W) & mask;
        while (true) {
            u32 t = table[h];
            if (!t) break;
            if (!memcmp(key(t - 1), k, W)) return;
            h = (h + 1) & mask;
        }
        data.insert(data.end(), k, k + W);
        table[h] = (u32)(N + 1);
        ++N;
    }
};

static inline int vertexCount(const u8* k, int W) {
    int mx = -1;
    for (int i = 0; i < W; ++i)
        if (k[i] > mx) mx = k[i];
    return mx + 1;
}

// Every multigraph with E edges and no isolated vertex is some multigraph with
// E - 1 edges plus one edge: between old vertices, to or from one new vertex,
// a loop on a new vertex, or between two new vertices.
static void enumerate(const Layer& P, Layer& L, int threads, u64& canonCalls, const vector<u64>* pw = nullptr, vector<u64>* cw = nullptr) {
    vector<u64> acc;
    L.E = P.E + 1;
    L.W = 2 * L.E;
    L.N = 0;
    size_t est = max<size_t>(64, P.N * 9);
    L.data.clear();
    L.data.reserve(est * L.W);
    size_t cap = 1024;
    while (cap < 2 * est) cap <<= 1;
    L.table.assign(cap, 0);
    L.mask = cap - 1;
    const size_t BLOCK = 1 << 15;
    u64 callsTotal = 0;
    for (size_t b0 = 0; b0 < P.N; b0 += BLOCK) {
        size_t b1 = min(P.N, b0 + BLOCK);
        vector<vector<u8>> bufs(threads);
        vector<vector<u32>> pids(threads);
#pragma omp parallel for num_threads(threads) schedule(static, 1) reduction(+ : callsTotal)
        for (int t = 0; t < threads; ++t) {
            Canonizer cz;
            vector<u8>& buf = bufs[t];
            size_t lo = b0 + (b1 - b0) * t / threads, hi = b0 + (b1 - b0) * (t + 1) / threads;
            u8 cand[2 * MAXE], can[2 * MAXE];
            for (size_t i = lo; i < hi; ++i) {
                const u8* s = P.key(i);
                int n = vertexCount(s, P.W);
                if (P.W) memcpy(cand, s, P.W);
                for (int x = 0; x <= n; ++x) {
                    int ymax = (x == n) ? n + 1 : n;
                    for (int y = 0; y <= ymax; ++y) {
                        cand[P.W] = (u8)x;
                        cand[P.W + 1] = (u8)y;
                        cz.run(cand, L.E, can);
                        buf.insert(buf.end(), can, can + L.W);
                        if (pw) pids[t].push_back((u32)i);
                    }
                }
            }
            callsTotal += cz.calls;
        }
        for (int t = 0; t < threads; ++t) {
            const vector<u8>& buf = bufs[t];
            size_t c = 0;
            for (size_t o = 0; o < buf.size(); o += L.W, ++c) {
                u32 id = L.insertGet(buf.data() + o);
                if (pw) {
                    if (id >= acc.size()) acc.resize((size_t)id + 1, 0);
                    acc[id] += (*pw)[pids[t][c]];
                }
            }
        }
    }
    canonCalls += callsTotal;
    // sort lexicographically, so that index order is the order of the canonical forms
    vector<u32> idx(L.N);
    iota(idx.begin(), idx.end(), 0u);
    const int W = L.W;
    const u8* base = L.data.data();
    sort(idx.begin(), idx.end(), [&](u32 a, u32 b) { return memcmp(base + (size_t)a * W, base + (size_t)b * W, W) < 0; });
    vector<u8> nd(L.N * (size_t)W);
    for (size_t i = 0; i < L.N; ++i) memcpy(nd.data() + i * W, base + (size_t)idx[i] * W, W);
    L.data.swap(nd);
    vector<u8>().swap(nd);
    if (cw) {
        cw->assign(L.N, 0);
        for (size_t i = 0; i < L.N; ++i) (*cw)[i] = acc[idx[i]];
    }
    vector<u32>().swap(idx);
    size_t cap2 = 1024;
    while (cap2 < 2 * L.N + 16) cap2 <<= 1;
    L.rebuild(cap2);
}


// ---------------------------------------------------------------------------
// Weighted move data. For a state with matches: every distinct splice successor
// with the number of matches that lead to it. For a state without a match: its
// restarted state under the sink and the source rule.
// ---------------------------------------------------------------------------
struct WGraph {
    vector<u32> soff, sdat, rs[2], mir;
    vector<u8> swt, mtot, loops, nv;
};
static inline bool matchless(const WGraph& G, size_t i) { return G.soff[i] == G.soff[i + 1]; }

static void buildWGraph(const Layer& L, WGraph& G, int threads) {
    const size_t N = L.N;
    const int E = L.E;
    G.soff.assign(N + 1, 0);
    G.rs[0].assign(N, NONE);
    G.rs[1].assign(N, NONE);
    G.mir.assign(N, NONE);
    G.mtot.assign(N, 0);
    G.loops.assign(N, 0);
    G.nv.assign(N, 0);
    const int CH = 64;
    vector<vector<u32>> cdat(CH);
    vector<vector<u8>> cwt(CH);
    vector<u8> cnt(N, 0);
#pragma omp parallel for num_threads(threads) schedule(dynamic, 1)
    for (int c = 0; c < CH; ++c) {
        Canonizer cz;
        size_t lo = N * (size_t)c / CH, hi = N * (size_t)(c + 1) / CH;
        u8 cand[2 * MAXE], can[2 * MAXE];
        u32 ti[64];
        int tw[64];
        for (size_t i = lo; i < hi; ++i) {
            const u8* s = L.key(i);
            int nt = 0, total = 0, nl = 0;
            for (int a = 0; a < E; ++a) {
                const int A = s[2 * a];
                if (A != s[2 * a + 1]) continue;
                ++nl;
                if (a > 0 && s[2 * a - 2] == A && s[2 * a - 1] == A) continue;   // copies are counted with the first one
                int ca = 1;
                while (a + ca < E && s[2 * (a + ca)] == A && s[2 * (a + ca) + 1] == A) ++ca;
                for (int j = 0; j < E; ++j) {
                    const int b = s[2 * j], c2 = s[2 * j + 1];
                    if (b == c2 || b == A || c2 == A) continue;
                    if (j > 0 && s[2 * j - 2] == b && s[2 * j - 1] == c2) continue;
                    int cj = 1;
                    while (j + cj < E && s[2 * (j + cj)] == b && s[2 * (j + cj) + 1] == c2) ++cj;
                    int p = 0;
                    for (int k = 0; k < E; ++k)
                        if (k != a && k != j) { cand[p++] = s[2 * k]; cand[p++] = s[2 * k + 1]; }
                    cand[p++] = (u8)A; cand[p++] = (u8)b;      // a -> b
#if PLANT_BUG == 3
                    cand[p++] = (u8)A; cand[p++] = (u8)c2;     // planted bug: a -> c
#else
                    cand[p++] = (u8)c2; cand[p++] = (u8)A;     // c -> a
#endif
                    cz.run(cand, E, can);
                    u32 t = L.find(can);
                    if (t == NONE) die("splice successor is not in the state set");
                    ti[nt] = t;
#if PLANT_BUG == 1
                    tw[nt] = 1;            // planted bug: parallel copies counted once
                    total += 1;
#else
                    tw[nt] = ca * cj;      // ca copies of the loop times cj copies of the edge
                    total += ca * cj;
#endif
                    ++nt;
                }
            }
            for (int x = 1; x < nt; ++x) {      // sort by successor, then merge
                u32 vi = ti[x];
                int vw = tw[x], y = x - 1;
                while (y >= 0 && ti[y] > vi) { ti[y + 1] = ti[y]; tw[y + 1] = tw[y]; --y; }
                ti[y + 1] = vi;
                tw[y + 1] = vw;
            }
            int m = 0;
            for (int x = 0; x < nt; ++x) {
                if (m && ti[m - 1] == ti[x]) tw[m - 1] += tw[x];
                else { ti[m] = ti[x]; tw[m] = tw[x]; ++m; }
            }
            if (total > 255) die("more than 255 matches in one state");
            cnt[i] = (u8)m;
            G.mtot[i] = (u8)total;
            G.loops[i] = (u8)nl;
            G.nv[i] = (u8)vertexCount(s, L.W);
            for (int x = 0; x < m; ++x) { cdat[c].push_back(ti[x]); cwt[c].push_back((u8)tw[x]); }
            for (int k = 0; k < E; ++k) { cand[2 * k] = s[2 * k + 1]; cand[2 * k + 1] = s[2 * k]; }
            cz.run(cand, E, can);
            u32 t = L.find(can);
            if (t == NONE) die("mirror image is not in the state set");
            G.mir[i] = t;
            if (m == 0) {
                // degrees count non-loop edges only (as in ccc_crossover.py)
                int od[MAXV] = {0}, idg[MAXV] = {0};
                for (int k = 0; k < E; ++k)
#if PLANT_BUG == 2
                    { ++od[s[2 * k]]; ++idg[s[2 * k + 1]]; }      // planted bug: loops count as outgoing edges
#else
                    if (s[2 * k] != s[2 * k + 1]) { ++od[s[2 * k]]; ++idg[s[2 * k + 1]]; }
#endif
                for (int k = 0; k < E; ++k) {
                    int x = s[2 * k], y = s[2 * k + 1];
                    if (x != y && od[y] == 0) { cand[2 * k] = (u8)y; cand[2 * k + 1] = (u8)y; }
                    else { cand[2 * k] = (u8)x; cand[2 * k + 1] = (u8)y; }
                }
                cz.run(cand, E, can);
                t = L.find(can);
                if (t == NONE) die("sink restart is not in the state set");
                G.rs[0][i] = t;
                for (int k = 0; k < E; ++k) {
                    int x = s[2 * k], y = s[2 * k + 1];
                    if (x != y && idg[x] == 0) { cand[2 * k] = (u8)x; cand[2 * k + 1] = (u8)x; }
                    else { cand[2 * k] = (u8)x; cand[2 * k + 1] = (u8)y; }
                }
                cz.run(cand, E, can);
                t = L.find(can);
                if (t == NONE) die("source restart is not in the state set");
                G.rs[1][i] = t;
            }
        }
    }
    u64 total = 0;
    for (size_t i = 0; i < N; ++i) {
        G.soff[i] = (u32)total;
        total += cnt[i];
    }
    if (total >= 0xFFFFFFF0ull) die("too many links for 32-bit offsets");
    G.soff[N] = (u32)total;
    G.sdat.resize(total);
    G.swt.resize(total);
    size_t at = 0;
    for (int c = 0; c < CH; ++c) {
        if (!cdat[c].empty()) {
            memcpy(G.sdat.data() + at, cdat[c].data(), cdat[c].size() * sizeof(u32));
            memcpy(G.swt.data() + at, cwt[c].data(), cwt[c].size());
        }
        at += cdat[c].size();
        vector<u32>().swap(cdat[c]);
        vector<u8>().swap(cwt[c]);
    }
    if (at != total) die("link count mismatch");
}

// ---------------------------------------------------------------------------
// Which states can freeze at all, and which can go on forever (as in the
// all-orders classification of CCC_CROSSOVER.md).
// ---------------------------------------------------------------------------
template <class F> static inline void forOut(const WGraph& G, const vector<u32>& rs, size_t i, F f) {
    u32 a = G.soff[i], b = G.soff[i + 1];
    if (a == b) { f(rs[i]); return; }
    for (u32 k = a; k < b; ++k) f(G.sdat[k]);
}
static void closeBackward(const WGraph& G, const vector<u32>& rs, size_t N, vector<u8>& set) {
    bool changed = true;
    int sweeps = 0;
    while (changed) {
        changed = false;
        ++sweeps;
        for (size_t ii = 0; ii < N; ++ii) {
            size_t i = (sweeps & 1) ? ii : N - 1 - ii;
            if (set[i]) continue;
            bool hit = false;
            forOut(G, rs, i, [&](u32 t) { if (set[t]) hit = true; });
            if (hit) { set[i] = 1; changed = true; }
        }
    }
}
struct Classes {
    vector<u8> frozen, cls;      // cls: 0 doomed, 1 contingent, 2 immortal
    u64 nFrozen = 0, nDoomed = 0, nContingent = 0, nImmortal = 0;
    u64 nCanReach = 0;           // states with a path to an immortal state (the immortal ones included)
};
static void classify(const WGraph& G, int rule, size_t N, Classes& R) {
    const vector<u32>& rs = G.rs[rule];
    R.frozen.assign(N, 0);
    R.nFrozen = 0;
    for (size_t i = 0; i < N; ++i)
        if (matchless(G, i) && rs[i] == (u32)i) { R.frozen[i] = 1; ++R.nFrozen; }
    vector<u8> canFreeze(R.frozen);
    closeBackward(G, rs, N, canFreeze);
    vector<u8> alive(N);
    for (size_t i = 0; i < N; ++i) alive[i] = !R.frozen[i];
    bool changed = true;
    int sw = 0;
    while (changed) {
        changed = false;
        ++sw;
        for (size_t ii = 0; ii < N; ++ii) {
            size_t i = (sw & 1) ? ii : N - 1 - ii;
            if (!alive[i]) continue;
            bool ok = false;
            forOut(G, rs, i, [&](u32 t) { if (alive[t]) ok = true; });
            if (!ok) { alive[i] = 0; changed = true; }
        }
    }
    R.cls.assign(N, 0);
    R.nDoomed = R.nContingent = R.nImmortal = 0;
    for (size_t i = 0; i < N; ++i) {
        if (!canFreeze[i]) { R.cls[i] = 2; ++R.nImmortal; }
        else if (alive[i]) { R.cls[i] = 1; ++R.nContingent; }
        else { R.cls[i] = 0; ++R.nDoomed; }
    }
    // Counted on the graph, not from the probabilities: a chance below 1e-16
    // of reaching an immortal state is still a path to one.
    vector<u8> reach(N);
    for (size_t i = 0; i < N; ++i) reach[i] = R.cls[i] == 2;
    closeBackward(G, rs, N, reach);
    R.nCanReach = 0;
    for (size_t i = 0; i < N; ++i) R.nCanReach += reach[i];
}

// ---------------------------------------------------------------------------
// The Markov chain. lo and hi are a lower and an upper bound on f(s).
//   start    lo = 1 on frozen states, 0 elsewhere;  hi = 0 on immortal states, 1 elsewhere
//   sweep 0  push those values up through the splices (successors have one loop less)
//   sweep k  a matchless state takes the previous value of its restarted state,
//            then the values are pushed up through the splices again
// After sweep k, lo(s) is exactly h_k(s), the probability of having frozen
// after at most k big bangs, and 1 - hi(s) is the probability of having
// reached an immortal state by then. Both converge to f(s) from either side.
// uniformSucc switches to the other convention: every distinct successor
// state equally likely, whatever the number of matches behind it.
// ---------------------------------------------------------------------------
struct Solution {
    vector<double> lo, hi;
    vector<double> A;     // A[k] = mean over all states of h_k
    int sweeps = 0;
    double gapMean = 0, gapMax = 0;
};
static void solve(const WGraph& G, int rule, int E, const Classes& K, bool uniformSucc, int threads, int maxSweeps, double tol,
                  const vector<u32>& order, const vector<size_t>& levelStart, Solution& S) {
    const size_t N = K.frozen.size();
    const vector<u32>& rs = G.rs[rule];
    S.lo.assign(N, 0.0);
    S.hi.assign(N, 1.0);
    for (size_t i = 0; i < N; ++i) {
        if (K.frozen[i]) S.lo[i] = 1.0;
        if (K.cls[i] == 2) S.hi[i] = 0.0;
    }
    vector<double> tlo(N), thi(N);
    double* lo = S.lo.data();
    double* hi = S.hi.data();
    auto push = [&]() {
        for (int l = 1; l <= E; ++l) {
            const size_t a = levelStart[l], b = levelStart[l + 1];
#pragma omp parallel for num_threads(threads) schedule(static)
            for (size_t r = a; r < b; ++r) {
                const u32 i = order[r];
                const u32 x = G.soff[i], y = G.soff[i + 1];
                if (x == y) continue;
                double sa = 0, sb = 0;
                if (uniformSucc) {
                    for (u32 k = x; k < y; ++k) { sa += lo[G.sdat[k]]; sb += hi[G.sdat[k]]; }
                    lo[i] = sa / (double)(y - x);
                    hi[i] = sb / (double)(y - x);
                } else {
                    for (u32 k = x; k < y; ++k) { sa += G.swt[k] * lo[G.sdat[k]]; sb += G.swt[k] * hi[G.sdat[k]]; }
                    lo[i] = sa / (double)G.mtot[i];
                    hi[i] = sb / (double)G.mtot[i];
                }
            }
        }
    };
    auto means = [&](double& mlo, double& mhi, double& gmax) {
        long double a = 0, b = 0;
        double g = 0;
#pragma omp parallel for num_threads(threads) reduction(+ : a, b) reduction(max : g)
        for (size_t i = 0; i < N; ++i) {
            a += lo[i];
            b += hi[i];
            if (hi[i] - lo[i] > g) g = hi[i] - lo[i];
        }
        mlo = (double)(a / (long double)N);
        mhi = (double)(b / (long double)N);
        gmax = g;
    };
    S.A.clear();
    push();
    double mlo, mhi, gmax;
    means(mlo, mhi, gmax);
    S.A.push_back(mlo);
    S.sweeps = 0;
    while ((mhi - mlo > tol || gmax > 1000 * tol) && S.sweeps < maxSweeps) {
#pragma omp parallel for num_threads(threads) schedule(static)
        for (size_t i = 0; i < N; ++i)
            if (G.soff[i] == G.soff[i + 1]) { tlo[i] = lo[rs[i]]; thi[i] = hi[rs[i]]; }
#pragma omp parallel for num_threads(threads) schedule(static)
        for (size_t i = 0; i < N; ++i)
            if (G.soff[i] == G.soff[i + 1]) { lo[i] = tlo[i]; hi[i] = thi[i]; }
        push();
        means(mlo, mhi, gmax);
        S.A.push_back(mlo);
        ++S.sweeps;
    }
    S.gapMean = mhi - mlo;
    S.gapMax = gmax;
}

static void report(const WGraph& G, int E, int rule, const Classes& K, const Solution& S, bool uniformSucc, double seconds) {
    const size_t N = K.frozen.size();
    long double sumF = 0, sumCont = 0;
    map<int, pair<u64, long double>> byV;
    // distribution of f over the contingent states
    static const double edges[] = {1e-9, 1e-6, 1e-3, 0.01, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.99, 0.999, 1 - 1e-6, 1 - 1e-9, 2.0};
    const int NB = sizeof(edges) / sizeof(edges[0]);
    vector<u64> hist(NB, 0);
    double minCont = 1.0;   // the contingent state least likely to freeze
    for (size_t i = 0; i < N; ++i) {
        double f = 0.5 * (S.lo[i] + S.hi[i]);
        sumF += f;
        if (K.cls[i] == 1 && f < minCont) minCont = f;
        auto& bv = byV[G.nv[i]];
        ++bv.first;
        bv.second += f;
        if (K.cls[i] == 1) {
            sumCont += f;
            int b = 0;
            while (f >= edges[b]) ++b;
            ++hist[b];
        }
    }
    double F = (double)(sumF / (long double)N);
    // number of big bangs: P(B = 0) = A[0], P(B <= k) = A[k]
    long double meanB = 0;
    for (size_t k = 1; k < S.A.size(); ++k) meanB += (long double)k * (S.A[k] - S.A[k - 1]);
    printf("{\"E\": %d, \"rule\": \"%s\", \"convention\": \"%s\", \"states\": %zu, \"frozen_states\": %llu, \"doomed\": %llu, \"contingent\": %llu, \"immortal\": %llu",
           E, rule == 0 ? "sink" : "source", uniformSucc ? "uniform over successor states" : "uniform over matches", N, (unsigned long long)K.nFrozen,
           (unsigned long long)K.nDoomed, (unsigned long long)K.nContingent, (unsigned long long)K.nImmortal);
    printf(", \"sweeps\": %d, \"gap_mean\": %.3e, \"gap_max\": %.3e, \"seconds\": %.1f", S.sweeps, S.gapMean, S.gapMax, seconds);
    long double sumLo = 0, sumHi = 0;
    for (size_t i = 0; i < N; ++i) { sumLo += S.lo[i]; sumHi += S.hi[i]; }
    // with no immortal state every universe freezes with probability 1 (the bounds only close in the limit)
    printf(", \"p_freeze\": %.15f, \"p_freeze_lower\": %.15f, \"p_freeze_upper\": %.15f, \"p_recur_forever\": %.15f", K.nImmortal ? F : 1.0,
           (double)(sumLo / (long double)N), (double)(sumHi / (long double)N), K.nImmortal ? 1.0 - F : 0.0);
    printf(", \"can_reach_immortal\": %llu", (unsigned long long)K.nCanReach);
    printf(", \"contingent_mean_p_freeze\": %.15f, \"contingent_min_p_freeze\": %.15f, \"contingent_p_recur_below_1e-9\": %llu",
           K.nContingent ? (double)(sumCont / (long double)K.nContingent) : 0.0, K.nContingent ? minCont : 0.0, (unsigned long long)hist[NB - 1]);
    printf(", \"mean_big_bangs_given_freeze\": %.9f", F > 0 ? (double)(meanB / (long double)F) : 0.0);
    printf(", \"h\": [");
    size_t shown = min<size_t>(S.A.size(), 2001);
    for (size_t k = 0; k < shown; ++k) printf("%s%.15f", k ? ", " : "", S.A[k]);
    printf("], \"contingent_p_freeze_hist\": {\"upper_edges\": [");
    for (int b = 0; b < NB; ++b) printf("%s%.10g", b ? ", " : "", edges[b] > 1.5 ? 1.0 : edges[b]);
    printf("], \"counts\": [");
    for (int b = 0; b < NB; ++b) printf("%s%llu", b ? ", " : "", (unsigned long long)hist[b]);
    printf("]}, \"by_V\": {");
    bool first = true;
    for (auto& kv : byV) {
        printf("%s\"%d\": [%llu, %.12f]", first ? "" : ", ", kv.first, (unsigned long long)kv.second.first, (double)(kv.second.second / (long double)kv.second.first));
        first = false;
    }
    printf("}}\n");
    fflush(stdout);
}

// Probability, averaged over all starting states, of ever entering a set of
// states that no move leaves (uniform over matches). v is 1 on the set and 0
// elsewhere on entry; the same sweeps as in solve(), from below, continued
// until the mean stops growing (at least minSweeps of them). The caller
// checks that the shares of all closed classes add up to 1 - P(freeze).
static double reachShare(const WGraph& G, int rule, int E, vector<double>& v, int threads, int minSweeps, int maxSweeps, const vector<u32>& order,
                         const vector<size_t>& levelStart) {
    const size_t N = v.size();
    const vector<u32>& rs = G.rs[rule];
    vector<double> t(N);
    double* p = v.data();
    auto push = [&]() {
        for (int l = 1; l <= E; ++l) {
            const size_t a = levelStart[l], b = levelStart[l + 1];
#pragma omp parallel for num_threads(threads) schedule(static)
            for (size_t r = a; r < b; ++r) {
                const u32 i = order[r];
                const u32 x = G.soff[i], y = G.soff[i + 1];
                if (x == y) continue;
                double acc = 0;
                for (u32 k = x; k < y; ++k) acc += G.swt[k] * p[G.sdat[k]];
                p[i] = acc / (double)G.mtot[i];
            }
        }
    };
    auto mean = [&]() {
        long double acc = 0;
#pragma omp parallel for num_threads(threads) reduction(+ : acc)
        for (size_t i = 0; i < N; ++i) acc += p[i];
        return (double)(acc / (long double)N);
    };
    push();
    double last = mean();
    int quiet = 0;
    for (int it = 0; it < maxSweeps && (it < minSweeps || quiet < 5); ++it) {
#pragma omp parallel for num_threads(threads) schedule(static)
        for (size_t i = 0; i < N; ++i)
            if (G.soff[i] == G.soff[i + 1]) t[i] = p[rs[i]];
#pragma omp parallel for num_threads(threads) schedule(static)
        for (size_t i = 0; i < N; ++i)
            if (G.soff[i] == G.soff[i + 1]) p[i] = t[i];
        push();
        double m = mean();
        quiet = (m - last < 1e-15) ? quiet + 1 : 0;
        last = m;
    }
    return last;
}

// Closed classes among the immortal states: the sets a surviving universe is
// eventually confined to, and the share of all starting states each collects.
static void immortalClasses(const Layer& L, const WGraph& G, int E, int rule, const Classes& K, int threads, int minSweeps, int maxSweeps,
                            const vector<u32>& order, const vector<size_t>& levelStart) {
    const size_t N = K.frozen.size();
    const vector<u32>& rs = G.rs[rule];
    vector<u32> ids;
    for (size_t i = 0; i < N; ++i)
        if (K.cls[i] == 2) ids.push_back((u32)i);
    const int n = (int)ids.size();
    if (n == 0 || n > 20000) {
        printf("{\"E\": %d, \"rule\": \"%s\", \"analysis\": \"immortal closed classes\", \"immortal\": %d, \"closed_classes\": 0, \"sizes\": []}\n", E, rule == 0 ? "sink" : "source", n);
        return;
    }
    map<u32, int> pos;
    for (int k = 0; k < n; ++k) pos[ids[k]] = k;
    vector<vector<int>> out(n);
    for (int k = 0; k < n; ++k)
        forOut(G, rs, ids[k], [&](u32 t) {
            auto it = pos.find(t);
            if (it == pos.end()) die("an immortal state has a move to a state that can freeze");
            out[k].push_back(it->second);
        });
    // reachability by repeated squaring is overkill here: plain search from every state
    vector<vector<char>> reach(n, vector<char>(n, 0));
    for (int k = 0; k < n; ++k) {
        vector<int> st(1, k);
        reach[k][k] = 1;
        while (!st.empty()) {
            int x = st.back();
            st.pop_back();
            for (int y : out[x])
                if (!reach[k][y]) { reach[k][y] = 1; st.push_back(y); }
        }
    }
    // a state is recurrent when everything it reaches can reach it back
    vector<int> cid(n, -1);
    vector<int> sizes, verts, det, first;
    int inClosed = 0;
    for (int k = 0; k < n; ++k) {
        bool rec = true;
        for (int y = 0; y < n && rec; ++y)
            if (reach[k][y] && !reach[y][k]) rec = false;
        if (!rec || cid[k] >= 0) continue;
        int id = (int)sizes.size(), sz = 0, vmin = 99, vmax = 0;
        bool deterministic = true;
        for (int y = 0; y < n; ++y)
            if (reach[k][y]) {
                cid[y] = id;
                ++sz;
                vmin = min(vmin, (int)G.nv[ids[y]]);
                vmax = max(vmax, (int)G.nv[ids[y]]);
                if (out[y].size() != 1) deterministic = false;
            }
        sizes.push_back(sz);
        first.push_back(k);
        verts.push_back(vmin * 100 + vmax);
        det.push_back(deterministic);
        inClosed += sz;
    }
    printf("{\"E\": %d, \"rule\": \"%s\", \"analysis\": \"immortal closed classes\", \"immortal\": %d, \"in_closed_classes\": %d, \"closed_classes\": %zu, \"classes\": [",
           E, rule == 0 ? "sink" : "source", n, inClosed, sizes.size());
    double shareSum = 0;
    for (size_t c = 0; c < sizes.size(); ++c) {
        vector<double> v(N, 0.0);
        for (int y = 0; y < n; ++y)
            if (cid[y] == (int)c) v[ids[y]] = 1.0;
        double share = reachShare(G, rule, E, v, threads, minSweeps, maxSweeps, order, levelStart);
        shareSum += share;
        vector<double>().swap(v);
        printf("%s{\"size\": %d, \"vertices\": [%d, %d], \"single_path\": %s, \"share_of_all_universes\": %.15f, \"states\": [", c ? ", " : "", sizes[c],
               verts[c] / 100, verts[c] % 100, det[c] ? "true" : "false", share);
        // the states of the class; along the orbit when the class is a single path
        vector<int> list;
        if (det[c]) {
            int x = first[c];
            for (int q = 0; q < sizes[c]; ++q) { list.push_back(x); x = out[x][0]; }
        } else {
            for (int y = 0; y < n; ++y)
                if (cid[y] == (int)c) list.push_back(y);
        }
        for (size_t q = 0; q < list.size() && q < 64; ++q) {
            const u8* t = L.key(ids[list[q]]);
            printf("%s[", q ? ", " : "");
            for (int e = 0; e < E; ++e) printf("%s[%d, %d]", e ? ", " : "", t[2 * e], t[2 * e + 1]);
            printf("]");
        }
        printf("]}");
    }
    printf("], \"shares_sum\": %.15f}\n", shareSum);
    fflush(stdout);
}

// ---------------------------------------------------------------------------
// Simulation on labelled graphs: no states, no canonical forms, no chain.
// ---------------------------------------------------------------------------
// ===========================================================================
// Additions for the "deeper" round (everything below is new in ccc_deep.cpp).
// ===========================================================================
typedef unsigned __int128 u128;
static const int SCALE = 58;
static const u64 ONE = 1ULL << SCALE;      // fixed-point unit; 25 * ONE still fits in 64 bits

static string dec128(u128 x) {
    if (!x) return "0";
    string s;
    while (x) { s.push_back((char)('0' + (int)(x % 10))); x /= 10; }
    reverse(s.begin(), s.end());
    return s;
}

// ---------------------------------------------------------------------------
// Fixed-point certificate.
//   qz[s] / ONE  >=  P(the universe s never freezes)     (reaches an immortal state)
//   qf[s] / ONE  >=  P(the universe s freezes)
// Both are super-solutions of a hitting problem: 1 on the target, and at every
// other state at least the weighted mean of the values of its successors.
// A super-solution bounds the hitting probability from above (the hitting
// probability is the smallest non-negative solution). The two probabilities
// add up to one, so   1 - qf/ONE <= P(never freezes) <= qz/ONE.
// All arithmetic is in integers and rounds up, so the inequalities hold
// exactly and can be checked by substitution, state by state.
// dist[s] is the number of moves on a shortest path to a frozen state; it
// certifies that s is not immortal.
// ---------------------------------------------------------------------------
struct Cert {
    vector<u64> qz, qf;
    vector<u16> dist;
    int sweepsZ = 0, sweepsF = 0;
    u64 violations = 0;
};
static int certSweep(const WGraph& G, int E, int threads, int maxSweeps, const vector<u32>& order, const vector<size_t>& levelStart, vector<u64>& qv,
                     vector<u64>& tmp) {
    const size_t N = qv.size();
    const vector<u32>& rs = G.rs[0];
    u64* q = qv.data();
    auto push = [&]() -> u64 {
        u64 changed = 0;
        for (int l = 1; l <= E; ++l) {
            const size_t a = levelStart[l], b = levelStart[l + 1];
#pragma omp parallel for num_threads(threads) schedule(static) reduction(+ : changed)
            for (size_t r = a; r < b; ++r) {
                const u32 i = order[r];
                const u32 x = G.soff[i], y = G.soff[i + 1];
                if (x == y) continue;
                u64 s = 0;
                for (u32 k = x; k < y; ++k) s += (u64)G.swt[k] * q[G.sdat[k]];
                const u64 W = G.mtot[i];
                const u64 v = (s + (W - 1)) / W;
                if (v < q[i]) { q[i] = v; ++changed; }
            }
        }
        return changed;
    };
    push();
    int sweeps = 0;
    while (sweeps < maxSweeps) {
        u64 changed = 0;
#pragma omp parallel for num_threads(threads) schedule(static)
        for (size_t i = 0; i < N; ++i) tmp[i] = (G.soff[i] == G.soff[i + 1]) ? q[rs[i]] : 0;
#pragma omp parallel for num_threads(threads) schedule(static) reduction(+ : changed)
        for (size_t i = 0; i < N; ++i)
            if (G.soff[i] == G.soff[i + 1] && tmp[i] < q[i]) { q[i] = tmp[i]; ++changed; }
        changed += push();
        ++sweeps;
        if (!changed) break;
    }
    return sweeps;
}
static void certify(const WGraph& G, int E, const Classes& K, int threads, int maxSweeps, const vector<u32>& order, const vector<size_t>& levelStart, Cert& C) {
    const size_t N = K.frozen.size();
    const vector<u32>& rs = G.rs[0];
    for (size_t i = 0; i < N; ++i)
        if (G.mtot[i] > 25) die("more than 25 matches: the fixed-point sums could overflow");
    {
        vector<u8> reach(N);
        for (size_t i = 0; i < N; ++i) reach[i] = K.cls[i] == 2;
        closeBackward(G, rs, N, reach);
        C.qz.assign(N, 0);
        C.qf.assign(N, 0);
        for (size_t i = 0; i < N; ++i) {
            if (reach[i]) C.qz[i] = ONE;
            if (K.cls[i] != 2) C.qf[i] = ONE;
        }
    }
    {
        vector<u64> tmp(N);
        C.sweepsZ = certSweep(G, E, threads, maxSweeps, order, levelStart, C.qz, tmp);
        C.sweepsF = certSweep(G, E, threads, maxSweeps, order, levelStart, C.qf, tmp);
    }
    // shortest distance to a frozen state
    C.dist.assign(N, 0xFFFF);
    for (size_t i = 0; i < N; ++i)
        if (K.frozen[i]) C.dist[i] = 0;
    bool changed = true;
    int sw = 0;
    while (changed) {
        changed = false;
        ++sw;
        for (size_t ii = 0; ii < N; ++ii) {
            size_t i = (sw & 1) ? ii : N - 1 - ii;
            if (K.frozen[i] || K.cls[i] == 2) continue;
            u32 best = 0xFFFF;
            forOut(G, rs, i, [&](u32 t) { if (C.dist[t] < best) best = C.dist[t]; });
            if (best < 0xFFFE && best + 1 < C.dist[i]) { C.dist[i] = (u16)(best + 1); changed = true; }
        }
    }
    // the check, by substitution
    u64 bad = 0;
#pragma omp parallel for num_threads(threads) schedule(static) reduction(+ : bad)
    for (size_t i = 0; i < N; ++i) {
        const u32 x = G.soff[i], y = G.soff[i + 1];
        if (K.frozen[i]) { bad += C.qf[i] != ONE || C.dist[i] != 0; continue; }
        if (K.cls[i] == 2) {
            bool ok = C.qz[i] == ONE;
            forOut(G, rs, i, [&](u32 t) { if (K.cls[t] != 2) ok = false; });
            bad += !ok;
        } else {
            bool down = false;
            forOut(G, rs, i, [&](u32 t) { if (C.dist[t] < C.dist[i]) down = true; });
            bad += !down;
        }
        if (x == y) { bad += C.qz[i] < C.qz[rs[i]] || C.qf[i] < C.qf[rs[i]]; continue; }
        u64 sz = 0, sf = 0;
        for (u32 k = x; k < y; ++k) { sz += (u64)G.swt[k] * C.qz[G.sdat[k]]; sf += (u64)G.swt[k] * C.qf[G.sdat[k]]; }
        bad += (u64)G.mtot[i] * C.qz[i] < sz || (u64)G.mtot[i] * C.qf[i] < sf;
    }
    C.violations = bad;
}
static void reportCert(const Layer& L, const WGraph& G, int E, const Classes& K, const Cert& C, const string& dir, double seconds) {
    const size_t N = L.N;
    u128 sz = 0, sf = 0;
    u64 widest = 0, maxDist = 0;
    u64 minContingentF = ONE;
    for (size_t i = 0; i < N; ++i) {
        sz += C.qz[i];
        sf += C.qf[i];
        if (C.qz[i] + C.qf[i] < ONE) die("certificate bounds cross");
        widest = max(widest, C.qz[i] + C.qf[i] - ONE);
        if (K.cls[i] != 2) maxDist = max<u64>(maxDist, C.dist[i]);
        if (K.cls[i] == 1) minContingentF = min(minContingentF, C.qf[i]);
    }
    printf("{\"E\": %d, \"analysis\": \"certificate\", \"rule\": \"sink\", \"states\": %zu, \"scale_log2\": %d, \"sum_qz\": \"%s\", \"sum_qf\": \"%s\", "
           "\"sweeps_qz\": %d, \"sweeps_qf\": %d, \"violations\": %llu, \"widest_interval_units\": %llu, \"largest_distance_to_frozen\": %llu, "
           "\"smallest_qf_of_a_contingent_state\": %llu, \"seconds\": %.1f}\n",
           E, N, SCALE, dec128(sz).c_str(), dec128(sf).c_str(), C.sweepsZ, C.sweepsF, (unsigned long long)C.violations, (unsigned long long)widest,
           (unsigned long long)maxDist, (unsigned long long)minContingentF, seconds);
    fflush(stdout);
    if (dir.empty()) return;
    // records: key (2E bytes), flags (1: frozen, 2: immortal, 4: no match), dist (2 bytes), qz (8), qf (8), all little-endian
    string fn = dir + "/cert_E" + to_string(E) + ".bin";
    FILE* f = fopen(fn.c_str(), "wb");
    if (!f) die("cannot write certificate");
    const int W = L.W;
    vector<u8> rec(W + 19);
    for (size_t i = 0; i < N; ++i) {
        memcpy(rec.data(), L.key(i), W);
        rec[W] = (u8)((K.frozen[i] ? 1 : 0) | (K.cls[i] == 2 ? 2 : 0) | (matchless(G, i) ? 4 : 0));
        memcpy(rec.data() + W + 1, &C.dist[i], 2);
        memcpy(rec.data() + W + 3, &C.qz[i], 8);
        memcpy(rec.data() + W + 11, &C.qf[i], 8);
        fwrite(rec.data(), 1, rec.size(), f);
    }
    fclose(f);
    auto dump = [&](const char* name, const void* p, size_t bytes) {
        string g = dir + "/links_E" + to_string(E) + "." + name;
        FILE* h = fopen(g.c_str(), "wb");
        if (!h) die("cannot write links");
        fwrite(p, 1, bytes, h);
        fclose(h);
    };
    dump("soff", G.soff.data(), G.soff.size() * 4);
    dump("sdat", G.sdat.data(), G.sdat.size() * 4);
    dump("swt", G.swt.data(), G.swt.size());
    dump("rs", G.rs[0].data(), G.rs[0].size() * 4);
}

// ---------------------------------------------------------------------------
// Strongly connected classes of the undecided states (neither frozen nor
// immortal), by Tarjan's algorithm without recursion. comp[i] is the number of
// the class of i if that class has more than one state, NONE otherwise.
// ---------------------------------------------------------------------------
static u32 transientClasses(const WGraph& G, const Classes& K, size_t N, vector<u32>& comp, vector<u32>& compSize) {
    const vector<u32>& rs = G.rs[0];
    comp.assign(N, NONE);
    compSize.clear();
    vector<u32> idx(N, 0), low(N, 0), st;
    vector<u8> onst(N, 0);
    vector<pair<u32, u32>> call;
    u32 counter = 0;
    auto undecided = [&](u32 i) { return !K.frozen[i] && K.cls[i] != 2; };
    auto degree = [&](u32 i) -> u32 { u32 d = G.soff[i + 1] - G.soff[i]; return d ? d : 1; };
    auto target = [&](u32 i, u32 k) -> u32 { return G.soff[i] == G.soff[i + 1] ? rs[i] : G.sdat[G.soff[i] + k]; };
    for (u32 root = 0; root < N; ++root) {
        if (idx[root] || !undecided(root)) continue;
        call.push_back({root, 0});
        idx[root] = low[root] = ++counter;
        st.push_back(root);
        onst[root] = 1;
        while (!call.empty()) {
            u32 v = call.back().first;
            u32& k = call.back().second;
            if (k < degree(v)) {
                u32 w = target(v, k);
                ++k;
                if (!undecided(w)) continue;
                if (!idx[w]) {
                    idx[w] = low[w] = ++counter;
                    st.push_back(w);
                    onst[w] = 1;
                    call.push_back({w, 0});
                } else if (onst[w]) {
                    low[v] = min(low[v], idx[w]);
                }
            } else {
                call.pop_back();
                if (!call.empty()) { u32 p = call.back().first; low[p] = min(low[p], low[v]); }
                if (low[v] == idx[v]) {
                    size_t at = st.size();
                    while (st[at - 1] != v) --at;
                    --at;
                    u32 size = (u32)(st.size() - at);
                    if (size > 1) {
                        u32 id = (u32)compSize.size();
                        compSize.push_back(size);
                        for (size_t j = at; j < st.size(); ++j) comp[st[j]] = id;
                    }
                    for (size_t j = at; j < st.size(); ++j) onst[st[j]] = 0;
                    st.resize(at);
                }
            }
        }
    }
    return (u32)compSize.size();
}

// ---------------------------------------------------------------------------
// Perron roots. Q is the map "one big bang, then one aeon" on the undecided
// states without a match. Its spectral radius is the largest of the Perron
// roots of its strongly connected classes. For each class the root is bounded
// by the Collatz-Wielandt quotients of a positive vector x on the class:
//     min (Qx)_m / x_m  <=  root  <=  max (Qx)_m / x_m.
// x comes from a shifted power iteration; the two quotients are then computed
// once more with every operation rounded down, and once more rounded up, so
// the printed bounds are rigorous for the move data used.
// ---------------------------------------------------------------------------
struct Perron {
    vector<double> lo, hi;           // per class
    vector<u32> matchlessCount;
    vector<double> x;                // the vector, on the states without a match
    int iterations = 0;
};
static void perron(const WGraph& G, int E, size_t N, int threads, const vector<u32>& order, const vector<size_t>& levelStart, const vector<u32>& comp,
                   u32 nc, int maxIter, Perron& R) {
    const vector<u32>& rs = G.rs[0];
    vector<u32> ml;
    for (size_t i = 0; i < N; ++i)
        if (comp[i] != NONE && matchless(G, i)) ml.push_back((u32)i);
    R.matchlessCount.assign(nc, 0);
    for (u32 i : ml) ++R.matchlessCount[comp[i]];
    vector<double> y(N, 0.0), qx(ml.size());
    vector<double> x(ml.size(), 1.0);
    auto push = [&](int mode) {
        for (size_t j = 0; j < ml.size(); ++j) y[ml[j]] = x[j];
        for (int l = 1; l <= E; ++l) {
            const size_t a = levelStart[l], b = levelStart[l + 1];
#pragma omp parallel num_threads(threads)
            {
                if (mode) fesetround(mode);
#pragma omp for schedule(static)
                for (size_t r = a; r < b; ++r) {
                    const u32 i = order[r];
                    if (comp[i] == NONE) continue;
                    const u32 p = G.soff[i], q = G.soff[i + 1];
                    if (p == q) continue;
                    volatile double s = 0;
                    for (u32 k = p; k < q; ++k)
                        if (comp[G.sdat[k]] == comp[i]) s = s + (double)G.swt[k] * y[G.sdat[k]];
                    y[i] = s / (double)G.mtot[i];
                }
                if (mode) fesetround(FE_TONEAREST);
            }
        }
        for (size_t j = 0; j < ml.size(); ++j) {
            const u32 i = ml[j], t = rs[i];
            qx[j] = comp[t] == comp[i] ? y[t] : 0.0;
        }
    };
    vector<double> bmin(nc), bmax(nc), bnorm(nc);
    auto quotients = [&](int mode) {
        if (mode) fesetround(mode);
        fill(bmin.begin(), bmin.end(), 1e300);
        fill(bmax.begin(), bmax.end(), 0.0);
        for (size_t j = 0; j < ml.size(); ++j) {
            const u32 c = comp[ml[j]];
            volatile double r = qx[j] / x[j];
            if (r < bmin[c]) bmin[c] = r;
            if (r > bmax[c]) bmax[c] = r;
        }
        if (mode) fesetround(FE_TONEAREST);
    };
    R.iterations = 0;
    for (int it = 0; it < maxIter; ++it) {
        push(0);
        quotients(0);
        ++R.iterations;
        double best = 0;
        for (u32 c = 0; c < nc; ++c) best = max(best, bmin[c]);
        bool done = true;
        for (u32 c = 0; c < nc; ++c)
            if (bmax[c] >= 0.9 * best && bmax[c] - bmin[c] > 1e-13 * bmax[c]) done = false;   // the leading classes must have converged
        if (done) break;
        // x <- Qx + x / 2, scaled class by class
        fill(bnorm.begin(), bnorm.end(), 0.0);
        for (size_t j = 0; j < ml.size(); ++j) {
            x[j] = qx[j] + 0.5 * x[j];
            bnorm[comp[ml[j]]] = max(bnorm[comp[ml[j]]], x[j]);
        }
        for (size_t j = 0; j < ml.size(); ++j) x[j] /= bnorm[comp[ml[j]]];
    }
    push(FE_DOWNWARD);
    quotients(FE_DOWNWARD);
    R.lo = bmin;
    push(FE_UPWARD);
    quotients(FE_UPWARD);
    R.hi = bmax;
    R.x.assign(N, 0.0);
    for (size_t j = 0; j < ml.size(); ++j) R.x[ml[j]] = x[j];
}

// ---------------------------------------------------------------------------
// The population itself: start from a distribution over all states and follow
// it aeon by aeon. frozenAt[k] is the mass that freezes after exactly k big
// bangs, clockAt[k] the mass that is inside an immortal class at the end of
// aeon k for the first time, undecided[k] the rest. mu is the distribution of
// the undecided mass over the states without a match at the end.
// ---------------------------------------------------------------------------
struct Forward {
    vector<double> frozenAt, clockAt, undecided;
    vector<double> mu;
    double finalRatio = 0, residual = -1;
    int filters = 0;
};
// One aeon: push the mass g (on any states) down through the splices; what
// arrives on frozen or immortal states is counted and removed, the rest stays
// in g on the undecided states without a match.
static void settle(const WGraph& G, const Classes& K, int E, size_t N, const vector<u32>& order, const vector<size_t>& levelStart, vector<double>& g,
                   long double& fz, long double& im, long double& un) {
    for (int l = E; l >= 1; --l)
        for (size_t r = levelStart[l]; r < levelStart[l + 1]; ++r) {
            const u32 i = order[r];
            const u32 p = G.soff[i], q = G.soff[i + 1];
            if (p == q || g[i] == 0.0) continue;
            const double m = g[i] / (double)G.mtot[i];
            for (u32 k = p; k < q; ++k) g[G.sdat[k]] += m * (double)G.swt[k];
            g[i] = 0.0;
        }
    fz = im = un = 0;
    for (size_t i = 0; i < N; ++i) {
        if (g[i] == 0.0) continue;
        if (K.frozen[i]) { fz += g[i]; g[i] = 0.0; }
        else if (K.cls[i] == 2) { im += g[i]; g[i] = 0.0; }
        else un += g[i];
    }
}
// g (undecided, without a match) -> the same after one big bang and one aeon
static void bangAndSettle(const WGraph& G, const Classes& K, int E, size_t N, const vector<u32>& order, const vector<size_t>& levelStart, vector<double>& g,
                          vector<double>& scratch, long double& fz, long double& im, long double& un) {
    const vector<u32>& rs = G.rs[0];
    for (size_t i = 0; i < N; ++i) scratch[i] = 0.0;
    for (size_t i = 0; i < N; ++i)
        if (g[i] != 0.0) scratch[rs[i]] += g[i];
    g.swap(scratch);
    settle(G, K, E, N, order, levelStart, g, fz, im, un);
}
// roots: Perron roots of the other leading classes. After the plain steps the
// part of the distribution that still decays like one of them is removed by
// mu <- (mu Q - r mu) / (lead - r), which leaves the leading part unchanged.
static void forward(const WGraph& G, const Classes& K, int E, size_t N, const vector<u32>& order, const vector<size_t>& levelStart, vector<double>& g,
                    int steps, const vector<double>& roots, double lead, Forward& F) {
    F.frozenAt.clear();
    F.clockAt.clear();
    F.undecided.clear();
    vector<double> scratch(N, 0.0);
    long double fz, im, un;
    settle(G, K, E, N, order, levelStart, g, fz, im, un);
    F.frozenAt.push_back((double)fz); F.clockAt.push_back((double)im); F.undecided.push_back((double)un);
    for (int step = 1; step <= steps && un > 0; ++step) {
        bangAndSettle(G, K, E, N, order, levelStart, g, scratch, fz, im, un);
        F.frozenAt.push_back((double)fz); F.clockAt.push_back((double)im); F.undecided.push_back((double)un);
        if (un > 0 && un < 1e-200)
            for (size_t i = 0; i < N; ++i) g[i] *= 1e100;      // keep the numbers away from underflow; only ratios are used from here on
    }
    F.filters = 0;
    F.finalRatio = 0;
    F.residual = -1;
    if (un > 0) {
        vector<double> prev;
        for (double r : roots) {
            prev = g;
            bangAndSettle(G, K, E, N, order, levelStart, g, scratch, fz, im, un);
            for (size_t i = 0; i < N; ++i) {
                double v = (g[i] - r * prev[i]) / (lead - r);
                g[i] = v > 0 ? v : 0.0;
            }
            ++F.filters;
        }
        long double m0 = 0, m1 = 0, diff = 0;
        prev = g;
        for (size_t i = 0; i < N; ++i) m0 += prev[i];
        bangAndSettle(G, K, E, N, order, levelStart, g, scratch, fz, im, un);
        for (size_t i = 0; i < N; ++i) m1 += g[i];
        if (m0 > 0 && m1 > 0) {
            for (size_t i = 0; i < N; ++i) diff += fabsl((long double)g[i] / m1 - (long double)prev[i] / m0);
            F.finalRatio = (double)(m1 / m0);
            F.residual = (double)diff;
        }
    }
    F.mu = g;
}

// ---------------------------------------------------------------------------
// Mutual information between the starting state X (uniform over the classes)
// and the state S_k after k cycles (aeon, then restart; a frozen universe
// stays where it is). In bits.  I_k = H(S_k) - mean over x of H(S_k | X = x).
// ---------------------------------------------------------------------------
static void mutualInfo(const Layer& L, const WGraph& G, const Classes& K, int E, int threads, const vector<u32>& order, const vector<size_t>& levelStart,
                       int kmax) {
    const size_t N = L.N;
    const vector<u32>& rs = G.rs[0];
    // sparse rows: the distribution of the state after one cycle
    vector<vector<pair<u32, double>>> ends(N), row(N);
    {
        vector<double> acc(N, 0.0);
        vector<u32> touched;
        for (int l = 0; l <= E; ++l)
            for (size_t r = levelStart[l]; r < levelStart[l + 1]; ++r) {
                const u32 i = order[r];
                const u32 p = G.soff[i], q = G.soff[i + 1];
                if (p == q) { ends[i].push_back({i, 1.0}); continue; }
                touched.clear();
                for (u32 k = p; k < q; ++k) {
                    const double w = (double)G.swt[k] / (double)G.mtot[i];
                    for (auto& e : ends[G.sdat[k]]) {
                        if (acc[e.first] == 0.0) touched.push_back(e.first);
                        acc[e.first] += w * e.second;
                    }
                }
                sort(touched.begin(), touched.end());
                for (u32 t : touched) { ends[i].push_back({t, acc[t]}); acc[t] = 0.0; }
            }
        for (size_t i = 0; i < N; ++i) {
            touched.clear();
            for (auto& e : ends[i]) {
                const u32 t = rs[e.first];
                if (acc[t] == 0.0) touched.push_back(t);
                acc[t] += e.second;
            }
            sort(touched.begin(), touched.end());
            for (u32 t : touched) { row[i].push_back({t, acc[t]}); acc[t] = 0.0; }
        }
    }
    vector<long double> hcond(kmax + 1, 0.0L);
    vector<vector<double>> marg(kmax + 1, vector<double>(N, 0.0));
    vector<long double> frozenMass(kmax + 1, 0.0L);
#pragma omp parallel num_threads(threads)
    {
        vector<double> acc(N, 0.0);
        vector<u32> touched;
        vector<pair<u32, double>> p, pn;
        vector<long double> hloc(kmax + 1, 0.0L), fzloc(kmax + 1, 0.0L);
        vector<vector<double>> mloc(kmax + 1, vector<double>(N, 0.0));
#pragma omp for schedule(dynamic, 64)
        for (size_t xi = 0; xi < N; ++xi) {
            p = row[xi];
            for (int k = 1; k <= kmax; ++k) {
                long double h = 0;
                for (auto& e : p) {
                    h -= (long double)e.second * log2l((long double)e.second);
                    mloc[k][e.first] += e.second;
                    if (K.frozen[e.first]) fzloc[k] += e.second;
                }
                hloc[k] += h;
                if (k == kmax) break;
                touched.clear();
                for (auto& e : p)
                    for (auto& f : row[e.first]) {
                        if (acc[f.first] == 0.0) touched.push_back(f.first);
                        acc[f.first] += e.second * f.second;
                    }
                pn.clear();
                for (u32 t : touched) { pn.push_back({t, acc[t]}); acc[t] = 0.0; }
                p.swap(pn);
            }
        }
#pragma omp critical
        for (int k = 1; k <= kmax; ++k) {
            hcond[k] += hloc[k];
            frozenMass[k] += fzloc[k];
            for (size_t i = 0; i < N; ++i) marg[k][i] += mloc[k][i];
        }
    }
    printf("{\"E\": %d, \"analysis\": \"mutual information\", \"rule\": \"sink\", \"start\": \"uniform over classes\", \"states\": %zu, \"bits_at_start\": %.12f, "
           "\"bits_after_k_cycles\": [", E, N, log2((double)N));
    vector<double> hs(kmax + 1, 0.0);
    for (int k = 1; k <= kmax; ++k) {
        long double h = 0;
        for (size_t i = 0; i < N; ++i)
            if (marg[k][i] > 0) { long double q = (long double)marg[k][i] / (long double)N; h -= q * log2l(q); }
        hs[k] = (double)h;
        printf("%s%.12f", k > 1 ? ", " : "", (double)(h - hcond[k] / (long double)N));
    }
    printf("], \"entropy_of_state_after_k_cycles\": [");
    for (int k = 1; k <= kmax; ++k) printf("%s%.12f", k > 1 ? ", " : "", hs[k]);
    printf("], \"frozen_after_k_cycles\": [");
    for (int k = 1; k <= kmax; ++k) printf("%s%.12f", k > 1 ? ", " : "", (double)(frozenMass[k] / (long double)N));
    printf("]}\n");
    fflush(stdout);
}

// ---------------------------------------------------------------------------
// A random labelled multigraph: E arrows thrown one after another on n
// labelled points, tail and head uniform and independent (loops allowed).
// The class c then has probability  a(c) * n (n-1) ... (n-V+1) / n^(2E),
// where V is its number of vertices and a(c) is the number of ways to build c
// arrow by arrow with the vertices named in order of first appearance; a(c)
// is E! divided by the number of symmetries of c that also permute parallel
// arrows. a(c) is accumulated during the enumeration (every extension of
// every parent is tried exactly once there).
// ---------------------------------------------------------------------------
static long double labelledWeight(u64 a, int V, int n, int E) {
    if (V > n) return 0.0L;
    long double w = (long double)a;
    for (int j = 0; j < V; ++j) w *= (long double)(n - j);
    for (int j = 0; j < 2 * E; ++j) w /= (long double)n;
    return w;
}
static void labelled(const Layer& L, const WGraph& G, int E, const Classes& K, const Cert& C, const vector<u64>& aw, const vector<int>& ns) {
    const size_t N = L.N;
    // exact check of the weights: sum over classes of a(c) n(n-1)...(n-V+1) = n^(2E)
    bool ok = true;
    for (int n = 1; n <= 20; ++n) {
        u128 total = 0, want = 1;
        for (int j = 0; j < 2 * E; ++j) want *= (u128)n;
        for (size_t i = 0; i < N; ++i) {
            int V = G.nv[i];
            if (V > n) continue;
            u128 w = aw[i];
            for (int j = 0; j < V; ++j) w *= (u128)(n - j);
            total += w;
        }
        if (total != want) ok = false;
    }
    u64 amax = 0;
    u128 asum = 0;
    for (size_t i = 0; i < N; ++i) { amax = max(amax, aw[i]); asum += aw[i]; }
    printf("{\"E\": %d, \"analysis\": \"labelled measure\", \"rule\": \"sink\", \"weights_sum_to_n_power_2E_for_n_1_to_20\": %s, \"sum_of_a\": \"%s\", \"largest_a\": %llu, "
           "\"rows\": [", E, ok ? "true" : "false", dec128(asum).c_str(), (unsigned long long)amax);
    bool first = true;
    for (int n : ns) {
        long double tot = 0, pz_hi = 0, pz_lo = 0, pFrozen = 0, pDoomed = 0, pCont = 0, pImm = 0, meanV = 0;
        for (size_t i = 0; i < N; ++i) {
            long double w = labelledWeight(aw[i], G.nv[i], n, E);
            if (w == 0) continue;
            tot += w;
            pz_hi += w * ((long double)C.qz[i] / (long double)ONE);
            pz_lo += w * ((long double)(ONE - C.qf[i]) / (long double)ONE);
            meanV += w * G.nv[i];
            if (K.frozen[i]) pFrozen += w;
            if (K.cls[i] == 0) pDoomed += w;
            else if (K.cls[i] == 1) pCont += w;
            else pImm += w;
        }
        printf("%s{\"n\": %d, \"total\": %.15Lf, \"p_never_freezes_lower\": %.15Le, \"p_never_freezes_upper\": %.15Le, \"p_starts_frozen\": %.12Lf, "
               "\"doomed\": %.12Lf, \"contingent\": %.12Lf, \"immortal\": %.6Le, \"mean_vertices\": %.6Lf}",
               first ? "" : ", ", n, tot, pz_lo, pz_hi, pFrozen, pDoomed, pCont, pImm, meanV);
        first = false;
    }
    printf("]}\n");
    fflush(stdout);
}

static void printSeries(const char* name, const vector<double>& v, int limit) {
    printf("\"%s\": [", name);
    for (int k = 0; k < (int)v.size() && k < limit; ++k) printf("%s%.15e", k ? ", " : "", v[k]);
    printf("]");
}
static void reportForward(const Layer& L, const WGraph& G, int E, const Forward& F, const char* start, const vector<u32>* comp, u32 topClass,
                          bool withQsd) {
    const size_t N = L.N;
    const int K = (int)F.undecided.size();
    printf("{\"E\": %d, \"analysis\": \"population\", \"rule\": \"sink\", \"start\": \"%s\", \"aeons\": %d, ", E, start, K);
    printSeries("frozen_after_exactly_k_big_bangs", F.frozenAt, 81);
    printf(", ");
    printSeries("in_a_clock_first_seen_at_end_of_aeon_k", F.clockAt, 81);
    printf(", ");
    printSeries("undecided_after_aeon_k", F.undecided, 81);
    double last = K >= 2 && F.undecided[K - 2] > 0 ? F.undecided[K - 1] / F.undecided[K - 2] : 0;
    double prev = K >= 3 && F.undecided[K - 3] > 0 ? F.undecided[K - 2] / F.undecided[K - 3] : 0;
    long double fz = 0, im = 0;
    for (double v : F.frozenAt) fz += v;
    for (double v : F.clockAt) im += v;
    printf(", \"frozen_total\": %.15Lf, \"in_a_clock_total\": %.15Le, \"undecided_left\": %.6e, \"last_ratio\": %.15f, \"ratio_before\": %.15f", fz, im,
           K ? F.undecided[K - 1] : 0.0, last, prev);
    long double qtot = 0;
    for (size_t i = 0; i < N; ++i) qtot += F.mu[i];
    if (withQsd && qtot > 0) {
        const long double tot = qtot;
        printf(", \"other_roots_removed\": %d, \"ratio_after_removal\": %.15f, \"change_in_one_more_step\": %.3e", F.filters, F.finalRatio, F.residual);
        vector<pair<double, u32>> top;
        long double ent = 0, inTop = 0, sq = 0;
        vector<long double> byV(2 * E + 1, 0.0L), byLoops(E + 1, 0.0L);
        size_t support = 0;
        for (size_t i = 0; i < N; ++i) {
            if (F.mu[i] <= 0) continue;
            const long double q = F.mu[i] / tot;
            ++support;
            ent -= q * log2l(q);
            sq += q * q;
            byV[G.nv[i]] += q;
            byLoops[G.loops[i]] += q;
            if (comp && (*comp)[i] == topClass) inTop += q;
            top.push_back({(double)q, (u32)i});
        }
        size_t keep = min<size_t>(8, top.size());
        partial_sort(top.begin(), top.begin() + keep, top.end(), [](const pair<double, u32>& a, const pair<double, u32>& b) { return a.first > b.first; });
        printf(", \"quasi_stationary\": {\"support\": %zu, \"entropy_bits\": %.9Lf, \"effective_number_of_states\": %.6Lf, \"share_inside_the_leading_class\": %.12Lf, "
               "\"by_vertices\": {", support, ent, 1.0L / sq, inTop);
        bool f1 = true;
        for (int v = 0; v <= 2 * E; ++v)
            if (byV[v] > 0) { printf("%s\"%d\": %.9Lf", f1 ? "" : ", ", v, byV[v]); f1 = false; }
        printf("}, \"by_loops\": {");
        f1 = true;
        for (int v = 0; v <= E; ++v)
            if (byLoops[v] > 0) { printf("%s\"%d\": %.9Lf", f1 ? "" : ", ", v, byLoops[v]); f1 = false; }
        printf("}, \"top\": [");
        for (size_t j = 0; j < keep; ++j) {
            const u8* k = L.key(top[j].second);
            printf("%s{\"share\": %.9f, \"edges\": [", j ? ", " : "", top[j].first);
            for (int e = 0; e < E; ++e) printf("%s[%d, %d]", e ? ", " : "", k[2 * e], k[2 * e + 1]);
            printf("]}");
        }
        printf("]}");
    }
    printf("}\n");
    fflush(stdout);
}

static inline u64 splitmix(u64& x) {
    u64 z = (x += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static void simulate(const Layer& L, u64 samples, int cycles, u64 seed, int threads, int labelN = 0) {
    const int E = L.E;
    const size_t N = L.N;
    vector<u64> total(cycles + 2, 0);     // total[k] = universes with exactly k big bangs; total[cycles + 1] = more than `cycles`
#pragma omp parallel num_threads(threads)
    {
        vector<u64> local(cycles + 2, 0);
#ifdef _OPENMP
        const u64 thread = (u64)omp_get_thread_num();
#else
        const u64 thread = 0;
#endif
        // One stream per (seed, thread, E), started at a hash of the three.
        // (Starting at seed * constant would make the streams of two seeds one
        // sequence shifted by a few steps, and their samples nearly the same.)
        u64 hs = seed;
        u64 ht = splitmix(hs) ^ (0xD1342543DE82EF95ULL * (thread + 1)) ^ (0xAF251AF3B0F025B5ULL * (u64)E);
        u64 rng = splitmix(ht);
        // static: for a given seed and number of threads the result is reproducible
#pragma omp for schedule(static)
        for (u64 it = 0; it < samples; ++it) {
            int ex[MAXE], ey[MAXE];
            if (labelN) {
                for (int k = 0; k < E; ++k) { ex[k] = (int)(splitmix(rng) % (u64)labelN); ey[k] = (int)(splitmix(rng) % (u64)labelN); }
            } else {
                const u8* s = L.key((size_t)(splitmix(rng) % N));
                for (int k = 0; k < E; ++k) { ex[k] = s[2 * k]; ey[k] = s[2 * k + 1]; }
            }
            int bangs = 0;
            while (true) {
                int mi[MAXE * MAXE], mj[MAXE * MAXE], nm = 0;
                for (int i = 0; i < E; ++i) {
                    if (ex[i] != ey[i]) continue;
                    for (int j = 0; j < E; ++j)
                        if (ex[j] != ey[j] && ex[j] != ex[i] && ey[j] != ex[i]) { mi[nm] = i; mj[nm] = j; ++nm; }
                }
                if (nm) {
                    int r = (int)(splitmix(rng) % (u64)nm);
                    int i = mi[r], j = mj[r];
                    int a = ex[i], b = ex[j], c = ey[j];
                    ex[i] = a; ey[i] = b;      // a -> b
                    ex[j] = c; ey[j] = a;      // c -> a
                    continue;
                }
                int od[MAXV] = {0};
                for (int k = 0; k < E; ++k)
                    if (ex[k] != ey[k]) ++od[ex[k]];
                bool changed = false;
                for (int k = 0; k < E; ++k)
                    if (ex[k] != ey[k] && od[ey[k]] == 0) { ex[k] = ey[k]; changed = true; }
                if (!changed) { ++local[bangs]; break; }
                if (++bangs > cycles) { ++local[cycles + 1]; break; }
            }
        }
#pragma omp critical
        for (int k = 0; k < cycles + 2; ++k) total[k] += local[k];
    }
    printf("{\"E\": %d, \"analysis\": \"simulation\", \"rule\": \"sink\", \"start\": \"%s\", \"labelled_points\": %d, \"samples\": %llu, \"cycles\": %d, \"seed\": %llu, \"threads\": %d, \"big_bangs\": [", E,
           labelN ? "labelled multigraph" : "uniform over classes", labelN, (unsigned long long)samples, cycles, (unsigned long long)seed, threads);
    for (int k = 0; k <= cycles; ++k) printf("%s%llu", k ? ", " : "", (unsigned long long)total[k]);
    printf("], \"more\": %llu}\n", (unsigned long long)total[cycles + 1]);
    fflush(stdout);
}

int main(int argc, char** argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s MAX_E [--min-e K] [--threads T] [--source-check] [--dump DIR] [--dump-max-e E] [--tol X] [--max-sweeps M]\n"
                        "       %s --simulate E SAMPLES [--min-e K] [--cycles C] [--seed S] [--threads T]\n", argv[0], argv[0]);
        return 1;
    }
    bool sim = string(argv[1]) == "--simulate";
    int maxE = atoi(argv[sim ? 2 : 1]), minE = sim ? atoi(argv[2]) : 2, threads = 2, maxSweeps = 200000, cycles = 200;
    u64 samples = sim && argc > 3 ? strtoull(argv[3], nullptr, 10) : 0, seed = 1;
    double tol = 1e-13;
    bool sourceCheck = false, deep = false, skipOld = false;
    int dumpMaxE = 7, certDumpMaxE = 10, infoMaxE = 7, infoK = 40, forwardSteps = 300, perronIter = 400, certSweeps = 5000, simLabelN = 0;
    string dumpDir, certDir;
    vector<int> labelNs = {3, 4, 5, 6, 8, 10, 12, 15, 20, 30, 50, 100}, forwardLabelNs;
    for (int i = sim ? 4 : 2; i < argc; ++i) {
        string a = argv[i];
        if (a == "--min-e" && i + 1 < argc) minE = atoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = atoi(argv[++i]);
        else if (a == "--source-check") sourceCheck = true;
        else if (a == "--dump" && i + 1 < argc) dumpDir = argv[++i];
        else if (a == "--dump-max-e" && i + 1 < argc) dumpMaxE = atoi(argv[++i]);
        else if (a == "--tol" && i + 1 < argc) tol = atof(argv[++i]);
        else if (a == "--max-sweeps" && i + 1 < argc) maxSweeps = atoi(argv[++i]);
        else if (a == "--cycles" && i + 1 < argc) cycles = atoi(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = strtoull(argv[++i], nullptr, 10);
        else if (a == "--deep") deep = true;
        else if (a == "--skip-old") skipOld = true;
        else if (a == "--cert-dir" && i + 1 < argc) certDir = argv[++i];
        else if (a == "--cert-dump-max-e" && i + 1 < argc) certDumpMaxE = atoi(argv[++i]);
        else if (a == "--info-max-e" && i + 1 < argc) infoMaxE = atoi(argv[++i]);
        else if (a == "--info-k" && i + 1 < argc) infoK = atoi(argv[++i]);
        else if (a == "--forward-steps" && i + 1 < argc) forwardSteps = atoi(argv[++i]);
        else if (a == "--perron-iter" && i + 1 < argc) perronIter = atoi(argv[++i]);
        else if (a == "--forward-labelled" && i + 1 < argc) forwardLabelNs.push_back(atoi(argv[++i]));
        else if (a == "--labelled" && i + 1 < argc) simLabelN = atoi(argv[++i]);
        else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 1; }
    }
    if (maxE < 1 || maxE > MAXE) die("E out of range");
    if (sim && minE < 2) minE = 2;
    if (simLabelN < 0 || simLabelN > MAXV) die("--labelled N needs 1 <= N <= 24");
    Layer prev;
    prev.E = 0; prev.W = 0; prev.N = 1;
    vector<u64> awPrev(1, 1), awCur;
    for (int E = 1; E <= maxE; ++E) {
        double t0 = now();
        Layer cur;
        u64 calls = 0;
        enumerate(prev, cur, threads, calls, deep ? &awPrev : nullptr, deep ? &awCur : nullptr);
        vector<u8>().swap(prev.data);
        vector<u32>().swap(prev.table);
        const size_t N = cur.N;
        fprintf(stderr, "[E=%d] %zu states, enumeration %.1f s\n", E, N, now() - t0);
        if (E >= minE && sim) {
            t0 = now();
            simulate(cur, samples, cycles, seed, threads, simLabelN);
            fprintf(stderr, "[E=%d] simulation %.1f s\n", E, now() - t0);
        } else if (E >= minE) {
            t0 = now();
            WGraph G;
            buildWGraph(cur, G, threads);
            fprintf(stderr, "[E=%d] weighted move data %.1f s (%zu links)\n", E, now() - t0, G.sdat.size());
            // states by number of loops; every splice removes exactly one loop
            vector<size_t> levelStart(E + 2, 0);
            for (size_t i = 0; i < N; ++i) ++levelStart[G.loops[i] + 1];
            for (int l = 0; l <= E; ++l) levelStart[l + 1] += levelStart[l];
            vector<u32> order(N);
            {
                vector<size_t> at(levelStart.begin(), levelStart.end() - 1);
                for (size_t i = 0; i < N; ++i) order[at[G.loops[i]]++] = (u32)i;
            }
            for (size_t i = 0; i < N; ++i)
                for (u32 k = G.soff[i]; k < G.soff[i + 1]; ++k)
                    if (G.loops[G.sdat[k]] + 1 != G.loops[i]) die("a splice did not remove exactly one loop");
            t0 = now();
            Classes K;
            classify(G, 0, N, K);
            fprintf(stderr, "[E=%d] classes %.1f s\n", E, now() - t0);
            if (!skipOld) {
            t0 = now();
            Solution S;
            solve(G, 0, E, K, false, threads, maxSweeps, tol, order, levelStart, S);
            report(G, E, 0, K, S, false, now() - t0);
            fprintf(stderr, "[E=%d] chain solved in %d sweeps, %.1f s (gap %.2e)\n", E, S.sweeps, now() - t0, S.gapMean);
            if (!dumpDir.empty() && E <= dumpMaxE) {
                string fn = dumpDir + "/pfreeze_E" + to_string(E) + ".bin";
                FILE* f = fopen(fn.c_str(), "wb");
                if (!f) die("cannot write dump");
                vector<double> mid(N);
                for (size_t i = 0; i < N; ++i) mid[i] = 0.5 * (S.lo[i] + S.hi[i]);
                fwrite(mid.data(), sizeof(double), N, f);
                fclose(f);
            }
            immortalClasses(cur, G, E, 0, K, threads, S.sweeps, maxSweeps, order, levelStart);
            if (sourceCheck) {
                // the source rule is the mirror image: f_source(mirror(s)) must equal f_sink(s)
                Classes K1;
                classify(G, 1, N, K1);
                Solution S1;
                solve(G, 1, E, K1, false, threads, maxSweeps, tol, order, levelStart, S1);
                double worst = 0;
                for (size_t i = 0; i < N; ++i) {
                    double a = 0.5 * (S.lo[i] + S.hi[i]), b = 0.5 * (S1.lo[G.mir[i]] + S1.hi[G.mir[i]]);
                    worst = max(worst, fabs(a - b));
                }
                long double sf = 0;
                for (size_t i = 0; i < N; ++i) sf += 0.5 * (S1.lo[i] + S1.hi[i]);
                printf("{\"E\": %d, \"analysis\": \"mirror check\", \"p_freeze_source\": %.15f, \"largest_difference_f_source_of_mirror_vs_f_sink\": %.3e}\n", E,
                       (double)(sf / (long double)N), worst);
                fflush(stdout);
            }
            {
                Solution S2;
                t0 = now();
                solve(G, 0, E, K, true, threads, maxSweeps, tol, order, levelStart, S2);
                report(G, E, 0, K, S2, true, now() - t0);
            }
            }
            if (deep) {
                vector<u32>().swap(G.mir);
                vector<u32>().swap(G.rs[1]);
                t0 = now();
                Cert C;
                certify(G, E, K, threads, certSweeps, order, levelStart, C);
                reportCert(cur, G, E, K, C, E <= certDumpMaxE ? certDir : string(), now() - t0);
                fprintf(stderr, "[E=%d] certificate %.1f s (%d and %d sweeps, %llu violations)\n", E, now() - t0, C.sweepsZ, C.sweepsF,
                        (unsigned long long)C.violations);
                labelled(cur, G, E, K, C, awCur, labelNs);
                { Cert empty; C.dist.swap(empty.dist); }
                t0 = now();
                vector<u32> comp, compSize;
                u32 nc = transientClasses(G, K, N, comp, compSize);
                u32 top = NONE;
                vector<double> otherRoots;
                double leadRoot = 0;
                printf("{\"E\": %d, \"analysis\": \"undecided classes\", \"rule\": \"sink\", \"classes_with_more_than_one_state\": %u", E, nc);
                if (nc) {
                    Perron R;
                    perron(G, E, N, threads, order, levelStart, comp, nc, perronIter, R);
                    vector<u32> ord(nc);
                    iota(ord.begin(), ord.end(), 0u);
                    sort(ord.begin(), ord.end(), [&](u32 a, u32 b) { return R.hi[a] > R.hi[b]; });
                    top = ord[0];
                    leadRoot = 0.5 * (R.lo[top] + R.hi[top]);
                    for (u32 j = 1; j < nc; ++j) {
                        const double r = 0.5 * (R.lo[ord[j]] + R.hi[ord[j]]);
                        if (r >= 0.9 * leadRoot && R.hi[ord[j]] - R.lo[ord[j]] <= 1e-11 * r) otherRoots.push_back(r);
                    }
                    double lo = 0, hi = 0;
                    u64 inClasses = 0;
                    for (u32 c = 0; c < nc; ++c) { lo = max(lo, R.lo[c]); hi = max(hi, R.hi[c]); inClasses += compSize[c]; }
                    printf(", \"states_in_them\": %llu, \"iterations\": %d, \"spectral_radius_lower\": %.17g, \"spectral_radius_upper\": %.17g, \"classes\": [",
                           (unsigned long long)inClasses, R.iterations, lo, hi);
                    for (u32 j = 0; j < nc && j < 12; ++j) {
                        u32 c = ord[j];
                        printf("%s{\"states\": %u, \"without_a_match\": %u, \"root_lower\": %.17g, \"root_upper\": %.17g}", j ? ", " : "", compSize[c],
                               R.matchlessCount[c], R.lo[c], R.hi[c]);
                    }
                    printf("]");
                }
                printf(", \"seconds\": %.1f}\n", now() - t0);
                fflush(stdout);
                fprintf(stderr, "[E=%d] undecided classes and Perron roots %.1f s\n", E, now() - t0);
                t0 = now();
                {
                    vector<double> g(N, 1.0 / (double)N);
                    Forward F;
                    forward(G, K, E, N, order, levelStart, g, forwardSteps, otherRoots, leadRoot, F);
                    reportForward(cur, G, E, F, "uniform over classes", &comp, top, true);
                }
                for (int n : forwardLabelNs) {
                    vector<double> g(N);
                    for (size_t i = 0; i < N; ++i) g[i] = (double)labelledWeight(awCur[i], G.nv[i], n, E);
                    Forward F;
                    forward(G, K, E, N, order, levelStart, g, min(forwardSteps, 300), otherRoots, leadRoot, F);
                    string name = "labelled multigraph on " + to_string(n) + " points";
                    reportForward(cur, G, E, F, name.c_str(), &comp, top, true);
                }
                fprintf(stderr, "[E=%d] population %.1f s\n", E, now() - t0);
                if (E <= infoMaxE) {
                    t0 = now();
                    mutualInfo(cur, G, K, E, threads, order, levelStart, infoK);
                    fprintf(stderr, "[E=%d] mutual information %.1f s\n", E, now() - t0);
                }
            }
        }
        awPrev.swap(awCur);
        prev = std::move(cur);
    }
    return 0;
}
