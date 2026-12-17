// audit.cpp -- independent re-derivation of the crossover-map results.
//
// Written on 2026-12-16 for an audit of CCC_CROSSOVER.md, from the definitions
// in that note and in ccc_crossover.py (the Python reference), WITHOUT reading
// or reusing the code of ccc_fast.cpp. Different data layout (flat byte
// states), different canonical-form search (depth-first individualisation
// with forced row refinement and automorphism back-jumping), fixpoint sweeps
// instead of reverse graphs for the all-orders classification.
//
// Build:  g++ -O3 -march=native -fopenmp -std=c++17 -o audit audit.cpp
// Usage:  ./audit MAX_E [--min-e K] [--threads T] [--mirror-min] [--live]
//                 [--endings-full] [--brute CAP] [--dump DIR] [--sample K]
//                 [--no-source-classes] [--loops-count]
// Output: one JSON object per line on stdout; progress on stderr.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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
static const u32 MULTI = 0xFFFFFFFEu;
// --loops-count: variant in which a vertex's own loops count as outgoing and incoming edges
// when the restart rules look for sinks and sources (the other reading of the prose, audit finding F1)
static bool LOOPS_COUNT = false;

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

// Reference: the definition itself, every permutation inside each class.
// Returns false (and does nothing) when there are more than cap permutations.
static bool bruteCanon(const u8* in, int E, u8* out, double cap) {
    int id[MAXV];
    for (int i = 0; i < MAXV; ++i) id[i] = -1;
    int n = 0;
    int ex[MAXE], ey[MAXE];
    for (int k = 0; k < E; ++k) {
        for (int h = 0; h < 2; ++h) {
            int lab = in[2 * k + h];
            if (id[lab] < 0) id[lab] = n++;
        }
        ex[k] = id[in[2 * k]];
        ey[k] = id[in[2 * k + 1]];
    }
    int so[MAXV] = {0}, si[MAXV] = {0}, sl[MAXV] = {0};
    for (int k = 0; k < E; ++k) {
        if (ex[k] == ey[k]) ++sl[ex[k]];
        else { ++so[ex[k]]; ++si[ey[k]]; }
    }
    vector<int> vs(n);
    iota(vs.begin(), vs.end(), 0);
    auto key = [&](int a) { return make_tuple(so[a], si[a], sl[a]); };
    sort(vs.begin(), vs.end(), [&](int a, int b) { return key(a) < key(b) || (key(a) == key(b) && a < b); });
    vector<pair<int, int>> ranges;
    double count = 1;
    for (int lo = 0; lo < n;) {
        int hi = lo + 1;
        while (hi < n && key(vs[hi]) == key(vs[lo])) ++hi;
        ranges.push_back({lo, hi});
        for (int f = 2; f <= hi - lo; ++f) count *= f;
        lo = hi;
    }
    if (count > cap) return false;
    u8 bestv[2 * MAXE];
    bool have = false;
    pair<u8, u8> ed[16];
    int mp[MAXV];
    while (true) {
        for (int p = 0; p < n; ++p) mp[vs[p]] = p;
        for (int k = 0; k < E; ++k) ed[k] = {(u8)mp[ex[k]], (u8)mp[ey[k]]};
        sort(ed, ed + E);
        u8 c[2 * MAXE];
        for (int k = 0; k < E; ++k) { c[2 * k] = ed[k].first; c[2 * k + 1] = ed[k].second; }
        if (!have || memcmp(c, bestv, 2 * E) < 0) { memcpy(bestv, c, 2 * E); have = true; }
        size_t r = 0;
        for (; r < ranges.size(); ++r)
            if (next_permutation(vs.begin() + ranges[r].first, vs.begin() + ranges[r].second)) break;
        if (r == ranges.size()) break;
    }
    if (E > 0) memcpy(out, bestv, 2 * E);
    return true;
}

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
static void enumerate(const Layer& P, Layer& L, int threads, u64& canonCalls) {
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
                    }
                }
            }
            callsTotal += cz.calls;
        }
        for (auto& buf : bufs)
            for (size_t o = 0; o < buf.size(); o += L.W) L.insert(buf.data() + o);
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
    vector<u32>().swap(idx);
    size_t cap2 = 1024;
    while (cap2 < 2 * L.N + 16) cap2 <<= 1;
    L.rebuild(cap2);
}

// ---------------------------------------------------------------------------
// Move data: splice successors (CSR, ascending), mirror image, reseeds
// ---------------------------------------------------------------------------
struct Graph {
    vector<u32> soff, sdat, rsink, rsource, mir;
};
static inline bool matchless(const Graph& G, size_t i) { return G.soff[i] == G.soff[i + 1]; }

static void buildGraph(const Layer& L, Graph& G, int threads, u64& canonCalls) {
    const size_t N = L.N;
    const int E = L.E;
    G.soff.assign(N + 1, 0);
    G.rsink.assign(N, NONE);
    G.rsource.assign(N, NONE);
    G.mir.assign(N, NONE);
    const int CH = 64;
    vector<vector<u32>> cdat(CH);
    vector<u8> cnt(N, 0);
    u64 callsTotal = 0;
#pragma omp parallel for num_threads(threads) schedule(dynamic, 1) reduction(+ : callsTotal)
    for (int c = 0; c < CH; ++c) {
        Canonizer cz;
        size_t lo = N * (size_t)c / CH, hi = N * (size_t)(c + 1) / CH;
        vector<u32>& out = cdat[c];
        u8 cand[2 * MAXE], can[2 * MAXE];
        u32 tmp[256];
        for (size_t i = lo; i < hi; ++i) {
            const u8* s = L.key(i);
            int nt = 0;
            for (int a = 0; a < E; ++a) {
                const int A = s[2 * a];
                if (A != s[2 * a + 1]) continue;                                  // not a loop
                if (a > 0 && s[2 * a - 2] == A && s[2 * a - 1] == A) continue;    // same loop again
                for (int j = 0; j < E; ++j) {
                    if (j == a) continue;
                    const int b = s[2 * j], c2 = s[2 * j + 1];
                    if (b == c2 || b == A || c2 == A) continue;
                    if (j > 0 && s[2 * j - 2] == b && s[2 * j - 1] == c2) continue;   // parallel copy
                    int p = 0;
                    for (int k = 0; k < E; ++k)
                        if (k != a && k != j) { cand[p++] = s[2 * k]; cand[p++] = s[2 * k + 1]; }
                    cand[p++] = (u8)A; cand[p++] = (u8)b;      // a -> b
                    cand[p++] = (u8)c2; cand[p++] = (u8)A;     // c -> a
                    cz.run(cand, E, can);
                    u32 t = L.find(can);
                    if (t == NONE) die("splice successor is not in the state set");
                    tmp[nt++] = t;
                }
            }
            sort(tmp, tmp + nt);
            nt = (int)(unique(tmp, tmp + nt) - tmp);
            cnt[i] = (u8)nt;
            out.insert(out.end(), tmp, tmp + nt);
            for (int k = 0; k < E; ++k) { cand[2 * k] = s[2 * k + 1]; cand[2 * k + 1] = s[2 * k]; }
            cz.run(cand, E, can);
            u32 t = L.find(can);
            if (t == NONE) die("mirror image is not in the state set");
            G.mir[i] = t;
            if (nt == 0) {
                int od[MAXV] = {0}, idg[MAXV] = {0};
                for (int k = 0; k < E; ++k)
                    if (LOOPS_COUNT || s[2 * k] != s[2 * k + 1]) { ++od[s[2 * k]]; ++idg[s[2 * k + 1]]; }
                for (int k = 0; k < E; ++k) {
                    int x = s[2 * k], y = s[2 * k + 1];
                    if (x != y && od[y] == 0) { cand[2 * k] = (u8)y; cand[2 * k + 1] = (u8)y; }
                    else { cand[2 * k] = (u8)x; cand[2 * k + 1] = (u8)y; }
                }
                cz.run(cand, E, can);
                t = L.find(can);
                if (t == NONE) die("sink reseed is not in the state set");
                G.rsink[i] = t;
                for (int k = 0; k < E; ++k) {
                    int x = s[2 * k], y = s[2 * k + 1];
                    if (x != y && idg[x] == 0) { cand[2 * k] = (u8)x; cand[2 * k + 1] = (u8)x; }
                    else { cand[2 * k] = (u8)x; cand[2 * k + 1] = (u8)y; }
                }
                cz.run(cand, E, can);
                t = L.find(can);
                if (t == NONE) die("source reseed is not in the state set");
                G.rsource[i] = t;
            }
        }
        callsTotal += cz.calls;
    }
    canonCalls += callsTotal;
    u64 total = 0;
    for (size_t i = 0; i < N; ++i) {
        G.soff[i] = (u32)total;
        total += cnt[i];
    }
    if (total >= 0xFFFFFFF0ull) die("too many links for 32-bit offsets");
    G.soff[N] = (u32)total;
    G.sdat.resize(total);
    size_t at = 0;
    for (int c = 0; c < CH; ++c) {
        if (!cdat[c].empty()) memcpy(G.sdat.data() + at, cdat[c].data(), cdat[c].size() * sizeof(u32));
        at += cdat[c].size();
        vector<u32>().swap(cdat[c]);
    }
    if (at != total) die("link count mismatch");
}

// ---------------------------------------------------------------------------
// One update order: aeon endings and lengths
// ---------------------------------------------------------------------------
enum { POL_MIN = 0, POL_MAX = 1, POL_MIRROR_MIN = 2 };
static const char* POLNAME[] = {"min", "max", "mirror-min"};

struct Aeons {
    vector<u32> end;
    vector<u8> len;
};
static void computeAeons(const Graph& G, size_t N, int policy, Aeons& P) {
    P.end.assign(N, NONE);
    P.len.assign(N, 0);
    vector<u32> path;
    for (size_t i = 0; i < N; ++i) {
        if (P.end[i] != NONE) continue;
        path.clear();
        u32 x = (u32)i;
        while (P.end[x] == NONE) {
            u32 a = G.soff[x], b = G.soff[x + 1];
            if (a == b) { P.end[x] = x; P.len[x] = 0; break; }
            path.push_back(x);
            u32 nx;
            if (policy == POL_MIN) nx = G.sdat[a];
            else if (policy == POL_MAX) nx = G.sdat[b - 1];
            else {
                u32 mx = G.mir[x];
                u32 ma = G.soff[mx], mb = G.soff[mx + 1];
                if (ma == mb) die("mirror image of a state with a match has no match");
                nx = G.mir[G.sdat[ma]];
                if (!binary_search(G.sdat.begin() + a, G.sdat.begin() + b, nx)) die("mirrored choice is not a successor");
            }
            x = nx;
        }
        for (size_t k = path.size(); k-- > 0;) {
            u32 y = path[k];
            P.end[y] = P.end[x];
            P.len[y] = (u8)(P.len[x] + 1);
            x = y;
        }
    }
}

static void printIntMap(FILE* f, const map<int, u64>& mp) {
    fputc('{', f);
    bool first = true;
    for (auto& kv : mp) {
        fprintf(f, "%s\"%d\": %llu", first ? "" : ", ", kv.first, (unsigned long long)kv.second);
        first = false;
    }
    fputc('}', f);
}

// Cycle map C = reseed o aeon as a deterministic map on all N states: attractors,
// basins, transients, entropy after each cycle. cls (optional) are the all-orders
// classes for this reseed rule: 0 doomed, 1 contingent, 2 immortal.
static void analyse(const Layer& L, const Graph& G, const Aeons& P, int rule, int policy, const vector<u8>* cls,
                    bool listLive) {
    const size_t N = L.N;
    const vector<u32>& rs = rule == 0 ? G.rsink : G.rsource;
    vector<u32> C(N);
    for (size_t i = 0; i < N; ++i) {
        u32 t = rs[P.end[i]];
        if (t == NONE) die("aeon ending has no reseed");
        C[i] = t;
    }
    vector<u8> mark(N, 0);
    vector<u32> root(N, NONE);
    vector<u16> depth(N, 0);
    vector<pair<u32, u32>> cycles;   // (smallest state on the orbit, length)
    vector<u32> path;
    for (size_t i = 0; i < N; ++i) {
        if (mark[i]) continue;
        path.clear();
        u32 x = (u32)i;
        while (mark[x] == 0) { mark[x] = 1; path.push_back(x); x = C[x]; }
        size_t upto = path.size();
        if (mark[x] == 1) {
            size_t pos = path.size();
            while (path[pos - 1] != x) --pos;
            --pos;
            u32 cid = path[pos];
            for (size_t k = pos; k < path.size(); ++k) cid = min(cid, path[k]);
            for (size_t k = pos; k < path.size(); ++k) { root[path[k]] = cid; depth[path[k]] = 0; }
            cycles.push_back({cid, (u32)(path.size() - pos)});
            upto = pos;
        }
        for (size_t k = upto; k-- > 0;) {
            u32 y = path[k], nx = C[y];
            root[y] = root[nx];
            if (depth[nx] == 0xFFFF) die("transient too long");
            depth[y] = (u16)(depth[nx] + 1);
        }
        for (u32 y : path) mark[y] = 2;
    }
    vector<u8>().swap(mark);
    vector<u32> basin(N, 0);
    u32 maxDepth = 0;
    for (size_t i = 0; i < N; ++i) {
        ++basin[root[i]];
        if (depth[i] > maxDepth) maxDepth = depth[i];
    }
    // entropy of the state distribution after each cycle, starting uniform
    vector<double> H;
    H.push_back(log2((double)N));
    {
        vector<u32> cntA(N, 1), cntB(N, 0);
        for (u32 it = 0; it <= maxDepth; ++it) {
            fill(cntB.begin(), cntB.end(), 0u);
            for (size_t i = 0; i < N; ++i)
                if (cntA[i]) cntB[C[i]] += cntA[i];
            long double s = 0;
            for (size_t i = 0; i < N; ++i)
                if (cntB[i] > 1) s += (long double)cntB[i] * log2l((long double)cntB[i]);
            H.push_back((double)(log2l((long double)N) - s / (long double)N));
            cntA.swap(cntB);
        }
    }
    // attractors
    map<int, u64> periods, statesByV, liveByV;
    u64 attractorStates = 0, deadAttr = 0, liveAttr = 0, deadBasin = 0, liveBasin = 0, largest = 0;
    u64 deadWithLoops = 0, deadNotFixed = 0, violations = 0;
    vector<u8> liveCycle(N, 0);   // indexed by cid
    string liveJson;
    sort(cycles.begin(), cycles.end());
    for (auto& cy : cycles) {
        u32 cid = cy.first, len = cy.second;
        ++periods[(int)len];
        attractorStates += len;
        bool dead = true, anyLoop = false;
        u32 x = cid;
        for (u32 k = 0; k < len; ++k) {
            if (!matchless(G, x)) dead = false;
            const u8* s = L.key(x);
            for (int q = 0; q < L.E; ++q)
                if (s[2 * q] == s[2 * q + 1]) anyLoop = true;
            x = C[x];
        }
        if (x != cid) die("orbit does not close");
        u64 b = basin[cid];
        if (b > largest) largest = b;
        if (dead) {
            ++deadAttr;
            deadBasin += b;
            if (anyLoop) ++deadWithLoops;
            if (len > 1) ++deadNotFixed;
        } else {
            ++liveAttr;
            liveBasin += b;
            liveCycle[cid] = 1;
            if (listLive) {
                char buf[128];
                snprintf(buf, sizeof buf, "%s{\"period\": %u, \"basin\": %llu, \"V\": [", liveJson.empty() ? "" : ", ", len,
                         (unsigned long long)b);
                liveJson += buf;
                x = cid;
                for (u32 k = 0; k < len; ++k) {
                    snprintf(buf, sizeof buf, "%s%d", k ? ", " : "", vertexCount(L.key(x), L.W));
                    liveJson += buf;
                    x = C[x];
                }
                liveJson += "], \"splices\": [";
                x = cid;
                for (u32 k = 0; k < len; ++k) {
                    snprintf(buf, sizeof buf, "%s%d", k ? ", " : "", (int)P.len[x]);
                    liveJson += buf;
                    x = C[x];
                }
                liveJson += "]}";
            }
        }
    }
    for (size_t i = 0; i < N; ++i) {
        int V = vertexCount(L.key(i), L.W);
        ++statesByV[V];
        bool live = liveCycle[root[i]];
        if (live) ++liveByV[V];
        else liveByV[V] += 0;
        if (cls) {
            if (live && (*cls)[i] == 0) ++violations;        // kept alive but classed doomed
            if (!live && (*cls)[i] == 2) ++violations;       // frozen but classed immortal
        }
    }
    FILE* f = stdout;
    fprintf(f, "{\"E\": %d, \"rule\": \"%s\", \"policy\": \"%s\", \"states\": %zu, \"H\": [", L.E, rule == 0 ? "sink" : "source",
            POLNAME[policy], N);
    for (size_t k = 0; k < H.size(); ++k) fprintf(f, "%s%.12f", k ? ", " : "", H[k]);
    {
        // entropy of "which attractor" alone (the rest of the final entropy is the phase on periodic orbits)
        long double sb = 0;
        for (auto& cy : cycles) { long double b = basin[cy.first]; if (b > 1) sb += b * log2l(b); }
        fprintf(f, "], \"H_basin\": %.12f", (double)(log2l((long double)N) - sb / (long double)N));
    }
    fprintf(f, ", \"attractors\": %zu, \"attractor_states\": %llu, \"periods\": ", cycles.size(), (unsigned long long)attractorStates);
    printIntMap(f, periods);
    fprintf(f, ", \"dead_attractors\": %llu, \"dead_basin\": %llu, \"live_attractors\": %llu, \"live_basin\": %llu", (unsigned long long)deadAttr,
            (unsigned long long)deadBasin, (unsigned long long)liveAttr, (unsigned long long)liveBasin);
    fprintf(f, ", \"largest_basin\": %llu, \"longest_transient_cycles\": %u, \"dead_with_loops\": %llu, \"dead_not_fixed_points\": %llu",
            (unsigned long long)largest, maxDepth, (unsigned long long)deadWithLoops, (unsigned long long)deadNotFixed);
    fprintf(f, ", \"live_by_V\": ");
    printIntMap(f, liveByV);
    fprintf(f, ", \"states_by_V\": ");
    printIntMap(f, statesByV);
    if (cls) fprintf(f, ", \"policy_check_violations\": %llu", (unsigned long long)violations);
    if (listLive) fprintf(f, ", \"live\": [%s]", liveJson.c_str());
    fprintf(f, "}\n");
    fflush(f);
}

// ---------------------------------------------------------------------------
// Every update order at once. Move graph: a state with a match points to each
// splice successor; a state without a match points to its reseeded state.
//   doomed      no infinite walk avoids the frozen states
//   immortal    no walk reaches a frozen state
//   contingent  neither
// ---------------------------------------------------------------------------
struct Classes {
    vector<u8> cls;          // 0 doomed, 1 contingent, 2 immortal
    vector<u8> reachImm;
    u64 doomed = 0, contingent = 0, immortal = 0, canReachImm = 0, frozen = 0, nomatch = 0;
    int sweeps = 0;
};
template <class F> static inline void forOut(const Graph& G, const vector<u32>& rs, size_t i, F f) {
    u32 a = G.soff[i], b = G.soff[i + 1];
    if (a == b) { f(rs[i]); return; }
    for (u32 k = a; k < b; ++k) f(G.sdat[k]);
}
// grow `set` to everything that can reach it
static int closeBackward(const Graph& G, const vector<u32>& rs, size_t N, vector<u8>& set) {
    int sweeps = 0;
    bool changed = true;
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
    return sweeps;
}
static void classify(const Graph& G, int rule, size_t N, Classes& R) {
    const vector<u32>& rs = rule == 0 ? G.rsink : G.rsource;
    vector<u8> frozen(N, 0);
    R.frozen = R.nomatch = 0;
    for (size_t i = 0; i < N; ++i)
        if (matchless(G, i)) {
            ++R.nomatch;
            if (rs[i] == (u32)i) { frozen[i] = 1; ++R.frozen; }
        }
    vector<u8> canFreeze(frozen);
    R.sweeps = closeBackward(G, rs, N, canFreeze);
    // alive: has an infinite walk inside the non-frozen states (greatest fixpoint)
    vector<u8> alive(N);
    for (size_t i = 0; i < N; ++i) alive[i] = !frozen[i];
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
    R.sweeps += sw;
    R.cls.assign(N, 0);
    R.doomed = R.contingent = R.immortal = 0;
    vector<u8> imm(N, 0);
    for (size_t i = 0; i < N; ++i) {
        if (!canFreeze[i]) {
            if (!alive[i]) die("a state that cannot freeze must have an infinite walk");
            R.cls[i] = 2; imm[i] = 1; ++R.immortal;
        } else if (alive[i]) { R.cls[i] = 1; ++R.contingent; }
        else { R.cls[i] = 0; ++R.doomed; }
    }
    R.sweeps += closeBackward(G, rs, N, imm);
    R.reachImm.swap(imm);
    R.canReachImm = 0;
    for (size_t i = 0; i < N; ++i) R.canReachImm += R.reachImm[i];
}

// ---------------------------------------------------------------------------
// Aeon endings: the matchless states an aeon can end in, over all orders
// ---------------------------------------------------------------------------
static void endings(const Layer& L, const Graph& G, bool full) {
    const size_t N = L.N;
    const int E = L.E;
    vector<u8> loops(N);
    vector<size_t> levelStart(E + 2, 0);
    for (size_t i = 0; i < N; ++i) {
        const u8* s = L.key(i);
        int c = 0;
        for (int q = 0; q < E; ++q) c += s[2 * q] == s[2 * q + 1];
        loops[i] = (u8)c;
        ++levelStart[c + 1];
    }
    for (int l = 0; l <= E; ++l) levelStart[l + 1] += levelStart[l];
    vector<u32> order(N);
    {
        vector<size_t> at(levelStart.begin(), levelStart.end() - 1);
        for (size_t i = 0; i < N; ++i) order[at[loops[i]]++] = (u32)i;
    }
    // every splice consumes exactly one loop, so successors lie one level down
    vector<u32> uend(N);
    u64 multi = 0;
    for (size_t r = 0; r < N; ++r) {
        u32 i = order[r];
        u32 a = G.soff[i], b = G.soff[i + 1];
        if (a == b) { uend[i] = i; continue; }
        u32 f = uend[G.sdat[a]];
        for (u32 k = a; k < b && f != MULTI; ++k) {
            if (loops[G.sdat[k]] + 1 != loops[i]) die("a splice did not consume exactly one loop");
            if (uend[G.sdat[k]] != f) f = MULTI;
        }
        uend[i] = f;
        if (f == MULTI) ++multi;
    }
    u64 links = 0, clinks = 0;
    u32 maxEnd = 0;
    if (full) {
        vector<u32> pos(N), prevPool, curPool, tmp, tmp2;
        vector<u64> prevOff, curOff;
        for (int l = 0; l <= E; ++l) {
            size_t cnt = levelStart[l + 1] - levelStart[l];
            curPool.clear();
            curOff.assign(cnt + 1, 0);
            for (size_t p = 0; p < cnt; ++p) {
                u32 i = order[levelStart[l] + p];
                pos[i] = (u32)p;
                tmp.clear();
                u32 a = G.soff[i], b = G.soff[i + 1];
                if (a == b) tmp.push_back(i);
                else {
                    for (u32 k = a; k < b; ++k) {
                        u32 t = G.sdat[k];
                        u64 o0 = prevOff[pos[t]], o1 = prevOff[pos[t] + 1];
                        tmp.insert(tmp.end(), prevPool.begin() + o0, prevPool.begin() + o1);
                    }
                    sort(tmp.begin(), tmp.end());
                    tmp.erase(unique(tmp.begin(), tmp.end()), tmp.end());
                }
                links += tmp.size();
                if (tmp.size() > maxEnd) maxEnd = (u32)tmp.size();
                if ((tmp.size() > 1) != (uend[i] == MULTI)) die("ending sets disagree with the unique-ending pass");
                tmp2.clear();
                for (u32 t : tmp) tmp2.push_back(G.rsink[t]);
                sort(tmp2.begin(), tmp2.end());
                clinks += unique(tmp2.begin(), tmp2.end()) - tmp2.begin();
                curPool.insert(curPool.end(), tmp.begin(), tmp.end());
                curOff[p + 1] = curPool.size();
            }
            prevPool.swap(curPool);
            prevOff.swap(curOff);
        }
    }
    printf("{\"E\": %d, \"rule\": \"sink\", \"analysis\": \"aeon endings\", \"states\": %zu, \"order_dependent_states\": %llu", E, N,
           (unsigned long long)multi);
    if (full)
        printf(", \"max_endings\": %u, \"ending_links\": %llu, \"cycle_links\": %llu", maxEnd, (unsigned long long)links,
               (unsigned long long)clinks);
    printf("}\n");
    fflush(stdout);
}

int main(int argc, char** argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s MAX_E [--min-e K] [--threads T] [--mirror-min] [--live] [--endings-full] [--brute CAP] [--dump DIR]\n", argv[0]);
        return 1;
    }
    int maxE = atoi(argv[1]), minE = 2, threads = 2;
    bool doMirrorMin = false, live = false, endFull = false, sourceClasses = true;
    size_t sampleK = 0;
    double bruteCap = 0;
    string dumpDir;
    for (int i = 2; i < argc; ++i) {
        string a = argv[i];
        if (a == "--min-e" && i + 1 < argc) minE = atoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = atoi(argv[++i]);
        else if (a == "--mirror-min") doMirrorMin = true;
        else if (a == "--live") live = true;
        else if (a == "--endings-full") endFull = true;
        else if (a == "--no-source-classes") sourceClasses = false;
        else if (a == "--loops-count") LOOPS_COUNT = true;
        else if (a == "--brute" && i + 1 < argc) bruteCap = atof(argv[++i]);
        else if (a == "--sample" && i + 1 < argc) sampleK = (size_t)atoll(argv[++i]);
        else if (a == "--dump" && i + 1 < argc) dumpDir = argv[++i];
        else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 1; }
    }
    if (maxE < 1 || maxE > MAXE) die("MAX_E out of range");
    Layer prev;
    prev.E = 0; prev.W = 0; prev.N = 1;
    const double t00 = now();
    for (int E = 1; E <= maxE; ++E) {
        double t0 = now();
        Layer cur;
        u64 calls = 0;
        enumerate(prev, cur, threads, calls);
        vector<u8>().swap(prev.data);
        vector<u32>().swap(prev.table);
        const size_t N = cur.N;
        fprintf(stderr, "[E=%d] %zu states, enumeration %.1f s (%llu canon calls)\n", E, N, now() - t0, (unsigned long long)calls);
        {
            map<int, u64> byV;
            for (size_t i = 0; i < N; ++i) ++byV[vertexCount(cur.key(i), cur.W)];
            printf("{\"E\": %d, \"analysis\": \"state counts\", \"states\": %zu, \"by_V\": ", E, N);
            printIntMap(stdout, byV);
            printf("}\n");
            fflush(stdout);
        }
        if (!dumpDir.empty() && E >= minE) {
            string fn = dumpDir + "/states_E" + to_string(E) + ".bin";
            FILE* f = fopen(fn.c_str(), "wb");
            if (!f) die("cannot write dump");
            fwrite(cur.data.data(), 1, cur.data.size(), f);
            fclose(f);
        }
        if (E >= minE) {
            // (a) the canonical form really is the definition's, state by state
            if (bruteCap > 0) {
                t0 = now();
                u64 checked = 0, skipped = 0, bad = 0;
#pragma omp parallel for num_threads(threads) schedule(dynamic, 2048) reduction(+ : checked, skipped, bad)
                for (size_t i = 0; i < N; ++i) {
                    u8 out[2 * MAXE];
                    if (bruteCanon(cur.key(i), E, out, bruteCap)) {
                        ++checked;
                        if (memcmp(out, cur.key(i), cur.W)) ++bad;
                    } else ++skipped;
                }
                printf("{\"E\": %d, \"analysis\": \"brute-force canon\", \"states\": %zu, \"checked\": %llu, \"skipped_over_cap\": %llu, \"cap\": %.0f, \"not_minimal\": %llu}\n",
                       E, N, (unsigned long long)checked, (unsigned long long)skipped, bruteCap, (unsigned long long)bad);
                fflush(stdout);
                fprintf(stderr, "[E=%d] brute-force check %.1f s\n", E, now() - t0);
            }
            // (b) relabel-invariance on a sample (random relabelling and edge order)
            {
                u64 bad = 0, tested = 0;
                Canonizer cz;
                u64 seed = 0x243F6A8885A308D3ULL + E;
                auto rnd = [&]() { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; };
                size_t step = max<size_t>(1, N / 200000);
                for (size_t i = 0; i < N; i += step) {
                    const u8* s = cur.key(i);
                    int n = vertexCount(s, cur.W);
                    int perm[MAXV];
                    for (int v = 0; v < n; ++v) perm[v] = v;
                    for (int v = n - 1; v > 0; --v) swap(perm[v], perm[rnd() % (v + 1)]);
                    int eo[MAXE];
                    for (int k = 0; k < E; ++k) eo[k] = k;
                    for (int k = E - 1; k > 0; --k) swap(eo[k], eo[rnd() % (k + 1)]);
                    u8 cand[2 * MAXE], can[2 * MAXE];
                    for (int k = 0; k < E; ++k) { cand[2 * k] = (u8)perm[s[2 * eo[k]]]; cand[2 * k + 1] = (u8)perm[s[2 * eo[k] + 1]]; }
                    cz.run(cand, E, can);
                    ++tested;
                    if (memcmp(can, s, cur.W)) ++bad;
                }
                printf("{\"E\": %d, \"analysis\": \"relabel invariance\", \"tested\": %llu, \"changed\": %llu}\n", E, (unsigned long long)tested, (unsigned long long)bad);
                fflush(stdout);
            }
            t0 = now();
            Graph G;
            calls = 0;
            buildGraph(cur, G, threads, calls);
            fprintf(stderr, "[E=%d] move data %.1f s (%llu canon calls, %zu splice links)\n", E, now() - t0, (unsigned long long)calls, G.sdat.size());
            // mirror symmetry of the rule and of the reseeds
            {
                u64 succBad = 0, seedBad = 0, invBad = 0, tieDiff = 0;
                vector<u32> tmp;
                for (size_t i = 0; i < N; ++i) {
                    u32 mi = G.mir[i];
                    if (G.mir[mi] != (u32)i) ++invBad;
                    tmp.clear();
                    for (u32 k = G.soff[i]; k < G.soff[i + 1]; ++k) tmp.push_back(G.mir[G.sdat[k]]);
                    sort(tmp.begin(), tmp.end());
                    u32 a = G.soff[mi], b = G.soff[mi + 1];
                    if (tmp.size() != b - a || !equal(tmp.begin(), tmp.end(), G.sdat.begin() + a)) ++succBad;
                    else if (!tmp.empty() && G.mir[G.sdat[a]] != G.sdat[G.soff[i]]) ++tieDiff;
                    if (matchless(G, i)) {
                        if (!matchless(G, mi)) ++seedBad;
                        else {
                            if (G.rsource[mi] != G.mir[G.rsink[i]]) ++seedBad;
                            if (G.rsink[mi] != G.mir[G.rsource[i]]) ++seedBad;
                        }
                    }
                }
                printf("{\"E\": %d, \"analysis\": \"mirror symmetry\", \"states\": %zu, \"successor_set_violations\": %llu, \"reseed_violations\": %llu, \"involution_violations\": %llu, \"states_where_min_order_is_not_mirror_symmetric\": %llu}\n",
                       E, N, (unsigned long long)succBad, (unsigned long long)seedBad, (unsigned long long)invBad, (unsigned long long)tieDiff);
                fflush(stdout);
            }
            // every update order
            t0 = now();
            Classes K0, K1;
            classify(G, 0, N, K0);
            {
                map<int, array<u64, 4>> byV;
                for (size_t i = 0; i < N; ++i) {
                    auto& r = byV[vertexCount(cur.key(i), cur.W)];
                    ++r[K0.cls[i]];
                    r[3] += K0.reachImm[i];
                }
                printf("{\"E\": %d, \"rule\": \"sink\", \"analysis\": \"all update orders\", \"states\": %zu, \"doomed\": %llu, \"contingent\": %llu, \"immortal\": %llu, \"can_reach_immortal\": %llu, \"frozen_states\": %llu, \"matchless_states\": %llu, \"splice_links\": %zu, \"by_V\": {",
                       E, N, (unsigned long long)K0.doomed, (unsigned long long)K0.contingent, (unsigned long long)K0.immortal,
                       (unsigned long long)K0.canReachImm, (unsigned long long)K0.frozen, (unsigned long long)K0.nomatch, G.sdat.size());
                bool first = true;
                for (auto& kv : byV) {
                    printf("%s\"%d\": [%llu, %llu, %llu, %llu]", first ? "" : ", ", kv.first, (unsigned long long)kv.second[0],
                           (unsigned long long)kv.second[1], (unsigned long long)kv.second[2], (unsigned long long)kv.second[3]);
                    first = false;
                }
                printf("}}\n");
                fflush(stdout);
            }
            if (sourceClasses) {
                classify(G, 1, N, K1);
                u64 bad = 0;
                for (size_t i = 0; i < N; ++i)
                    if (K1.cls[G.mir[i]] != K0.cls[i]) ++bad;
                printf("{\"E\": %d, \"rule\": \"source\", \"analysis\": \"all update orders\", \"states\": %zu, \"doomed\": %llu, \"contingent\": %llu, \"immortal\": %llu, \"can_reach_immortal\": %llu, \"frozen_states\": %llu, \"class_mirror_violations\": %llu}\n",
                       E, N, (unsigned long long)K1.doomed, (unsigned long long)K1.contingent, (unsigned long long)K1.immortal,
                       (unsigned long long)K1.canReachImm, (unsigned long long)K1.frozen, (unsigned long long)bad);
                fflush(stdout);
            }
            fprintf(stderr, "[E=%d] all-orders classes %.1f s (%d sweeps)\n", E, now() - t0, K0.sweeps + K1.sweeps);
            // single update orders
            for (int pol = 0; pol < 3; ++pol) {
                if (pol == POL_MIRROR_MIN && !doMirrorMin) continue;
                t0 = now();
                Aeons A;
                computeAeons(G, N, pol, A);
                analyse(cur, G, A, 0, pol, &K0.cls, live);
                analyse(cur, G, A, 1, pol, sourceClasses ? &K1.cls : nullptr, live);
                fprintf(stderr, "[E=%d] order %s %.1f s\n", E, POLNAME[pol], now() - t0);
            }
            if (sampleK) {
                // a spread of states with everything the auditor derived for them, for a spot-check
                // against the Python reference (validate_sample.py)
                Aeons Amin, Amax;
                computeAeons(G, N, POL_MIN, Amin);
                computeAeons(G, N, POL_MAX, Amax);
                auto pr = [&](const char* name, u32 idx) {
                    printf(", \"%s\": ", name);
                    if (idx == NONE) { printf("null"); return; }
                    const u8* t = cur.key(idx);
                    printf("[");
                    for (int k = 0; k < E; ++k) printf("%s[%d, %d]", k ? ", " : "", t[2 * k], t[2 * k + 1]);
                    printf("]");
                };
                size_t step = max<size_t>(1, N / sampleK);
                for (size_t i = step / 2; i < N; i += step) {
                    printf("{\"E\": %d, \"analysis\": \"sample\", \"index\": %zu", E, i);
                    pr("state", (u32)i);
                    printf(", \"succ\": [");
                    for (u32 k = G.soff[i]; k < G.soff[i + 1]; ++k) {
                        const u8* t = cur.key(G.sdat[k]);
                        printf("%s[", k > G.soff[i] ? ", " : "");
                        for (int q = 0; q < E; ++q) printf("%s[%d, %d]", q ? ", " : "", t[2 * q], t[2 * q + 1]);
                        printf("]");
                    }
                    printf("]");
                    pr("mirror", G.mir[i]);
                    pr("reseed_sink", G.rsink[i]);
                    pr("reseed_source", G.rsource[i]);
                    pr("min_end", Amin.end[i]);
                    pr("max_end", Amax.end[i]);
                    printf(", \"min_splices\": %d, \"class_sink\": %d}\n", (int)Amin.len[i], (int)K0.cls[i]);
                }
                fflush(stdout);
            }
            vector<u8>().swap(K0.cls);
            vector<u8>().swap(K1.cls);
            t0 = now();
            endings(cur, G, endFull);
            fprintf(stderr, "[E=%d] endings %.1f s\n", E, now() - t0);
        }
        prev = std::move(cur);
    }
    fprintf(stderr, "total %.1f s\n", now() - t00);
    return 0;
}
