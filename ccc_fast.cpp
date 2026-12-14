// Fast exact engine for the crossover-map experiment (see CCC_CROSSOVER.md).
//
// Computes exactly the same objects as ccc_crossover.py and ccc_live.py:
//   * the same canonical form: the lexicographically smallest sorted edge
//     list over all relabelings that keep vertices inside their
//     (out-degree, in-degree, loops) class, classes in sorted order;
//   * the same min-successor aeon, the same sink / source reseed rules,
//     the same attractor, entropy and live-share statistics.
// The Python scripts find the canonical form by trying every permutation
// inside each class; this file finds the same form by branch and bound, so
// larger universes become reachable.
//
// How the canonical form is found. For sorted edge lists of equal length,
// "smallest list" is the same as "largest edge-count matrix read row by
// row". Rows are fixed in label order. Row k is decided by which vertex
// gets label k and which labels its out-neighbours get, so the search goes
// label by label, keeps every partial labelling that ties for the best
// rows so far, and drops the rest. Two prunings skip labellings that are
// images of kept ones under a symmetry of the graph: interchangeable
// vertices ("twins") and isolated single edges.
//
// Build:  g++ -O2 -std=c++17 -o ccc_fast ccc_fast.cpp
// Usage:  ./ccc_fast MAX_E [MIN_E] [min|max|mirror-min|mirror-max] [--live] [--multiway]
//         ./ccc_fast --canon      (stdin: "E a1 b1 ... aE bE" per line)
// Prints one JSON line per (E, rule), in the format of ccc_crossover.py
// with the by-vertex-count live shares of ccc_live.py added.
//   min / max      follow the smallest / largest canonical successor;
//   mirror-min     follow the successor whose mirror image (all edges
//                  reversed) the min order would pick in the mirrored state;
//   --multiway     also classify every state over ALL update orders
//                  (doomed / contingent / immortal) and check that the
//                  rule is mirror symmetric;
//   --terminals    --multiway plus a second, independent route to the same
//                  classification through the sets of possible aeon endings
//                  (memory grows fast: fine up to E = 9);
//   --fates V      list every state with V vertices and its fate (stderr).
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef unsigned __int128 u128;

static const int MAXN = 24;  // vertices (at most 2E)
static const int MAXE = 12;  // edges
static const int LB = 5;     // bits per vertex label in a packed state

// ---------------------------------------------------------------- packing
// A state is its sorted edge list packed into 128 bits, first edge in the
// highest bits, so comparing packed states compares edge lists.
static inline void decode(u128 key, int E, int *a, int *b) {
    for (int i = E - 1; i >= 0; i--) {
        int code = (int)(key & 1023);
        a[i] = code >> LB;
        b[i] = code & 31;
        key >>= 2 * LB;
    }
}

// ------------------------------------------------------------- canonizer
struct PA {  // partial labelling
    int8_t mp[MAXN];   // vertex -> label or -1
    int8_t inv[MAXN];  // label -> vertex or -1
};

struct Canonizer {
    int n, E;
    int ea[MAXE], eb[MAXE];
    uint8_t cnt[MAXN][MAXN];
    int outd[MAXN], ind[MAXN], lp[MAXN];
    int cls[MAXN], ncls, cstart[MAXN], csize[MAXN];
    bool csink[MAXN];
    int cverts[MAXN][MAXN];
    int labcls[MAXN];
    int tc[MAXN];
    bool tcReady;
    bool isoSrc[MAXN];
    vector<PA> fr, fr2;
    int ng, gsz[MAXN], gpos[MAXN][MAXN], gver[MAXN][MAXN];
    unsigned long long nodes = 0, calls = 0;

    bool twin(int u, int w) const {
        if (cnt[u][u] != cnt[w][w] || cnt[u][w] != cnt[w][u]) return false;
        for (int x = 0; x < n; x++) {
            if (x == u || x == w) continue;
            if (cnt[u][x] != cnt[w][x] || cnt[x][u] != cnt[x][w]) return false;
        }
        return true;
    }
    void ensureTwins() {
        if (tcReady) return;
        tcReady = true;
        for (int c = 0; c < ncls; c++)
            for (int t = 0; t < csize[c]; t++) {
                int v = cverts[c][t];
                tc[v] = v;
                for (int t2 = 0; t2 < t; t2++) {
                    int u = cverts[c][t2];
                    if (tc[u] != u) continue;
                    if (twin(u, v)) { tc[v] = u; break; }
                }
            }
    }
    // place the vertices of each tie group on its labels, all orders except
    // those that only swap twins
    void rec(PA &Q, int g, int p, unsigned used) {
        if (g == ng) { fr2.push_back(Q); nodes++; return; }
        if (p == gsz[g]) { rec(Q, g + 1, 0, 0); return; }
        for (int i = 0; i < gsz[g]; i++) {
            if (used >> i & 1) continue;
            int w = gver[g][i];
            if (gsz[g] - p > 1) {
                ensureTwins();
                bool skip = false;
                for (int i2 = 0; i2 < i; i2++)
                    if (!(used >> i2 & 1) && tc[gver[g][i2]] == tc[w]) { skip = true; break; }
                if (skip) continue;
            }
            int lab = gpos[g][p];
            Q.mp[w] = (int8_t)lab; Q.inv[lab] = (int8_t)w;
            rec(Q, g, p + 1, used | 1u << i);
            Q.mp[w] = -1; Q.inv[lab] = -1;
        }
    }

    u128 run(const int *a, const int *b, int E_) {
        E = E_;
        calls++;
        if (E == 0) return 0;
        int map[32];
        for (int i = 0; i < 32; i++) map[i] = -1;
        n = 0;
        for (int i = 0; i < E; i++) {
            if (map[a[i]] < 0) map[a[i]] = n++;
            if (map[b[i]] < 0) map[b[i]] = n++;
            ea[i] = map[a[i]]; eb[i] = map[b[i]];
        }
        for (int v = 0; v < n; v++) {
            outd[v] = ind[v] = lp[v] = 0;
            memset(cnt[v], 0, n);
        }
        for (int i = 0; i < E; i++) {
            cnt[ea[i]][eb[i]]++;
            if (ea[i] == eb[i]) lp[ea[i]]++;
            else { outd[ea[i]]++; ind[eb[i]]++; }
        }
        // classes: vertices sorted by (out, in, loops)
        int order[MAXN];
        for (int v = 0; v < n; v++) order[v] = v;
        sort(order, order + n, [&](int x, int y) {
            if (outd[x] != outd[y]) return outd[x] < outd[y];
            if (ind[x] != ind[y]) return ind[x] < ind[y];
            if (lp[x] != lp[y]) return lp[x] < lp[y];
            return x < y;
        });
        ncls = 0;
        for (int p = 0; p < n; p++) {
            int v = order[p];
            bool fresh = (p == 0);
            if (!fresh) {
                int u = order[p - 1];
                fresh = outd[u] != outd[v] || ind[u] != ind[v] || lp[u] != lp[v];
            }
            if (fresh) {
                cstart[ncls] = p; csize[ncls] = 0;
                csink[ncls] = (outd[v] == 0 && lp[v] == 0);
                ncls++;
            }
            int c = ncls - 1;
            cls[v] = c; cverts[c][csize[c]++] = v; labcls[p] = c;
        }
        tcReady = false;
        for (int v = 0; v < n; v++) {
            isoSrc[v] = false;
            if (outd[v] == 1 && ind[v] == 0 && lp[v] == 0)
                for (int w = 0; w < n; w++)
                    if (w != v && cnt[v][w]) { isoSrc[v] = (ind[w] == 1 && outd[w] == 0 && lp[w] == 0); break; }
        }
        fr.clear();
        PA P0;
        memset(&P0, -1, sizeof P0);
        fr.push_back(P0);
        for (int k = 0; k < n; k++) {
            int c = labcls[k];
            if (csink[c]) continue;  // empty row whichever vertex sits here
            fr2.clear();
            bool haveBest = false;
            uint8_t bestRow[MAXN];
            for (size_t pi = 0; pi < fr.size(); pi++) {
                const PA P = fr[pi];
                int cand[MAXN], nc = 0;
                if (P.inv[k] >= 0) cand[nc++] = P.inv[k];
                else {
                    bool isoTaken = false;
                    for (int t = 0; t < csize[c]; t++) {
                        int v = cverts[c][t];
                        if (P.mp[v] >= 0) continue;
                        if (isoSrc[v]) {  // untouched isolated edges are all alike
                            if (isoTaken) continue;
                            isoTaken = true; cand[nc++] = v; continue;
                        }
                        bool skip = false;
                        for (int t2 = 0; t2 < t && !skip; t2++) {
                            int u = cverts[c][t2];
                            if (P.mp[u] >= 0) continue;
                            ensureTwins();
                            if (tc[u] == tc[v]) skip = true;
                        }
                        if (!skip) cand[nc++] = v;
                    }
                }
                for (int ci = 0; ci < nc; ci++) {
                    int v = cand[ci];
                    PA Q = P;
                    if (Q.mp[v] < 0) { Q.mp[v] = (int8_t)k; Q.inv[k] = (int8_t)v; }
                    uint8_t row[MAXN];
                    for (int j = 0; j < n; j++) row[j] = Q.inv[j] >= 0 ? cnt[v][Q.inv[j]] : 0;
                    ng = 0;
                    for (int cc = 0; cc < ncls; cc++) {
                        int U[MAXN], nu = 0;
                        for (int t = 0; t < csize[cc]; t++) {
                            int w = cverts[cc][t];
                            if (Q.mp[w] < 0 && cnt[v][w] > 0) U[nu++] = w;
                        }
                        if (!nu) continue;
                        for (int i = 1; i < nu; i++) {  // stable, multiplicity descending
                            int w = U[i], j = i - 1;
                            while (j >= 0 && cnt[v][U[j]] < cnt[v][w]) { U[j + 1] = U[j]; j--; }
                            U[j + 1] = w;
                        }
                        int F[MAXN], nf = 0;
                        for (int j = cstart[cc]; j < cstart[cc] + csize[cc] && nf < nu; j++)
                            if (Q.inv[j] < 0) F[nf++] = j;
                        if (nf != nu) { fprintf(stderr, "internal error: free labels\n"); exit(2); }
                        for (int i = 0; i < nu; i++) row[F[i]] = cnt[v][U[i]];
                        int i = 0;
                        while (i < nu) {
                            int j = i;
                            while (j < nu && cnt[v][U[j]] == cnt[v][U[i]]) j++;
                            gsz[ng] = j - i;
                            for (int q = i; q < j; q++) { gpos[ng][q - i] = F[q]; gver[ng][q - i] = U[q]; }
                            ng++; i = j;
                        }
                    }
                    if (haveBest) {
                        int cmp = memcmp(row, bestRow, n);
                        if (cmp < 0) continue;
                        if (cmp > 0) { fr2.clear(); memcpy(bestRow, row, n); }
                    } else { haveBest = true; memcpy(bestRow, row, n); }
                    rec(Q, 0, 0, 0);
                }
            }
            fr.swap(fr2);
            if (fr.empty()) { fprintf(stderr, "internal error: empty frontier\n"); exit(2); }
        }
        const PA &R = fr[0];
        int code[MAXE];
        for (int i = 0; i < E; i++) {
            if (R.mp[ea[i]] < 0 || R.mp[eb[i]] < 0) { fprintf(stderr, "internal error: unlabelled vertex\n"); exit(2); }
            code[i] = (R.mp[ea[i]] << LB) | R.mp[eb[i]];
        }
        for (int i = 1; i < E; i++) {  // insertion sort, ascending
            int x = code[i], j = i - 1;
            while (j >= 0 && code[j] > x) { code[j + 1] = code[j]; j--; }
            code[j + 1] = x;
        }
        u128 key = 0;
        for (int i = 0; i < E; i++) key = (key << (2 * LB)) | (u128)code[i];
        return key;
    }
};

// -------------------------------------------------------------- hash set
static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33;
    return x;
}
struct KeySet {
    vector<u128> tab;
    size_t mask = 0, count = 0;
    static u128 EMPTY() { return ~(u128)0; }
    KeySet() { tab.assign(1 << 12, EMPTY()); mask = tab.size() - 1; }
    static uint64_t h(u128 k) { return mix64((uint64_t)k ^ mix64((uint64_t)(k >> 64) + 0x9e3779b97f4a7c15ULL)); }
    void grow() {
        vector<u128> old;
        old.swap(tab);
        tab.assign(old.size() * 2, EMPTY());
        mask = tab.size() - 1; count = 0;
        for (u128 k : old) if (k != EMPTY()) insert(k);
    }
    void insert(u128 k) {
        if ((count + 1) * 2 > tab.size()) grow();
        size_t i = h(k) & mask;
        while (tab[i] != EMPTY()) { if (tab[i] == k) return; i = (i + 1) & mask; }
        tab[i] = k; count++;
    }
    vector<u128> sorted() const {
        vector<u128> v;
        v.reserve(count);
        for (u128 k : tab) if (k != EMPTY()) v.push_back(k);
        sort(v.begin(), v.end());
        return v;
    }
};

// ------------------------------------------------------------------ model
static Canonizer CZ;

static int numVerts(const int *a, const int *b, int E) {
    int n = 0;
    for (int i = 0; i < E; i++) n = max(n, max(a[i], b[i]) + 1);
    return n;  // canonical states use labels 0..n-1
}
static int numLoops(const int *a, const int *b, int E) {
    int c = 0;
    for (int i = 0; i < E; i++) c += (a[i] == b[i]);
    return c;
}

static vector<u128> nextLayer(const vector<u128> &layer, int E) {  // E = new edge count
    KeySet S;
    int a[MAXE], b[MAXE];
    for (u128 key : layer) {
        decode(key, E - 1, a, b);
        int n = numVerts(a, b, E - 1);
        for (int x = 0; x < n + 2; x++)
            for (int y = 0; y < n + 2; y++) {
                a[E - 1] = x; b[E - 1] = y;
                S.insert(CZ.run(a, b, E));
            }
    }
    return S.sorted();
}

struct Model {
    int E;
    int policy = 0;        // 0 min, 1 max, 2 mirrored min, 3 mirrored max
    bool keepAll = false;  // keep every successor, for the policy-free analysis
    vector<u128> states;
    vector<int> nxt;   // chosen successor (index) or -1
    vector<int> term;  // terminal state of the aeon (index)
    vector<long long> soff;  // all successors of state s: sdat[soff[s] .. soff[s+1])
    vector<int> sdat;
    vector<int> rev;   // index of the state with every edge reversed
    int N;

    const char *policyName() const {
        static const char *names[] = {"min", "max", "mirror-min", "mirror-max"};
        return names[policy];
    }
    int indexOf(u128 k) const {
        auto it = lower_bound(states.begin(), states.end(), k);
        if (it == states.end() || *it != k) { fprintf(stderr, "internal error: state not found\n"); exit(2); }
        return (int)(it - states.begin());
    }
    void buildRev() {
        rev.resize(N);
        int a[MAXE], b[MAXE];
        for (int s = 0; s < N; s++) {
            decode(states[s], E, a, b);
            rev[s] = indexOf(CZ.run(b, a, E));
        }
    }
    void buildDynamics() {
        N = (int)states.size();
        nxt.assign(N, -1);
        bool useMax = policy & 1;
        if (keepAll) { soff.assign(N + 1, 0); sdat.clear(); }
        vector<u128> keys;
        int a[MAXE], b[MAXE], na[MAXE], nb[MAXE];
        for (int s = 0; s < N; s++) {
            decode(states[s], E, a, b);
            bool any = false;
            u128 best = 0;
            keys.clear();
            for (int i = 0; i < E; i++) {
                if (a[i] != b[i]) continue;
                int la = a[i];
                for (int j = 0; j < E; j++) {
                    if (j == i) continue;
                    int bb = a[j], cc = b[j];
                    if (bb == cc || la == bb || la == cc) continue;
                    int m = 0;
                    for (int k = 0; k < E; k++) if (k != i && k != j) { na[m] = a[k]; nb[m] = b[k]; m++; }
                    na[m] = la; nb[m] = bb; m++;
                    na[m] = cc; nb[m] = la; m++;
                    u128 key = CZ.run(na, nb, E);
                    if (keepAll) keys.push_back(key);
                    if (!any || (useMax ? key > best : key < best)) { best = key; any = true; }
                }
            }
            if (any) nxt[s] = indexOf(best);
            if (keepAll) {
                sort(keys.begin(), keys.end());
                keys.erase(unique(keys.begin(), keys.end()), keys.end());
                for (u128 k : keys) sdat.push_back(indexOf(k));
                soff[s + 1] = (long long)sdat.size();
            }
        }
        if (policy >= 2 || keepAll) buildRev();
        if (policy >= 2) {  // mirrored order: pick the successor whose mirror image the base order picks
            vector<int> n2(N);
            for (int s = 0; s < N; s++) { int x = nxt[rev[s]]; n2[s] = x < 0 ? -1 : rev[x]; }
            nxt.swap(n2);
        }
        term.assign(N, -1);
        vector<int> stack;
        for (int s = 0; s < N; s++) {
            if (term[s] >= 0) continue;
            stack.clear();
            int x = s;
            while (term[x] < 0 && nxt[x] >= 0) { stack.push_back(x); x = nxt[x]; }
            int t = term[x] >= 0 ? term[x] : x;
            term[x] = t;
            for (int y : stack) term[y] = t;
        }
    }
    int reseed(int t, int rule) const {  // rule 0 = sink, 1 = source
        int a[MAXE], b[MAXE];
        decode(states[t], E, a, b);
        int deg[32];
        memset(deg, 0, sizeof deg);
        for (int i = 0; i < E; i++)
            if (a[i] != b[i]) deg[rule == 0 ? a[i] : b[i]]++;  // out-degree (sink rule) or in-degree (source rule)
        int na[MAXE], nb[MAXE];
        for (int i = 0; i < E; i++) {
            na[i] = a[i]; nb[i] = b[i];
            if (a[i] != b[i]) {
                if (rule == 0 && deg[b[i]] == 0) na[i] = b[i];        // (u,v) into a sink -> (v,v)
                else if (rule == 1 && deg[a[i]] == 0) nb[i] = a[i];   // (u,v) out of a source -> (u,u)
            }
        }
        return indexOf(CZ.run(na, nb, E));
    }
};

static double r3(double x) { return round(x * 1000.0) / 1000.0; }

static void printNum(double x) {  // like Python's repr of a float rounded to 3 places
    char buf[64];
    snprintf(buf, sizeof buf, "%.3f", x);
    char *p = buf + strlen(buf) - 1;
    while (*p == '0' && *(p - 1) != '.') *p-- = 0;
    fputs(buf, stdout);
}

static int FATES_V = -1;  // --fates V: also list every state with V vertices and its fate (stderr)

static void analyse(Model &M, int rule, bool liveDetail, vector<char> *liveOut = nullptr) {
    int N = M.N, E = M.E;
    vector<int> rs(N, -2), C(N);
    for (int s = 0; s < N; s++) {
        int t = M.term[s];
        if (rs[t] == -2) rs[t] = M.reseed(t, rule);
        C[s] = rs[t];
    }
    // attractors of the functional graph
    vector<int> attr(N, -1), depth(N, -1);
    vector<char> color(N, 0);
    vector<int> path, cycId, cycLen;
    for (int s = 0; s < N; s++) {
        if (color[s]) continue;
        path.clear();
        int x = s;
        while (!color[x]) { color[x] = 1; path.push_back(x); x = C[x]; }
        if (color[x] == 1) {
            size_t pos = path.size();
            while (path[pos - 1] != x) pos--;
            pos--;
            int cid = path[pos];
            for (size_t q = pos; q < path.size(); q++) cid = min(cid, path[q]);
            for (size_t q = pos; q < path.size(); q++) { attr[path[q]] = cid; depth[path[q]] = 0; }
            cycId.push_back(cid); cycLen.push_back((int)(path.size() - pos));
        }
        for (size_t q = path.size(); q-- > 0;) {
            int y = path[q];
            if (depth[y] < 0) { depth[y] = depth[C[y]] + 1; attr[y] = attr[C[y]]; }
            color[y] = 2;
        }
    }
    int ncyc = (int)cycId.size();
    vector<int> basin(N, 0);
    int maxDepth = 0;
    for (int s = 0; s < N; s++) { basin[attr[s]]++; maxDepth = max(maxDepth, depth[s]); }
    // dead = no splice fires anywhere on the orbit
    vector<char> deadState(N, 0);
    map<int, int> periods;
    long long attractorStates = 0, deadBasin = 0, liveBasin = 0;
    int nDead = 0, nLive = 0, largestBasin = 0, deadWithLoops = 0, deadNotFixed = 0;
    int a[MAXE], b[MAXE];
    for (int i = 0; i < ncyc; i++) {
        int cid = cycId[i];
        bool dead = true;
        int x = cid;
        do { if (M.nxt[x] >= 0) dead = false; x = C[x]; } while (x != cid);
        periods[cycLen[i]]++;
        attractorStates += cycLen[i];
        largestBasin = max(largestBasin, basin[cid]);
        if (dead) {
            nDead++; deadBasin += basin[cid]; deadState[cid] = 1;
            if (cycLen[i] != 1) deadNotFixed++;
            decode(M.states[cid], E, a, b);
            if (numLoops(a, b, E) > 0) deadWithLoops++;
        } else { nLive++; liveBasin += basin[cid]; }
    }
    // entropy of the state distribution after each cycle
    vector<double> H;
    H.push_back(r3(log2((double)N)));
    vector<unsigned> dist(N, 1), nd(N);
    for (int it = 0; it < maxDepth + 1; it++) {
        fill(nd.begin(), nd.end(), 0u);
        for (int s = 0; s < N; s++) nd[C[s]] += dist[s];
        dist.swap(nd);
        double h = 0;
        for (int s = 0; s < N; s++)
            if (dist[s]) { double p = (double)dist[s] / N; h -= p * log2(p); }
        H.push_back(r3(h));
    }
    // live share by vertex count of the starting state
    map<int, pair<long long, long long>> byV;
    for (int s = 0; s < N; s++) {
        decode(M.states[s], E, a, b);
        int V = numVerts(a, b, E);
        byV[V].second++;
        if (!deadState[attr[s]]) byV[V].first++;
    }
    if (FATES_V >= 0)
        for (int s = 0; s < N; s++) {
            decode(M.states[s], E, a, b);
            if (numVerts(a, b, E) != FATES_V) continue;
            fprintf(stderr, "FATE %s %s depth=%d |", rule == 0 ? "sink" : "source",
                    deadState[attr[s]] ? "dead" : "live", depth[s]);
            for (int q = 0; q < E; q++) fprintf(stderr, " %d %d", a[q], b[q]);
            fprintf(stderr, "\n");
        }
    printf("{\"E\": %d, \"rule\": \"%s\", \"policy\": \"%s\", \"states\": %d, \"bits_initial\": ", E,
           rule == 0 ? "sink" : "source", M.policyName(), N);
    printNum(H[0]);
    printf(", \"bits_after_cycle\": [");
    for (size_t i = 1; i < H.size(); i++) { if (i > 1) printf(", "); printNum(H[i]); }
    printf("], \"bits_forgotten_total\": ");
    printNum(r3(H[0] - H.back()));
    printf(", \"attractors\": %d, \"attractor_states\": %lld, \"periods\": {", ncyc, attractorStates);
    bool first = true;
    for (auto &kv : periods) { printf("%s\"%d\": %d", first ? "" : ", ", kv.first, kv.second); first = false; }
    printf("}, \"dead_attractors\": %d, \"share_ending_dead\": ", nDead);
    printNum(r3((double)deadBasin / N));
    printf(", \"live_attractors\": %d, \"largest_basin\": %d, \"longest_transient_cycles\": %d, \"share_ending_live\": ",
           nLive, largestBasin, maxDepth);
    printNum(r3((double)liveBasin / N));
    printf(", \"states_ending_live\": %lld, \"dead_with_loops\": %d, \"dead_not_fixed_points\": %d", liveBasin,
           deadWithLoops, deadNotFixed);
    printf(", \"live_share_by_V\": {");
    first = true;
    for (auto &kv : byV) {
        printf("%s\"%d\": ", first ? "" : ", ", kv.first);
        printNum(r3((double)kv.second.first / kv.second.second));
        first = false;
    }
    printf("}, \"live_by_V\": {");
    first = true;
    for (auto &kv : byV) { printf("%s\"%d\": %lld", first ? "" : ", ", kv.first, kv.second.first); first = false; }
    printf("}, \"states_by_V\": {");
    first = true;
    for (auto &kv : byV) { printf("%s\"%d\": %lld", first ? "" : ", ", kv.first, kv.second.second); first = false; }
    printf("}");
    if (liveDetail) {
        printf(", \"live\": [");
        bool f2 = true;
        for (int i = 0; i < ncyc; i++) {
            int cid = cycId[i];
            if (deadState[cid]) continue;
            bool isDead = true;
            int x = cid;
            do { if (M.nxt[x] >= 0) isDead = false; x = C[x]; } while (x != cid);
            if (isDead) continue;
            decode(M.states[cid], E, a, b);
            printf("%s{\"period\": %d, \"basin\": %d, \"V\": %d, \"splices_per_aeon\": [", f2 ? "" : ", ", cycLen[i],
                   basin[cid], numVerts(a, b, E));
            f2 = false;
            x = cid;
            bool f3 = true;
            do {
                int a2[MAXE], b2[MAXE];
                decode(M.states[x], E, a, b);
                decode(M.states[M.term[x]], E, a2, b2);
                printf("%s%d", f3 ? "" : ", ", numLoops(a, b, E) - numLoops(a2, b2, E));
                f3 = false;
                x = C[x];
            } while (x != cid);
            printf("], \"state\": [");
            decode(M.states[cid], E, a, b);
            for (int q = 0; q < E; q++) printf("%s[%d, %d]", q ? ", " : "", a[q], b[q]);
            printf("]}");
        }
        printf("]");
    }
    printf("}\n");
    fflush(stdout);
    if (liveOut) {
        liveOut->assign(N, 0);
        for (int s = 0; s < N; s++) (*liveOut)[s] = !deadState[attr[s]];
    }
}

// ------------------------------------------------- policy-free analysis
// Every update order at once. Put all moves in one graph H:
//   a state with matches  -> each of its splice successors,
//   a state with no match -> its reseeded state (the new big bang).
// A frozen state is a matchless state that reseeds to itself. A state is
//   doomed     if every update order eventually freezes it
//              (no infinite path in H avoids the frozen states),
//   immortal   if no update order can ever freeze it
//              (no path in H reaches a frozen state),
//   contingent if its fate depends on the order.
static void multiway(const Model &M, int rule, const vector<char> *detLive, vector<char> &cls) {
    int N = M.N, E = M.E;
    vector<int> rs(N, -1);
    vector<char> dead(N, 0);
    long long nDead = 0, nTerminal = 0;
    for (int s = 0; s < N; s++)
        if (M.soff[s] == M.soff[s + 1]) {
            rs[s] = M.reseed(s, rule);
            nTerminal++;
            if (rs[s] == s) { dead[s] = 1; nDead++; }
        }
    // reverse links of H
    vector<long long> roff(N + 1, 0);
    for (int s = 0; s < N; s++) {
        if (rs[s] >= 0) roff[rs[s] + 1]++;
        else for (long long q = M.soff[s]; q < M.soff[s + 1]; q++) roff[M.sdat[q] + 1]++;
    }
    for (int s = 0; s < N; s++) roff[s + 1] += roff[s];
    vector<int> rdat(roff[N]);
    {
        vector<long long> fill(roff.begin(), roff.end() - 1);
        for (int s = 0; s < N; s++) {
            if (rs[s] >= 0) rdat[fill[rs[s]]++] = s;
            else for (long long q = M.soff[s]; q < M.soff[s + 1]; q++) rdat[fill[M.sdat[q]]++] = s;
        }
    }
    vector<char> canFreeze(N, 0), removed(N, 0);
    vector<int> queue;
    for (int s = 0; s < N; s++) if (dead[s]) { canFreeze[s] = 1; queue.push_back(s); }
    for (size_t h = 0; h < queue.size(); h++) {
        int x = queue[h];
        for (long long q = roff[x]; q < roff[x + 1]; q++) {
            int p = rdat[q];
            if (!canFreeze[p]) { canFreeze[p] = 1; queue.push_back(p); }
        }
    }
    vector<int> outLive(N, 0);
    for (int s = 0; s < N; s++) {
        if (dead[s]) continue;
        if (rs[s] >= 0) outLive[s] = !dead[rs[s]];
        else for (long long q = M.soff[s]; q < M.soff[s + 1]; q++) if (!dead[M.sdat[q]]) outLive[s]++;
    }
    queue.clear();
    for (int s = 0; s < N; s++) if (!dead[s] && outLive[s] == 0) { removed[s] = 1; queue.push_back(s); }
    for (size_t h = 0; h < queue.size(); h++) {
        int x = queue[h];
        for (long long q = roff[x]; q < roff[x + 1]; q++) {
            int p = rdat[q];
            if (dead[p] || removed[p]) continue;
            if (--outLive[p] == 0) { removed[p] = 1; queue.push_back(p); }
        }
    }
    cls.assign(N, 0);
    for (int s = 0; s < N; s++) cls[s] = (char)((dead[s] || removed[s]) ? 0 : (canFreeze[s] ? 1 : 2));
    // can escape: some order reaches an immortal state. Every other state
    // freezes with probability 1 if matches are picked at random.
    vector<char> canEscape(N, 0);
    queue.clear();
    for (int s = 0; s < N; s++) if (cls[s] == 2) { canEscape[s] = 1; queue.push_back(s); }
    for (size_t h = 0; h < queue.size(); h++) {
        int x = queue[h];
        for (long long q = roff[x]; q < roff[x + 1]; q++) {
            int p = rdat[q];
            if (!canEscape[p]) { canEscape[p] = 1; queue.push_back(p); }
        }
    }
    long long cnt[3] = {0, 0, 0}, violations = 0, nEscape = 0;
    map<int, array<long long, 4>> byV;
    int a[MAXE], b[MAXE];
    for (int s = 0; s < N; s++) {
        int c = cls[s];
        cnt[c]++;
        nEscape += canEscape[s];
        decode(M.states[s], E, a, b);
        auto &row = byV[numVerts(a, b, E)];
        row[c]++;
        row[3] += canEscape[s];
        if (detLive) {  // the single-order result must be allowed by the all-orders result
            if ((*detLive)[s] && c == 0) violations++;
            if (!(*detLive)[s] && c == 2) violations++;
        }
    }
    printf("{\"E\": %d, \"rule\": \"%s\", \"analysis\": \"all update orders\", \"states\": %d, "
           "\"doomed\": %lld, \"contingent\": %lld, \"immortal\": %lld, \"can_reach_immortal\": %lld, "
           "\"frozen_states\": %lld, \"matchless_states\": %lld, \"splice_links\": %zu, "
           "\"policy_check_violations\": %lld, \"by_V\": {",
           E, rule == 0 ? "sink" : "source", N, cnt[0], cnt[1], cnt[2], nEscape, nDead, nTerminal, M.sdat.size(),
           violations);
    bool first = true;
    for (auto &kv : byV) {
        printf("%s\"%d\": [%lld, %lld, %lld, %lld]", first ? "" : ", ", kv.first, kv.second[0], kv.second[1],
               kv.second[2], kv.second[3]);
        first = false;
    }
    printf("}}\n");
    fflush(stdout);
}

// Second route to the same classification, used as a cross-check
// (--terminals): build for every state the set T(s) of terminal states its
// aeon can end in, and work on whole cycles s -> reseed(t), t in T(s). Also
// counts how many states have an order-dependent ending.
struct Terminals {
    vector<long long> off;
    vector<int> len, dat;
};

static void computeTerminals(const Model &M, Terminals &W) {
    int N = M.N, E = M.E;
    int a[MAXE], b[MAXE];
    vector<vector<int>> bucket(E + 1);
    for (int s = 0; s < N; s++) {
        decode(M.states[s], E, a, b);
        bucket[numLoops(a, b, E)].push_back(s);
    }
    W.off.assign(N, 0); W.len.assign(N, 0); W.dat.clear();
    vector<int> tmp;
    for (int l = 0; l <= E; l++)  // a splice removes one loop, so successors are done first
        for (int s : bucket[l]) {
            tmp.clear();
            if (M.soff[s] == M.soff[s + 1]) tmp.push_back(s);
            else {
                for (long long q = M.soff[s]; q < M.soff[s + 1]; q++) {
                    int x = M.sdat[q];
                    tmp.insert(tmp.end(), W.dat.begin() + W.off[x], W.dat.begin() + W.off[x] + W.len[x]);
                }
                sort(tmp.begin(), tmp.end());
                tmp.erase(unique(tmp.begin(), tmp.end()), tmp.end());
            }
            W.off[s] = (long long)W.dat.size();
            W.len[s] = (int)tmp.size();
            W.dat.insert(W.dat.end(), tmp.begin(), tmp.end());
        }
}

static void multiwayByCycles(const Model &M, const Terminals &W, int rule, const vector<char> &clsH) {
    int N = M.N, E = M.E;
    vector<int> rs(N, -2);
    vector<long long> goff(N + 1, 0);
    vector<int> gdat, tmp;
    long long orderDependent = 0, maxT = 0;
    for (int s = 0; s < N; s++) {
        tmp.clear();
        for (long long q = W.off[s]; q < W.off[s] + W.len[s]; q++) {
            int t = W.dat[q];
            if (rs[t] == -2) rs[t] = M.reseed(t, rule);
            tmp.push_back(rs[t]);
        }
        if (W.len[s] > 1) orderDependent++;
        maxT = max(maxT, (long long)W.len[s]);
        sort(tmp.begin(), tmp.end());
        tmp.erase(unique(tmp.begin(), tmp.end()), tmp.end());
        gdat.insert(gdat.end(), tmp.begin(), tmp.end());
        goff[s + 1] = (long long)gdat.size();
    }
    vector<char> dead(N, 0);
    for (int s = 0; s < N; s++) dead[s] = (M.soff[s] == M.soff[s + 1]) && rs[s] == s;
    vector<long long> roff(N + 1, 0);
    for (int g : gdat) roff[g + 1]++;
    for (int s = 0; s < N; s++) roff[s + 1] += roff[s];
    vector<int> rdat(gdat.size());
    {
        vector<long long> fill(roff.begin(), roff.end() - 1);
        for (int s = 0; s < N; s++)
            for (long long q = goff[s]; q < goff[s + 1]; q++) rdat[fill[gdat[q]]++] = s;
    }
    vector<char> canFreeze(N, 0), removed(N, 0);
    vector<int> queue;
    for (int s = 0; s < N; s++) if (dead[s]) { canFreeze[s] = 1; queue.push_back(s); }
    for (size_t h = 0; h < queue.size(); h++) {
        int x = queue[h];
        for (long long q = roff[x]; q < roff[x + 1]; q++) {
            int p = rdat[q];
            if (!canFreeze[p]) { canFreeze[p] = 1; queue.push_back(p); }
        }
    }
    vector<int> outLive(N, 0);
    for (int s = 0; s < N; s++)
        if (!dead[s])
            for (long long q = goff[s]; q < goff[s + 1]; q++) if (!dead[gdat[q]]) outLive[s]++;
    queue.clear();
    for (int s = 0; s < N; s++) if (!dead[s] && outLive[s] == 0) { removed[s] = 1; queue.push_back(s); }
    for (size_t h = 0; h < queue.size(); h++) {
        int x = queue[h];
        for (long long q = roff[x]; q < roff[x + 1]; q++) {
            int p = rdat[q];
            if (dead[p] || removed[p]) continue;
            if (--outLive[p] == 0) { removed[p] = 1; queue.push_back(p); }
        }
    }
    long long disagree = 0;
    for (int s = 0; s < N; s++) {
        int c = (dead[s] || removed[s]) ? 0 : (canFreeze[s] ? 1 : 2);
        if (c != clsH[s]) disagree++;
    }
    printf("{\"E\": %d, \"rule\": \"%s\", \"analysis\": \"aeon endings\", \"states\": %d, "
           "\"order_dependent_states\": %lld, \"max_endings\": %lld, \"ending_links\": %zu, \"cycle_links\": %zu, "
           "\"classification_disagreements\": %lld}\n",
           E, rule == 0 ? "sink" : "source", N, orderDependent, maxT, W.dat.size(), gdat.size(), disagree);
    fflush(stdout);
}

static void reportMemory() {  // peak resident memory, Linux only
    FILE *f = fopen("/proc/self/status", "r");
    if (!f) return;
    char line[256];
    while (fgets(line, sizeof line, f))
        if (!strncmp(line, "VmHWM:", 6)) fprintf(stderr, "peak memory %s", line + 6);
    fclose(f);
}

int main(int argc, char **argv) {
    if (argc >= 2 && string(argv[1]) == "--canon") {
        int E;
        while (scanf("%d", &E) == 1) {
            int a[MAXE], b[MAXE];
            for (int i = 0; i < E; i++) if (scanf("%d %d", &a[i], &b[i]) != 2) return 1;
            u128 key = CZ.run(a, b, E);
            decode(key, E, a, b);
            for (int i = 0; i < E; i++) printf("%s%d %d", i ? " " : "", a[i], b[i]);
            printf("\n");
        }
        return 0;
    }
    int maxE = 6, minE = 2, policy = 0;
    bool liveDetail = false, doMultiway = false, doTerminals = false;
    vector<string> pos;
    for (int i = 1; i < argc; i++) {
        string s = argv[i];
        if (s == "--live") liveDetail = true;
        else if (s == "--fates" && i + 1 < argc) FATES_V = atoi(argv[++i]);
        else if (s == "--multiway") doMultiway = true;
        else if (s == "--terminals") doMultiway = doTerminals = true;
        else if (s == "max") policy = 1;
        else if (s == "min") policy = 0;
        else if (s == "mirror-min") policy = 2;
        else if (s == "mirror-max") policy = 3;
        else pos.push_back(s);
    }
    if (pos.size() >= 1) maxE = atoi(pos[0].c_str());
    if (pos.size() >= 2) minE = atoi(pos[1].c_str());
    if (maxE > MAXE || maxE < 1) { fprintf(stderr, "E out of range\n"); return 1; }
    vector<u128> layer(1, (u128)0);
    for (int E = 1; E <= maxE; E++) {
        layer = nextLayer(layer, E);
        fprintf(stderr, "E=%d states=%zu canon_calls=%llu nodes=%llu\n", E, layer.size(), CZ.calls, CZ.nodes);
        if (E < minE) continue;
        Model M;
        M.E = E; M.policy = policy; M.keepAll = doMultiway;
        M.states.swap(layer);  // no copy: the layer is handed back below
        M.buildDynamics();
        fprintf(stderr, "E=%d dynamics built canon_calls=%llu nodes=%llu\n", E, CZ.calls, CZ.nodes);
        vector<char> live0, live1;
        analyse(M, 0, liveDetail, doMultiway ? &live0 : nullptr);
        analyse(M, 1, liveDetail, doMultiway ? &live1 : nullptr);
        if (doMultiway) {
            // mirror symmetry of the rule: successors of the reversed state are the reversed successors
            long long badSucc = 0, badReseed = 0, badClass = 0;
            vector<int> tmp;
            for (int s = 0; s < M.N; s++) {
                tmp.clear();
                for (long long q = M.soff[s]; q < M.soff[s + 1]; q++) tmp.push_back(M.rev[M.sdat[q]]);
                sort(tmp.begin(), tmp.end());
                int r = M.rev[s];
                bool same = (long long)tmp.size() == M.soff[r + 1] - M.soff[r];
                for (size_t q = 0; same && q < tmp.size(); q++) same = tmp[q] == M.sdat[M.soff[r] + q];
                if (!same) badSucc++;
                if (M.soff[s] == M.soff[s + 1] && M.rev[M.reseed(s, 0)] != M.reseed(M.rev[s], 1)) badReseed++;
            }
            vector<char> cls0, cls1;
            multiway(M, 0, &live0, cls0);
            multiway(M, 1, &live1, cls1);
            for (int s = 0; s < M.N; s++) if (cls1[M.rev[s]] != cls0[s]) badClass++;
            if (doTerminals) {
                Terminals W;
                computeTerminals(M, W);
                multiwayByCycles(M, W, 0, cls0);
                multiwayByCycles(M, W, 1, cls1);
            }
            fprintf(stderr, "E=%d mirror checks: successor sets %lld, reseed %lld, classes %lld violations\n", E,
                    badSucc, badReseed, badClass);
        }
        layer.swap(M.states);
    }
    reportMemory();
    return 0;
}
