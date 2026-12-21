// audit_v4.cpp -- audit of 2026-12-20. A second implementation of the
// four-vertex test of DEEPER.md section 4, sharing no code with
// ccc_small_v.cpp: universes are identified by nauty's canonical labelling of
// the graph in which every arrow is a node (ccc_small_v.cpp takes the smallest
// 4 x 4 matrix over the 24 relabellings), the rule works on edge lists, and
// classes are found by reachability on the immortal universes.
// Build: g++ -O2 -std=c++17 -I NAUTY -o audit_v4 audit_v4.cpp NAUTY/nauty.a
// Usage: ./audit_v4 EMIN EMAX      (universes on at most 4 vertices)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <array>
#include <unordered_map>
#include <algorithm>
#include <string>
#include "nauty.h"
#include "nautinv.h"
typedef unsigned __int128 u128;
typedef std::vector<std::pair<int,int>> Edges;
static const int MAXV = 4;
struct KeyHash { size_t operator()(const u128& k) const { uint64_t a = (uint64_t)k, b = (uint64_t)(k >> 64); a ^= b * 0x9e3779b97f4a7c15ULL; a ^= a >> 31; a *= 0xbf58476d1ce4e5b9ULL; a ^= a >> 29; return (size_t)a; } };
static DEFAULTOPTIONS_DIGRAPH(options);
// canonical key of an edge list: number of vertices and the count matrix in nauty's canonical vertex order
static bool canon(const Edges& e0, u128& key) {
    int name[64]; for (int i = 0; i < 64; ++i) name[i] = -1; int V = 0;
    Edges e = e0;
    for (auto& p : e) { if (name[p.first] < 0) name[p.first] = V++; if (name[p.second] < 0) name[p.second] = V++; }
    if (V > MAXV) return false;
    int E = (int)e.size(), n = V + E; graph g[64], cg[64]; int lab[64], ptn[64], orbits[64]; statsblk stats;
    EMPTYGRAPH(g, 1, n);
    for (int k = 0; k < E; ++k) { ADDONEARC(g, name[e[k].first], V + k, 1); ADDONEARC(g, V + k, name[e[k].second], 1); }
    for (int i = 0; i < n; ++i) { lab[i] = i; ptn[i] = 1; }
    ptn[V - 1] = 0; ptn[n - 1] = 0;
    densenauty(g, lab, ptn, orbits, &options, &stats, 1, n, cg);
    int pos[64]; for (int i = 0; i < V; ++i) pos[lab[i]] = i;
    int M[MAXV][MAXV] = {{0}};
    for (int k = 0; k < E; ++k) M[pos[name[e[k].first]]][pos[name[e[k].second]]]++;
    key = (u128)V;
    for (int i = 0; i < MAXV; ++i) for (int j = 0; j < MAXV; ++j) key = (key << 6) | (u128)M[i][j];
    return true;
}
static Edges decode(u128 key) {
    int M[MAXV][MAXV];
    for (int i = MAXV - 1; i >= 0; --i) for (int j = MAXV - 1; j >= 0; --j) { M[i][j] = (int)(key & 63); key >>= 6; }
    Edges e; for (int i = 0; i < MAXV; ++i) for (int j = 0; j < MAXV; ++j) for (int c = 0; c < M[i][j]; ++c) e.push_back({i, j});
    return e;
}
int main(int argc, char** argv) {
    int emin = atoi(argv[1]), emax = atoi(argv[2]);
    options.getcanon = TRUE; options.defaultptn = FALSE;
    std::vector<u128> cur; { u128 k; Edges a = {{0,0}}; canon(a, k); cur.push_back(k); Edges b = {{0,1}}; canon(b, k); cur.push_back(k); }
    for (int E = 1; E <= emax; ++E) {
        if (E > 1) {   // extend every universe with E-1 arrows by one arrow in every possible way
            std::unordered_map<u128, char, KeyHash> seen; std::vector<u128> nxt;
            for (u128 k0 : cur) {
                Edges e = decode(k0); int V = 0; for (auto& p : e) V = std::max(V, std::max(p.first, p.second) + 1);
                for (int u = 0; u < V + 2; ++u) for (int w = 0; w < V + 2; ++w) {
                    Edges f = e; f.push_back({u, w}); u128 k;
                    if (!canon(f, k)) continue;
                    if (seen.emplace(k, 1).second) nxt.push_back(k);
                }
            }
            cur.swap(nxt);
        }
        if (E < emin) continue;
        size_t N = cur.size(); std::unordered_map<u128, uint32_t, KeyHash> id; id.reserve(N * 2);
        for (size_t i = 0; i < N; ++i) id[cur[i]] = (uint32_t)i;
        std::vector<uint32_t> off(N + 1, 0), dat; std::vector<char> frozen(N, 0), restartEdge(N, 0);
        unsigned long long matchesTotal = 0, missing = 0;
        for (size_t i = 0; i < N; ++i) {
            Edges e = decode(cur[i]); std::vector<uint32_t> succ;
            for (size_t x = 0; x < e.size(); ++x) if (e[x].first == e[x].second) {
                int a = e[x].first;
                for (size_t y = 0; y < e.size(); ++y) { int b = e[y].first, c = e[y].second; if (b == c || b == a || c == a) continue;
                    ++matchesTotal; Edges t; for (size_t z = 0; z < e.size(); ++z) if (z != x && z != y) t.push_back(e[z]);
                    t.push_back({a, b}); t.push_back({c, a}); u128 k; canon(t, k); auto it = id.find(k); if (it == id.end()) { ++missing; continue; } succ.push_back(it->second); }
            }
            if (succ.empty()) {   // matchless: sink restart
                int out[8] = {0}; for (auto& p : e) if (p.first != p.second) out[p.first]++;
                Edges t = e; bool changed = false; for (auto& p : t) if (p.first != p.second && out[p.second] == 0) { p.first = p.second; changed = true; }
                if (!changed) frozen[i] = 1; else { u128 k; canon(t, k); auto it = id.find(k); if (it == id.end()) ++missing; else { succ.push_back(it->second); restartEdge[i] = 1; } }
            }
            std::sort(succ.begin(), succ.end()); succ.erase(std::unique(succ.begin(), succ.end()), succ.end());
            for (uint32_t s : succ) dat.push_back(s); off[i + 1] = (uint32_t)dat.size();
        }
        // who can reach a frozen universe: backward search
        std::vector<uint32_t> roff(N + 1, 0), rdat(dat.size());
        for (uint32_t s : dat) roff[s + 1]++; for (size_t i = 0; i < N; ++i) roff[i + 1] += roff[i];
        { std::vector<uint32_t> fill(roff.begin(), roff.end() - 1); for (size_t i = 0; i < N; ++i) for (uint32_t k = off[i]; k < off[i + 1]; ++k) rdat[fill[dat[k]]++] = (uint32_t)i; }
        std::vector<char> can(N, 0); std::vector<uint32_t> st; size_t nfrozen = 0;
        for (size_t i = 0; i < N; ++i) if (frozen[i]) { can[i] = 1; st.push_back((uint32_t)i); ++nfrozen; }
        while (!st.empty()) { uint32_t v = st.back(); st.pop_back(); for (uint32_t k = roff[v]; k < roff[v + 1]; ++k) if (!can[rdat[k]]) { can[rdat[k]] = 1; st.push_back(rdat[k]); } }
        std::vector<uint32_t> imm; for (size_t i = 0; i < N; ++i) if (!can[i]) imm.push_back((uint32_t)i);
        // closed classes among the immortal universes, by mutual reachability
        size_t m = imm.size(); std::unordered_map<uint32_t, int> loc; for (size_t i = 0; i < m; ++i) loc[imm[i]] = (int)i;
        std::vector<std::vector<char>> reach(m, std::vector<char>(m, 0));
        for (size_t i = 0; i < m; ++i) { std::vector<int> q = {(int)i}; reach[i][i] = 1; while (!q.empty()) { int v = q.back(); q.pop_back(); uint32_t g = imm[v]; for (uint32_t k = off[g]; k < off[g + 1]; ++k) { int w = loc.at(dat[k]); if (!reach[i][w]) { reach[i][w] = 1; q.push_back(w); } } } }
        std::vector<int> cls(m, -1); int ncls = 0; std::string classes;
        int clocksFound = 0, others = 0;
        for (size_t i = 0; i < m; ++i) if (cls[i] < 0) {
            std::vector<int> mem; for (size_t j = 0; j < m; ++j) if (reach[i][j] && reach[j][i]) { cls[j] = ncls; mem.push_back((int)j); }
            bool closed = true; for (int v : mem) for (size_t j = 0; j < m; ++j) if (reach[v][j] && !reach[j][v]) closed = false;
            ++ncls; if (!closed) continue;
            // a doubling clock k x (2^n + 1): the matchless members are exactly the n + 1 fat paths (k, k 2^i, E - k - k 2^i), i = 0..n
            int bangs = 0, ck = -1, cn = -1; bool allFat = true; std::vector<int> is;
            for (int v : mem) { uint32_t g = imm[v]; if (!restartEdge[g]) continue; ++bangs;
                Edges e = decode(cur[g]); int V = 0; for (auto& p : e) V = std::max(V, std::max(p.first, p.second) + 1);
                bool fat = false;
                if (V == 3) for (int b = 0; b < 3 && !fat; ++b) for (int a = 0; a < 3 && !fat; ++a) for (int c = 0; c < 3 && !fat; ++c) { if (a == b || a == c || b == c) continue;
                    int k = 0, j = 0, l = 0, bad = 0; for (auto& p : e) { if (p.first == a && p.second == b) ++k; else if (p.first == b && p.second == c) ++j; else if (p.first == b && p.second == b) ++l; else ++bad; }
                    if (bad || k < 1 || j < 1) continue;
                    if ((k + j + l) % k || j % k) continue; int q = (k + j + l) / k - 1, r = j / k;   // need q = 2^n and r = 2^i <= q
                    if (q >= 1 && (q & (q - 1)) == 0 && (r & (r - 1)) == 0 && r <= q) { int n = 0; while ((1 << n) < q) ++n; int i = 0; while ((1 << i) < r) ++i;
                        if (ck < 0) { ck = k; cn = n; } if (ck == k && cn == n) { fat = true; is.push_back(i); } } }
                if (!fat) allFat = false;
            }
            std::sort(is.begin(), is.end()); bool isClock = allFat && ck > 0 && (int)is.size() == cn + 1 && bangs == cn + 1;
            for (int i = 0; isClock && i <= cn; ++i) if (is[i] != i) isClock = false;
            if (isClock) ++clocksFound; else ++others;
            char buf[160]; snprintf(buf, sizeof buf, "%s{\"states\": %zu, \"big_bangs_per_lap\": %d, \"clock_k_n\": %s}", classes.empty() ? "" : ", ", mem.size(), bangs, isClock ? ("[" + std::to_string(ck) + ", " + std::to_string(cn) + "]").c_str() : "null");
            classes += buf;
        }
        int predicted = 0; for (int n = 0; n < 6; ++n) if (E % ((1 << n) + 1) == 0) ++predicted;
        printf("{\"E\": %d, \"max_vertices\": 4, \"states\": %zu, \"frozen_states\": %zu, \"matches\": %llu, \"successors_not_found\": %llu, \"immortal\": %zu, \"closed_classes_without_a_frozen_state\": %d, \"doubling_clocks\": %d, \"clocks_predicted\": %d, \"other_closed_classes\": %d, \"classes\": [%s]}\n",
               E, N, nfrozen, matchesTotal, missing, m, clocksFound + others, clocksFound, predicted, others, classes.c_str());
        fflush(stdout);
    }
    return 0;
}
