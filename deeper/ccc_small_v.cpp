// ccc_small_v.cpp
//
// Closed classes without a frozen state among the universes with at most V
// vertices (V = 3 or 4, chosen at compile time), for any number of edges E.
//
// Vertex counts never grow (a splice keeps every vertex, a restart can only
// drop one), so these universes are a closed sub-universe for every E. A
// closed class found here is a closed class of the full system.
//
// This program shares no code with ccc_random.cpp, audit/audit.cpp or
// ccc_clocks.py: a state is a V x V matrix of edge counts, its canonical form
// is the smallest matrix over all V! relabellings, and the classes are found
// by plain reachability.
//
// Build:  g++ -O2 -std=c++17 -DV=4 -o ccc_small_v4 ccc_small_v.cpp
// Usage:  ./ccc_small_v4 MIN_E MAX_E        one JSON row per E
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unordered_map>
#include <vector>

#ifndef V
#define V 4
#endif
static const int C = V * V;
typedef std::array<uint8_t, C> Mat;

static std::vector<std::array<int, C>> PERMS;      // cell maps of the V! relabellings

static void initPerms() {
    std::array<int, V> p;
    for (int i = 0; i < V; ++i) p[i] = i;
    do {
        std::array<int, C> m;
        for (int u = 0; u < V; ++u)
            for (int v = 0; v < V; ++v) m[u * V + v] = p[u] * V + p[v];
        PERMS.push_back(m);
    } while (std::next_permutation(p.begin(), p.end()));
}

static Mat canon(const Mat& a) {
    Mat best = a;
    for (const auto& pm : PERMS) {
        Mat t;
        for (int i = 0; i < C; ++i) t[i] = a[pm[i]];
        if (memcmp(t.data(), best.data(), C) < 0) best = t;
    }
    return best;
}

struct MatHash {
    size_t operator()(const Mat& a) const {
        uint64_t h = 1469598103934665603ULL;
        for (int i = 0; i < C; ++i) { h ^= a[i]; h *= 1099511628211ULL; }
        return (size_t)h;
    }
};

static int nvert(const Mat& a) {
    int n = 0;
    for (int v = 0; v < V; ++v) {
        bool used = false;
        for (int w = 0; w < V; ++w) used = used || a[v * V + w] || a[w * V + v];
        n += used;
    }
    return n;
}

// (k, j, l) if the state is k edges a->b, j edges b->c, l loops on b and nothing else
static bool fatPath(const Mat& a, int& k, int& j, int& l) {
    int tot = 0;
    for (int i = 0; i < C; ++i) tot += a[i];
    for (int x = 0; x < V; ++x)
        for (int y = 0; y < V; ++y)
            for (int z = 0; z < V; ++z) {
                if (x == y || x == z || y == z) continue;
                k = a[x * V + y]; j = a[y * V + z]; l = a[y * V + y];
                if (k && j && k + j + l == tot) return true;
            }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s MIN_E MAX_E\n", argv[0]); return 2; }
    int minE = atoi(argv[1]), maxE = atoi(argv[2]);
    initPerms();
    std::vector<Mat> layer(1);
    layer[0].fill(0);
    for (int E = 1; E <= maxE; ++E) {
        std::unordered_map<Mat, uint32_t, MatHash> index;
        std::vector<Mat> states;
        for (const Mat& s : layer)
            for (int c = 0; c < C; ++c) {
                Mat t = s;
                ++t[c];
                t = canon(t);
                if (index.emplace(t, (uint32_t)states.size()).second) states.push_back(t);
            }
        layer = states;
        if (E < minE) continue;
        const uint32_t N = (uint32_t)states.size();
        // moves: splice successors, or the restarted state when there is no match
        std::vector<uint32_t> off(N + 1, 0), adj;
        std::vector<uint8_t> matchless(N, 0), frozen(N, 0);
        for (uint32_t i = 0; i < N; ++i) {
            const Mat& s = states[i];
            size_t before = adj.size();
            for (int a = 0; a < V; ++a) {
                if (!s[a * V + a]) continue;
                for (int b = 0; b < V; ++b)
                    for (int c = 0; c < V; ++c) {
                        if (b == c || b == a || c == a || !s[b * V + c]) continue;
                        Mat t = s;
                        --t[a * V + a]; --t[b * V + c]; ++t[a * V + b]; ++t[c * V + a];
                        adj.push_back(index.at(canon(t)));
                    }
            }
            if (adj.size() == before) {
                matchless[i] = 1;
                Mat t = s;
                for (int v = 0; v < V; ++v) {
                    int out = 0;
                    for (int w = 0; w < V; ++w) if (w != v) out += s[v * V + w];
                    if (out) continue;
                    for (int u = 0; u < V; ++u)
                        if (u != v && s[u * V + v]) { t[v * V + v] += s[u * V + v]; t[u * V + v] = 0; }
                }
                uint32_t r = index.at(canon(t));
                frozen[i] = (r == i);
                adj.push_back(r);
            }
            off[i + 1] = (uint32_t)adj.size();
        }
        // states that can reach a frozen state: backward closure
        std::vector<uint32_t> roff(N + 1, 0), radj(adj.size());
        for (uint32_t x : adj) ++roff[x + 1];
        for (uint32_t i = 0; i < N; ++i) roff[i + 1] += roff[i];
        { std::vector<uint32_t> pos(roff.begin(), roff.end() - 1);
          for (uint32_t i = 0; i < N; ++i) for (uint32_t k = off[i]; k < off[i + 1]; ++k) radj[pos[adj[k]]++] = i; }
        std::vector<uint8_t> can(N, 0);
        std::vector<uint32_t> stack;
        uint64_t nFrozen = 0;
        for (uint32_t i = 0; i < N; ++i) if (frozen[i]) { can[i] = 1; stack.push_back(i); ++nFrozen; }
        while (!stack.empty()) {
            uint32_t x = stack.back(); stack.pop_back();
            for (uint32_t k = roff[x]; k < roff[x + 1]; ++k) if (!can[radj[k]]) { can[radj[k]] = 1; stack.push_back(radj[k]); }
        }
        std::vector<uint32_t> imm;
        std::array<uint64_t, V + 1> immByV{}; 
        for (uint32_t i = 0; i < N; ++i) if (!can[i]) { imm.push_back(i); ++immByV[nvert(states[i])]; }
        // closed classes among the immortal states
        std::unordered_map<uint32_t, int> cls;
        printf("{\"E\": %d, \"max_vertices\": %d, \"states\": %u, \"frozen_states\": %llu, \"immortal\": %zu, \"immortal_by_vertices\": {", E, V, N,
               (unsigned long long)nFrozen, imm.size());
        for (int v = 1; v <= V; ++v) printf("%s\"%d\": %llu", v > 1 ? ", " : "", v, (unsigned long long)immByV[v]);
        printf("}, \"closed_classes\": [");
        int nClasses = 0, nClocks = 0;
        for (uint32_t s0 : imm) {
            if (cls.count(s0)) continue;
            std::vector<uint32_t> reach{s0};
            std::unordered_map<uint32_t, int> seen{{s0, 1}};
            for (size_t h = 0; h < reach.size(); ++h)
                for (uint32_t k = off[reach[h]]; k < off[reach[h] + 1]; ++k)
                    if (seen.emplace(adj[k], 1).second) reach.push_back(adj[k]);
            // closed class iff every state reached reaches s0 back
            bool closed = true;
            for (uint32_t y : reach) {
                if (y == s0) continue;
                std::vector<uint32_t> r2{y};
                std::unordered_map<uint32_t, int> seen2{{y, 1}};
                bool back = false;
                for (size_t h = 0; h < r2.size() && !back; ++h)
                    for (uint32_t k = off[r2[h]]; k < off[r2[h] + 1]; ++k) {
                        if (adj[k] == s0) { back = true; break; }
                        if (seen2.emplace(adj[k], 1).second) r2.push_back(adj[k]);
                    }
                if (!back) { closed = false; break; }
            }
            if (!closed) { cls[s0] = -1; continue; }
            for (uint32_t y : reach) cls[y] = nClasses;
            // describe it
            int vmin = 99, vmax = 0, bangs = 0, kk = 0;
            bool allFat = true;
            std::vector<std::array<int, 3>> fats;
            for (uint32_t y : reach) {
                int nv = nvert(states[y]);
                vmin = std::min(vmin, nv); vmax = std::max(vmax, nv);
                if (!matchless[y]) continue;
                ++bangs;
                int k, j, l;
                if (fatPath(states[y], k, j, l)) fats.push_back({k, j, l}); else allFat = false;
            }
            std::sort(fats.begin(), fats.end());
            bool clock = allFat && !fats.empty();
            int n = (int)fats.size() - 1;
            if (clock) {
                kk = fats[0][0];
                for (int i = 0; i <= n && clock; ++i)
                    clock = fats[i][0] == kk && fats[i][1] == kk * (1 << i) && fats[i][2] == E - kk - kk * (1 << i);
                clock = clock && kk * ((1 << n) + 1) == E;
            }
            printf("%s{\"size\": %zu, \"vertices\": [%d, %d], \"big_bangs_per_lap\": %d, \"doubling_clock_k_n\": ", nClasses ? ", " : "", reach.size(), vmin,
                   vmax, bangs);
            if (clock) { printf("[%d, %d]", kk, n); ++nClocks; }
            else {
                printf("null, \"states\": [");
                for (size_t q = 0; q < reach.size() && q < 40; ++q) {
                    printf("%s[", q ? ", " : "");
                    bool first = true;
                    for (int u = 0; u < V; ++u) for (int v = 0; v < V; ++v) for (int c = 0; c < states[reach[q]][u * V + v]; ++c) {
                        printf("%s[%d, %d]", first ? "" : ", ", u, v); first = false; }
                    printf("]");
                }
                printf("]");
            }
            printf("}");
            ++nClasses;
        }
        int predicted = 0;
        for (int n = 0; (1 << n) + 1 <= E; ++n) if (E % ((1 << n) + 1) == 0) ++predicted;
        printf("], \"clocks_found\": %d, \"clocks_predicted\": %d, \"other_closed_classes\": %d}\n", nClocks, predicted, nClasses - nClocks);
        fflush(stdout);
    }
    return 0;
}
