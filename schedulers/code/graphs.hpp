// graphs.hpp -- directed multigraphs with loops up to isomorphism, rules, steps, and maximum matchings.
// Used by classify.cpp, halting.cpp and three/three.cpp.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <array>
#include <map>
#include <set>
#include <unordered_map>
#include <algorithm>
#include <functional>
#include "nauty.h"
#include "nautinv.h"
using std::vector; using std::string; using std::pair;
typedef pair<int,int> Edge;
typedef vector<Edge> Graph;            // sorted edge list
struct Rule { vector<Edge> L, R; int nv; int nold; };   // variables 0..nv-1, old ones first (0..nold-1)

static graph g_[64], cg_[64]; static int lab_[64], ptn_[64], orb_[64];
// canonical form: subdivide every edge, colour vertices and edges differently, and let nauty label the result
static string canon(const Graph& G) {
    int E = G.size(); int id[256]; memset(id, -1, sizeof id); int V = 0;
    for (auto& e : G) { if (id[e.first] < 0) id[e.first] = V++; if (id[e.second] < 0) id[e.second] = V++; }
    static DEFAULTOPTIONS_DIGRAPH(options); statsblk stats;
    options.getcanon = TRUE; options.defaultptn = FALSE;
    int n = V + E; if (n > 64) { fprintf(stderr, "too big\n"); exit(3); }
    EMPTYGRAPH(g_, 1, n);
    for (int k = 0; k < E; ++k) { ADDONEARC(g_, id[G[k].first], V + k, 1); ADDONEARC(g_, V + k, id[G[k].second], 1); }
    for (int i = 0; i < n; ++i) { lab_[i] = i; ptn_[i] = 1; }
    if (V) ptn_[V-1] = 0; if (n) ptn_[n-1] = 0;
    if (n) densenauty(g_, lab_, ptn_, orb_, &options, &stats, 1, n, cg_);
    int pos[64]; for (int i = 0; i < n; ++i) pos[lab_[i]] = i;
    vector<pair<char,char>> es(E);
    for (int k = 0; k < E; ++k) es[k] = { (char)pos[id[G[k].first]], (char)pos[id[G[k].second]] };
    std::sort(es.begin(), es.end());
    string s; s.reserve(2*E); for (auto& p : es) { s.push_back(p.first); s.push_back(p.second); }
    return s;
}
static Graph decode(const string& s) { Graph G; for (size_t i = 0; i + 1 < s.size(); i += 2) G.push_back({(int)s[i], (int)s[i+1]}); return G; }
static int nverts(const Graph& G) { int m = -1; for (auto& e : G) m = std::max(m, std::max(e.first, e.second)); return m + 1; }

// all graphs with e edges, for e = 0..Emax
static vector<vector<string>> enumerate(int Emax) {
    vector<vector<string>> lev(Emax + 1); lev[0].push_back("");
    for (int e = 1; e <= Emax; ++e) {
        std::set<string> out;
        for (auto& s : lev[e-1]) { Graph G = decode(s); int V = nverts(G);
            for (int u = 0; u <= V; ++u) for (int v = 0; v <= (u == V ? V + 1 : V); ++v) { Graph H = G; H.push_back({u, v}); out.insert(canon(H)); } }
        lev[e].assign(out.begin(), out.end());
    }
    return lev;
}
// matches of L (injective on variables): bindings of the old variables, distinct edges only, multiplicity respected
static void matches(const Rule& r, const Graph& G, const std::function<void(const int*)>& f) {
    std::map<Edge,int> cnt; for (auto& e : G) cnt[e]++;
    int b[16]; for (int i = 0; i < 16; ++i) b[i] = -1;
    std::function<void(size_t)> rec = [&](size_t i) {
        if (i == r.L.size()) { f(b); return; }
        Edge p = r.L[i];
        for (auto& kv : cnt) { if (kv.second == 0) continue; Edge e = kv.first;
            if ((p.first == p.second) != (e.first == e.second)) continue;
            int s0 = b[p.first], s1 = b[p.second];
            if (s0 >= 0 && s0 != e.first) continue; if (s1 >= 0 && s1 != e.second) continue;
            bool ok = true;
            if (s0 < 0) for (int j = 0; j < r.nold; ++j) if (b[j] == e.first) ok = false;
            if (s1 < 0) for (int j = 0; j < r.nold; ++j) if (b[j] == e.second) ok = false;
            if (!ok) continue;
            b[p.first] = e.first; b[p.second] = e.second; kv.second--;
            rec(i + 1);
            kv.second++; b[p.first] = s0; b[p.second] = s1;
        }
    };
    rec(0);
}
// the result of a step at the match b0; created variables become new vertices
static Graph applyRule(const Rule& r, const Graph& G, const int* b0) {
    int b[16]; for (int i = 0; i < 16; ++i) b[i] = i < 8 ? b0[i] : -1; int V = nverts(G);
    for (int i = r.nold; i < r.nv; ++i) b[i] = V++;
    Graph H = G; for (auto& p : r.L) { Edge e{b[p.first], b[p.second]}; H.erase(std::find(H.begin(), H.end(), e)); }
    for (auto& p : r.R) H.push_back({b[p.first], b[p.second]});
    return H;
}
// the rules are read from rules.txt (gen_rules.py)
static std::map<string,Rule> enumerateRules() {
    std::map<string,Rule> rules; FILE* f = fopen("rules.txt", "r"); int l, r, nold, nv;
    while (fscanf(f, "%d %d %d %d", &nold, &nv, &l, &r) == 4) { Rule R; R.nold = nold; R.nv = nv; string k;
        for (int i = 0; i < l; ++i) { int a, b; fscanf(f, "%d %d", &a, &b); R.L.push_back({a, b}); k += char('a' + a); k += char('a' + b); k += ' '; } k += "-> ";
        for (int i = 0; i < r; ++i) { int a, b; fscanf(f, "%d %d", &a, &b); R.R.push_back({a, b}); k += char('a' + a); k += char('a' + b); k += ' '; }
        rules[k] = R; }
    fclose(f); return rules; }
static vector<Edge> perm(const vector<Edge>& X, const vector<int>& q) { vector<Edge> Y; for (auto& e : X) Y.push_back({q[e.first], q[e.second]}); std::sort(Y.begin(), Y.end()); return Y; }
// exact test on the automorphisms of R (Proposition 5)
static bool forgets(const Rule& r) { std::set<int> vr; for (auto& e : r.R) { vr.insert(e.first); vr.insert(e.second); } for (int i = 0; i < r.nold; ++i) if (!vr.count(i)) return true; return false; }
static bool locallyInvertible(const Rule& r) { if (forgets(r)) return false;
    vector<int> a(r.nv); for (int i = 0; i < r.nv; ++i) a[i] = i; vector<Edge> R = r.R; std::sort(R.begin(), R.end());
    do { if (perm(r.R, a) != R) continue;
        vector<bool> loose(r.nv, false); for (int i = r.nold; i < r.nv; ++i) { loose[i] = true; loose[a[i]] = true; }
        vector<Edge> aL = perm(r.L, a); bool ok = false;
        vector<int> q(r.nv); for (int i = 0; i < r.nv; ++i) q[i] = i;
        do { bool fix = true; for (int i = 0; i < r.nv; ++i) if (!loose[i] && q[i] != i) fix = false; if (fix && perm(r.L, q) == aL) { ok = true; break; } } while (std::next_permutation(q.begin(), q.end()));
        if (!ok) return false;
    } while (std::next_permutation(a.begin(), a.end()));
    return true;
}
// maximum number of graphs that can be sent to one of their successors when every successor takes at most cap of them
struct Matcher { const vector<vector<int>>& adj; int nT; vector<vector<int>> slot; vector<int> to, seen; int stamp = 0;
    Matcher(const vector<vector<int>>& a, int n) : adj(a), nT(n), slot(n), to(a.size(), -1), seen(n, 0) {}
    bool aug(int s, int cap) { for (int t : adj[s]) { if (seen[t] == stamp) continue; seen[t] = stamp;
            if ((int)slot[t].size() < cap) { slot[t].push_back(s); to[s] = t; return true; }
            for (size_t i = 0; i < slot[t].size(); ++i) { int s2 = slot[t][i]; if (aug(s2, cap)) { slot[t][i] = s; to[s] = t; return true; } } } return false; }
    int run(int cap) { int m = 0; for (size_t s = 0; s < adj.size(); ++s) { ++stamp; if (aug(s, cap)) ++m; } return m; } };
static string show(const string& s) { string o; for (size_t i = 0; i + 1 < s.size(); i += 2) { if (i) o += ' '; o += std::to_string((int)s[i]) + ">" + std::to_string((int)s[i+1]); } return o; }
