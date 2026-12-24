// fair_test.cpp -- which steps can occur under a reversible scheduler?  A step G => H is "possible" if some choice of different
// successors for all graphs with |G| edges sends G to H.  For every rule in rules.txt and e <= EMAX: the number of pairs (G, site)
// whose step is possible at once, after one other possible step, after two, and not within three steps.
// The site of a match is the image of L.  Usage: ./fair_test EMAX
#include "../graphs.hpp"
struct Level { vector<string> name; std::unordered_map<string,int> id; vector<vector<int>> adj; std::unordered_map<string,int> tid; vector<char> reach; vector<int> comp; vector<int> owner; vector<int> to; };
static Level build(const Rule& r, const vector<string>& graphs) {
    Level L; vector<vector<int>>& adj = L.adj;
    for (auto& s : graphs) { Graph G = decode(s); std::set<string> succ; matches(r, G, [&](const int* b) { succ.insert(canon(applyRule(r, G, b))); });
        if (succ.empty()) continue; vector<int> a; for (auto& t : succ) a.push_back(L.tid.emplace(t, (int)L.tid.size()).first->second);
        L.id[s] = L.name.size(); L.name.push_back(s); adj.push_back(a); }
    int n = adj.size(), m = L.tid.size(); Matcher M(adj, m); int k = M.run(1); if (k < n) { L.name.clear(); return L; }
    L.to = M.to; L.owner.assign(m, -1); for (int i = 0; i < n; ++i) L.owner[M.to[i]] = i;
    // arcs i -> owner(t) for t in adj[i]; reach: some free t can be reached
    vector<vector<int>> rev(n); vector<int> st; L.reach.assign(n, 0);
    for (int i = 0; i < n; ++i) for (int t : adj[i]) { if (L.owner[t] < 0) { if (!L.reach[i]) { L.reach[i] = 1; st.push_back(i); } } else if (L.owner[t] != i) rev[L.owner[t]].push_back(i); }
    while (!st.empty()) { int i = st.back(); st.pop_back(); for (int j : rev[i]) if (!L.reach[j]) { L.reach[j] = 1; st.push_back(j); } }
    // strongly connected components (iterative Tarjan)
    L.comp.assign(n, -1); vector<int> low(n), num(n, -1), stk; int cnt = 0, nc = 0;
    for (int root = 0; root < n; ++root) if (num[root] < 0) { vector<pair<int,size_t>> cs{{root, 0}}; num[root] = low[root] = cnt++; stk.push_back(root);
        while (!cs.empty()) { int v = cs.back().first; size_t& p = cs.back().second;
            if (p < adj[v].size()) { int o = L.owner[adj[v][p++]]; if (o < 0 || o == v) continue; if (num[o] < 0) { num[o] = low[o] = cnt++; stk.push_back(o); cs.push_back({o, 0}); } else if (L.comp[o] < 0) low[v] = std::min(low[v], num[o]); }
            else { if (low[v] == num[v]) { for (;;) { int w = stk.back(); stk.pop_back(); L.comp[w] = nc; if (w == v) break; } ++nc; } int lv = low[v]; cs.pop_back(); if (!cs.empty()) low[cs.back().first] = std::min(low[cs.back().first], lv); } } }
    return L; }
static bool possible(const Level& L, const string& G, const string& H) { int i = L.id.at(G), t = L.tid.at(H); int o = L.owner[t]; return o < 0 || o == i || L.reach[o] || L.comp[o] == L.comp[i]; }
int main(int argc, char** argv) { int Emax = atoi(argv[1]); auto rules = enumerateRules(); auto lev = enumerate(Emax + 2);
    for (auto& kv : rules) { const Rule& r = kv.second; int grow = (int)r.R.size() - (int)r.L.size(); vector<Level> Ls(Emax + 3); bool ok = true; int top = std::min(Emax + 2 * grow, Emax + 2);
        for (int e = 1; e <= top; ++e) { Ls[e] = build(r, lev[e]); if (Ls[e].name.empty() && e >= (int)r.L.size()) { ok = false; printf("%s: fails at %d edges\n", kv.first.c_str(), e); break; } }
        if (!ok) continue;
        for (int e = 1; e <= Emax; ++e) { long cnt[4] = {0, 0, 0, 0}; string bad;
            for (auto& s : Ls[e].name) { Graph G = decode(s);
                // sites: the images of L as sorted edge lists
                std::set<vector<Edge>> sites; auto img = [&](const int* b) { vector<Edge> x; for (auto& p : r.L) x.push_back({b[p.first], b[p.second]}); std::sort(x.begin(), x.end()); return x; };
                matches(r, G, [&](const int* b) { sites.insert(img(b)); });
                for (auto& y : sites) { // breadth-first search over named graphs, at most three steps
                    vector<Graph> cur{G}; int res = 3;
                    for (int d = 0; d < 3 && res == 3 && e + d * grow <= top; ++d) { vector<Graph> nxt; std::set<string> seen;
                        for (auto& X0 : cur) { Graph X = X0; std::sort(X.begin(), X.end()); string cx = canon(X); 
                            matches(r, X, [&](const int* b) { Graph H = applyRule(r, X, b); string ch = canon(H); if (!possible(Ls[e + d * grow], cx, ch)) return; if (img(b) == y) res = std::min(res, d); else nxt.push_back(H); }); if (res < 3) break; }
                        // keep one graph for each canonical form with marked site
                        vector<Graph> keep; for (auto& H : nxt) { Graph K = H; int N = nverts(K); for (auto& ed : y) for (int q = 0; q < 1; ++q) { K.push_back({ed.first, N}); K.push_back({N, N}); K.push_back({N, N}); K.push_back({ed.second, N + 1}); K.push_back({N + 1, N + 1}); K.push_back({N + 1, N + 1}); K.push_back({N + 1, N + 1}); N += 2; } if (seen.insert(canon(K)).second) keep.push_back(H); }
                        cur = keep; }
                    cnt[res]++; if (res == 3 && bad.empty()) { bad = show(s) + "  site"; for (auto& ed : y) bad += " " + std::to_string(ed.first) + ">" + std::to_string(ed.second); } } }
            printf("%s e=%d  sites %ld: at once %ld, second step %ld, third step %ld, not within three %ld   %s\n", kv.first.c_str(), e, cnt[0]+cnt[1]+cnt[2]+cnt[3], cnt[0], cnt[1], cnt[2], cnt[3], bad.c_str()); fflush(stdout); } } }
