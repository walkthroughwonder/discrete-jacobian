// halting.cpp -- the hypotheses of Theorem 3 for every rule in rules.txt; prints one line of JSON per rule:
//   connected, creates, forgets   is L connected, does the rule create or forget a vertex
//   halting    how many connected active graphs with at most EMAX edges have only runs that halt (0, 1, or 2 = at least two; two
//              of them are the hypothesis of Theorem 3(a)); example shows them
//   counting   the hypothesis of Theorem 3(b): no vertex created, and fewer loops or fewer other edges on the right
//   corollary  every run halts for the simple reasons used in the proof of Corollary 1
// Usage: ./halting [EMAX = 4] > halting.jsonl
#include "graphs.hpp"

static bool connectedG(const Graph& G) { int V = nverts(G); if (!V) return false; vector<int> p(V); for (int i = 0; i < V; ++i) p[i] = i;
    std::function<int(int)> f = [&](int x) { return p[x] == x ? x : p[x] = f(p[x]); }; for (auto& e : G) p[f(e.first)] = f(e.second);
    for (int i = 0; i < V; ++i) if (f(i) != f(0)) return false; return true; }
// do all runs from s halt?  explores the graphs reachable from s; gives up (answer no) at a cycle, above maxE edges or above cap graphs
struct Halt { const Rule& r; size_t cap; int maxE; std::unordered_map<string,int> st; bool fail = false; int longest = 0;
    int go(const string& s) { if (fail) return 0; auto it = st.find(s); if (it != st.end()) { if (it->second < 0) { fail = true; return 0; } return it->second; }
        if (st.size() > cap || (int)s.size() / 2 > maxE) { fail = true; return 0; } st[s] = -1; Graph G = decode(s); std::set<string> succ;
        matches(r, G, [&](const int* b) { succ.insert(canon(applyRule(r, G, b))); }); int best = 0; for (auto& t : succ) { best = std::max(best, 1 + go(t)); if (fail) return 0; }
        st[s] = best; return best; } };
int main(int argc, char** argv) {
    int Emax = argc > 1 ? atoi(argv[1]) : 4; auto rules = enumerateRules(); auto lev = enumerate(Emax);
    for (auto& kv : rules) { const Rule& r = kv.second; Graph L; for (auto& e : r.L) L.push_back(e); bool conn = connectedG(L);
        std::set<int> vl, vr; int xl = 0, yl = 0, xr = 0, yr = 0; for (auto& e : r.L) { vl.insert(e.first); vl.insert(e.second); (e.first == e.second ? xl : yl)++; } for (auto& e : r.R) { vr.insert(e.first); vr.insert(e.second); (e.first == e.second ? xr : yr)++; }
        bool creates = !std::includes(vl.begin(), vl.end(), vr.begin(), vr.end()), forg = !std::includes(vr.begin(), vr.end(), vl.begin(), vl.end());
        bool cor = conn && (r.R.size() < r.L.size() || (r.R.size() == r.L.size() && creates && !forg)); bool cnt = !creates && (xr < xl || yr < yl);
        int halting = 0; string ex; if (conn) for (int e = 1; e <= Emax && halting < 2; ++e) for (auto& s : lev[e]) { Graph G = decode(s); if (!connectedG(G)) continue; bool act = false; matches(r, G, [&](const int*) { act = true; }); if (!act) continue;
            Halt h{r, 3000, 12}; h.go(s); if (!h.fail) { ++halting; ex += (ex.empty() ? "" : " ; ") + show(s); if (halting >= 2) break; } }
        printf("{\"rule\": \"%s\", \"connected\": %s, \"creates\": %s, \"forgets\": %s, \"corollary\": %s, \"counting\": %s, \"halting\": %d, \"example\": \"%s\"}\n", kv.first.c_str(), conn ? "true" : "false", creates ? "true" : "false", forg ? "true" : "false", cor ? "true" : "false", cnt ? "true" : "false", halting, ex.c_str()); }
}
