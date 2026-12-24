// first_size.cpp -- for every rule in rules.txt: the first number e <= EMAX of edges at which the active graphs cannot be matched to
// different successors (0 if there is none), whether the rule forgets a vertex, and whether it is locally invertible (Proposition 5).
// Usage: ./first_size EMAX [PART PARTS [EMIN]] > first_size.txt        (PART of PARTS equal shares, for several processes; EMIN: do not look below)
#include "../graphs.hpp"
int main(int argc, char** argv) {
    int Emax = atoi(argv[1]), Emin = argc > 4 ? atoi(argv[4]) : 1, part = argc > 2 ? atoi(argv[2]) : 0, parts = argc > 3 ? atoi(argv[3]) : 1;
    auto rules = enumerateRules(); auto lev = enumerate(Emax); int no = 0;
    for (auto& kv : rules) { const Rule& r = kv.second; if (no++ % parts != part) continue; int first = 0;
        for (int e = Emin; e <= Emax && !first; ++e) {
            std::unordered_map<string,int> tid; vector<vector<int>> adj;
            for (auto& s : lev[e]) { Graph G = decode(s); std::set<string> succ;
                matches(r, G, [&](const int* b) { succ.insert(canon(applyRule(r, G, b))); });
                if (succ.empty()) continue; vector<int> a; for (auto& t : succ) a.push_back(tid.emplace(t, (int)tid.size()).first->second);
                adj.push_back(a); }
            Matcher M(adj, tid.size()); if (M.run(1) < (int)adj.size()) first = e; }
        printf("%s| L %zu R %zu forgets %d local %d first %d\n", kv.first.c_str(), r.L.size(), r.R.size(), (int)forgets(r), (int)locallyInvertible(r), first); fflush(stdout); }
}
