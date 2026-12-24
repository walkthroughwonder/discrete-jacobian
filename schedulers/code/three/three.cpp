// three.cpp -- searches for the rules in rules.txt (written by gen3.py) the smallest number of edges for which there is no
// matching that covers all active graphs, and prints the certificate found.
// Usage: ./three EMAX PART PARTS [EMIN]   (only the rules with number PART modulo PARTS, to use several processor cores)
#include "../graphs.hpp"

int main(int argc, char** argv) {
    int Emax = atoi(argv[1]); int part = atoi(argv[2]), parts = atoi(argv[3]); int Emin = argc > 4 ? atoi(argv[4]) : 1;
    auto rules = enumerateRules(); auto lev = enumerate(Emax);
    int idx = 0;
    for (auto& kv : rules) { const Rule& r = kv.second; if ((idx++) % parts != part) continue; bool li = locallyInvertible(r); int fail = 0;
        for (int e = std::max(Emin, (int)r.L.size()); e <= Emax && !fail; ++e) {
            std::unordered_map<string,int> tid; int nT = 0; vector<vector<int>> adj; vector<int> sidx;
            for (size_t i = 0; i < lev[e].size(); ++i) { Graph G = decode(lev[e][i]); std::set<string> named; vector<int> a;
                matches(r, G, [&](const int* b) { Graph H = applyRule(r, G, b); std::sort(H.begin(), H.end()); string nm; for (auto& x : H) { nm.push_back((char)x.first); nm.push_back((char)x.second); } if (!named.insert(nm).second) return;
                    string t = canon(H); auto it = tid.find(t); int id; if (it == tid.end()) { id = nT++; tid.emplace(t, id); } else id = it->second; a.push_back(id); });
                if (a.empty()) continue; std::sort(a.begin(), a.end()); a.erase(std::unique(a.begin(), a.end()), a.end()); adj.push_back(a); sidx.push_back(i); }
            int nS = adj.size(); Matcher M(adj, nT); int m = 0; for (int s = 0; s < nS; ++s) { ++M.stamp; if (M.aug(s, 1)) ++m; }
            if (m < nS) { fail = e; vector<int> bA, bN;
                for (int s0 = 0; s0 < nS; ++s0) if (M.to[s0] < 0) { std::set<int> A{s0}, N; vector<int> st{s0}; while (!st.empty()) { int s = st.back(); st.pop_back(); for (int t : adj[s]) if (N.insert(t).second) for (int s2 : M.slot[t]) if (A.insert(s2).second) st.push_back(s2); }
                    if (bA.empty() || A.size() < bA.size()) { bA.assign(A.begin(), A.end()); bN.assign(N.begin(), N.end()); } }
                printf("%s| li=%d fails at e=%d active=%d matched=%d |A|=%zu |N|=%zu A:", kv.first.c_str(), (int)li, e, nS, m, bA.size(), bN.size());
                for (int s : bA) printf(" [%s]", show(lev[e][sidx[s]]).c_str()); printf("\n"); }
        }
        if (!fail) printf("%s| li=%d OK up to e=%d\n", kv.first.c_str(), (int)li, Emax);
        fflush(stdout);
    }
}
