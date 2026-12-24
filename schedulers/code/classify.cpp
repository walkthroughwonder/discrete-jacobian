// classify.cpp -- the main search.  For every rule in rules.txt and every number e of edges: list the active graphs with e edges
// and their successors, compute a maximum matching, and print one line of JSON:
//   li, forgets       is the rule locally invertible (Proposition 5), does it forget a vertex
//   S, T              the number of active graphs and of their successors, up to isomorphism
//   matching, fibre   the size of a maximum matching; the least k such that some choice of successors merges at most k graphs
//   max_pred, max_unique_pred   the largest number of graphs with a common successor / with a common only successor
//   cert_T, cert_S    two graphs with the same only successor, if there are any; otherwise, if the matching fails,
//   hall_A, hall_N    a set A of graphs with fewer than |A| successors, and these successors (Proposition 1)
// Graphs are finite multisets of directed edges, loops allowed, without isolated vertices, up to isomorphism (nauty).
// Usage: ./classify EMAX [RULE [EMIN]]   e.g.  ./classify 5 > full5.jsonl   or   ./classify 8 "aa bb -> aa ab " 7
#include "graphs.hpp"

int main(int argc, char** argv) {
    int Emax = argc > 1 ? atoi(argv[1]) : 5; string only = argc > 2 ? argv[2] : ""; int Emin = argc > 3 ? atoi(argv[3]) : 1;
    auto rules = enumerateRules(); auto lev = enumerate(Emax);
    fprintf(stderr, "states by edges:"); for (int e = 0; e <= Emax; ++e) fprintf(stderr, " %zu", lev[e].size()); fprintf(stderr, "\nrules: %zu\n", rules.size());
    int nLI = 0; for (auto& kv : rules) if (locallyInvertible(kv.second)) ++nLI; fprintf(stderr, "locally invertible: %d\n", nLI);
    for (auto& kv : rules) { const Rule& r = kv.second; if (!only.empty() && kv.first != only) continue; bool li = locallyInvertible(r); 
        for (int e = Emin; e <= Emax; ++e) {
            std::unordered_map<string,int> tid; vector<string> tname; vector<vector<int>> adj; vector<int> sidx; 
            for (size_t i = 0; i < lev[e].size(); ++i) { Graph G = decode(lev[e][i]); std::set<string> succ; 
                matches(r, G, [&](const int* b) { succ.insert(canon(applyRule(r, G, b))); });
                if (succ.empty()) continue; vector<int> a; for (auto& t : succ) { auto it = tid.find(t); int id; if (it == tid.end()) { id = tname.size(); tid[t] = id; tname.push_back(t); } else id = it->second; a.push_back(id); }
                adj.push_back(a); sidx.push_back(i); }
            int nS = adj.size(), nT = tname.size(); vector<int> indeg(nT, 0), uniq(nT, 0); vector<vector<int>> uniqS(nT);
            for (int s = 0; s < nS; ++s) { for (int t : adj[s]) indeg[t]++; if (adj[s].size() == 1) { uniq[adj[s][0]]++; uniqS[adj[s][0]].push_back(s); } }
            int maxin = 0, maxuniq = 0, tu = -1; for (int t = 0; t < nT; ++t) { maxin = std::max(maxin, indeg[t]); if (uniq[t] > maxuniq) { maxuniq = uniq[t]; tu = t; } }
            Matcher M1(adj, nT); int m = M1.run(1); int k = 1; if (m < nS) { for (k = 2;; ++k) { Matcher Mk(adj, nT); if (Mk.run(k) == nS) break; } }
            printf("{\"rule\": \"%s\", \"li\": %s, \"forgets\": %s, \"e\": %d, \"S\": %d, \"T\": %d, \"max_pred\": %d, \"matching\": %d, \"fibre\": %d, \"max_unique_pred\": %d", kv.first.c_str(), li ? "true" : "false", forgets(r) ? "true" : "false", e, nS, nT, maxin, m, k, maxuniq);
            if (maxuniq >= 2) printf(", \"cert_T\": \"%s\", \"cert_S\": [\"%s\", \"%s\"]", show(tname[tu]).c_str(), show(lev[e][sidx[uniqS[tu][0]]]).c_str(), show(lev[e][sidx[uniqS[tu][1]]]).c_str());
            else if (m < nS) { // Hall violator by alternating search, smallest found
                vector<int> bestA, bestN; for (int s0 = 0; s0 < nS; ++s0) if (M1.to[s0] < 0) { std::set<int> A{s0}, N; vector<int> st{s0}; while (!st.empty()) { int s = st.back(); st.pop_back(); for (int t : adj[s]) if (N.insert(t).second) for (int s2 : M1.slot[t]) if (A.insert(s2).second) st.push_back(s2); }
                    if (bestA.empty() || A.size() < bestA.size()) { bestA.assign(A.begin(), A.end()); bestN.assign(N.begin(), N.end()); } }
                printf(", \"hall_A\": ["); for (size_t i = 0; i < bestA.size(); ++i) printf("%s\"%s\"", i ? ", " : "", show(lev[e][sidx[bestA[i]]]).c_str()); printf("], \"hall_N\": ["); for (size_t i = 0; i < bestN.size(); ++i) printf("%s\"%s\"", i ? ", " : "", show(tname[bestN[i]]).c_str()); printf("]"); }
            printf("}\n"); fflush(stdout);
        }
    }
}
