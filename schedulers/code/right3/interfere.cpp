// interfere.cpp -- non-interference of the rules L -> L + f, where f contains an old variable (hypothesis of Theorems 6 and 7).
// A step G => H that creates a site of positive load has a smallest example in which G consists of the match of the step, the match
// at the new site and one edge counted in its load.  So it is enough to look at the graphs G with at most 2|L| edges.
// Usage: ./interfere < list of rules in the format of rules.txt
#include "../graphs.hpp"
int main() {
    int nold, nv, l, r; vector<Rule> rules;
    while (scanf("%d %d %d %d", &nold, &nv, &l, &r) == 4) { Rule R; R.nold = nold; R.nv = nv; for (int i = 0; i < l + r; ++i) { int a, b; scanf("%d %d", &a, &b); (i < l ? R.L : R.R).push_back({a, b}); } rules.push_back(R); }
    auto lev = enumerate(4); int total = 0, good = 0;
    for (auto& R : rules) { vector<Edge> rest = R.R; bool adds = true; for (auto& e : R.L) { auto it = std::find(rest.begin(), rest.end(), e); if (it == rest.end()) { adds = false; break; } rest.erase(it); }
        if (!adds || rest.size() != 1) continue; Edge f = rest[0]; bool o1 = f.first < R.nold, o2 = f.second < R.nold; if (!o1 && !o2) continue; ++total;
        auto site = [&](const int* b) -> Edge { return o1 && o2 ? Edge{b[f.first], b[f.second]} : o1 ? Edge{b[f.first], -1} : Edge{-1, b[f.second]}; };
        auto load = [&](const Graph& G, Edge z) { int c = 0; for (auto& e : G) { if (o1 && o2) { c += e == z; continue; } int in = o1 ? e.first : e.second, out = o1 ? e.second : e.first; if (in != (o1 ? z.first : z.second)) continue; int d = 0; for (auto& g : G) d += (g.first == out) + (g.second == out); c += d == 1; } return c; };
        bool ok = true; for (int e = 1; e <= 2 * (int)R.L.size() && ok; ++e) for (auto& s : lev[e]) { if (!ok) break; Graph G = decode(s); std::set<Edge> S; matches(R, G, [&](const int* b) { S.insert(site(b)); });
            matches(R, G, [&](const int* b) { if (!ok) return; Graph H = applyRule(R, G, b); matches(R, H, [&](const int* c) { Edge z = site(c); if (!S.count(z) && load(H, z) > 0) ok = false; }); }); }
        good += ok; for (size_t i = 0; i < R.L.size(); ++i) printf("%c%c ", 'a' + R.L[i].first, 'a' + R.L[i].second); printf("+ %c%c  %s\n", 'a' + f.first, 'a' + f.second, ok ? "non-interfering" : "interferes"); }
    fprintf(stderr, "%d rules add one edge at an old variable, %d of them are non-interfering\n", total, good); }
