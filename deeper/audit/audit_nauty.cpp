// audit_nauty.cpp -- audit of 2026-12-20. Written for the audit; shares no code
// with ccc_deep.cpp. Reads the certificate file of one E and, with nauty:
//   1. tests that no two records are isomorphic (pairwise different canonical
//      forms), and that every record is a valid universe (E arrows, vertices
//      0..V-1 all used);
//   2. takes |Aut| of the graph in which every arrow is a node, so that
//      a(c) = E!/|Aut(c)|, and adds up, for each number of vertices V,
//      the number of universes, sum a(c), sum a(c) qz(c), sum a(c) (2^58 - qf(c)),
//      and the numbers of frozen and immortal universes.
// Build: g++ -O2 -std=c++17 -I NAUTY -o audit_nauty audit_nauty.cpp NAUTY/nauty.a
// Usage: ./audit_nauty DIR E
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include "nauty.h"
#include "nautinv.h"
typedef unsigned __int128 u128;
typedef uint64_t u64;
static std::string dec(u128 x) { if (!x) return "0"; std::string s; while (x) { s += char('0' + (int)(x % 10)); x /= 10; } std::reverse(s.begin(), s.end()); return s; }
static inline u64 mix(u64 x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: audit_nauty DIR E\n"); return 2; }
    int E = atoi(argv[2]);
    char fn[512]; snprintf(fn, sizeof fn, "%s/cert_E%d.bin", argv[1], E);
    FILE* f = fopen(fn, "rb"); if (!f) { perror(fn); return 2; }
    const size_t RS = 2 * E + 19;
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    if (sz % RS) { fprintf(stderr, "file size is not a multiple of the record size\n"); return 2; }
    size_t N = sz / RS;
    u64 fact = 1; for (int i = 2; i <= E; ++i) fact *= i;
    const u64 ONE = 1ULL << 58;
    static DEFAULTOPTIONS_DIGRAPH(options);
    statsblk stats;
    options.getcanon = TRUE; options.defaultptn = FALSE;
    const int MAXV = 2 * E + 1;
    std::vector<u64> cnt(MAXV, 0), frozen(MAXV, 0), immortal(MAXV, 0);
    std::vector<u128> A(MAXV, 0), HI(MAXV, 0), LO(MAXV, 0);
    std::vector<std::pair<u64, u64>> hashes; hashes.reserve(N);
    std::vector<unsigned char> buf(RS * 65536);
    u64 invalid = 0, notdiv = 0, qbad = 0, largestAut = 0; size_t done = 0;
    graph g[64], cg[64]; int lab[64], ptn[64], orbits[64];
    while (done < N) {
        size_t got = fread(buf.data(), RS, 65536, f); if (!got) break;
        for (size_t r = 0; r < got; ++r, ++done) {
            const unsigned char* p = buf.data() + r * RS;
            int V = 0; bool used[32] = {false};
            for (int k = 0; k < 2 * E; ++k) { if (p[k] > 2 * E - 1) { V = 99; break; } used[p[k]] = true; if (p[k] + 1 > V) V = p[k] + 1; }
            bool valid = V <= 2 * E; for (int v = 0; valid && v < V; ++v) valid = used[v];
            if (!valid) { ++invalid; continue; }
            int n = V + E;
            EMPTYGRAPH(g, 1, n);
            for (int k = 0; k < E; ++k) { ADDONEARC(g, p[2 * k], V + k, 1); ADDONEARC(g, V + k, p[2 * k + 1], 1); }
            for (int i = 0; i < n; ++i) { lab[i] = i; ptn[i] = 1; }
            ptn[V - 1] = 0; ptn[n - 1] = 0;
            densenauty(g, lab, ptn, orbits, &options, &stats, 1, n, cg);
            u64 h1 = mix(0x9e3779b97f4a7c15ULL ^ (u64)V), h2 = mix(0xc2b2ae3d27d4eb4fULL + (u64)V);
            for (int i = 0; i < n; ++i) { h1 = mix(h1 ^ (u64)cg[i]) + 0x165667b19e3779f9ULL; h2 = mix(h2 + (u64)cg[i] * 0x9fb21c651e98df25ULL) ^ (h2 >> 29); }
            hashes.push_back({h1, h2});
            double gs = stats.grpsize1; for (int i = 0; i < stats.grpsize2; ++i) gs *= 10.0;
            u64 aut = (u64)(gs + 0.5); if (aut > largestAut) largestAut = aut;
            if (aut == 0 || fact % aut) { ++notdiv; continue; }
            u64 a = fact / aut;
            unsigned char flags = p[2 * E];
            u64 qz, qf; memcpy(&qz, p + 2 * E + 3, 8); memcpy(&qf, p + 2 * E + 11, 8);
            if (qz > ONE || qf > ONE) { ++qbad; continue; }
            ++cnt[V]; A[V] += a; HI[V] += (u128)a * qz; LO[V] += (u128)a * (ONE - qf);
            if (flags & 1) ++frozen[V];
            if (flags & 2) ++immortal[V];
        }
    }
    fclose(f);
    std::sort(hashes.begin(), hashes.end());
    u64 dup = 0; for (size_t i = 1; i < hashes.size(); ++i) if (hashes[i] == hashes[i - 1]) ++dup;
    printf("{\"E\": %d, \"records\": %zu, \"invalid_records\": %llu, \"repeated_canonical_forms\": %llu, \"aut_not_dividing_E_factorial\": %llu, \"bounds_out_of_range\": %llu, \"largest_automorphism_group\": %llu, \"nauty\": %d, \"by_vertices\": {",
           E, N, (unsigned long long)invalid, (unsigned long long)dup, (unsigned long long)notdiv, (unsigned long long)qbad, (unsigned long long)largestAut, NAUTYVERSIONID);
    bool first = true;
    for (int V = 1; V < MAXV; ++V) {
        if (!cnt[V]) continue;
        printf("%s\"%d\": {\"universes\": %llu, \"frozen\": %llu, \"immortal\": %llu, \"sum_a\": \"%s\", \"sum_a_qz\": \"%s\", \"sum_a_one_minus_qf\": \"%s\"}", first ? "" : ", ", V,
               (unsigned long long)cnt[V], (unsigned long long)frozen[V], (unsigned long long)immortal[V], dec(A[V]).c_str(), dec(HI[V]).c_str(), dec(LO[V]).c_str());
        first = false;
    }
    printf("}}\n");
    return (invalid || dup || notdiv || qbad) ? 1 : 0;
}
