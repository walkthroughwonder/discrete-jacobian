// ccc_cert_check.cpp -- the checks of ccc_cert_check.py, in C++ with nauty's C
// library, for the sizes where the Python script is too slow (E = 10).
//
// It shares no code with ccc_deep.cpp. For every universe of the certificate
// file (or of one slice of it) it
//   1. recomputes every match and every splice successor, or the restart,
//      from the rule text on the labelled edge list;
//   2. identifies each successor with a record of the file by isomorphism,
//      decided by nauty (canonical form of the graph in which every arrow is
//      a node between its two ends), never by the canonical form of ccc_deep;
//   3. checks the flags and the inequalities in exact integers:
//        frozen           qf = 2^58, distance 0
//        flagged immortal not frozen, qz = 2^58, every successor immortal
//        otherwise        some successor is nearer to a frozen universe
//        not frozen       W q(s) >= sum of w q(t) over the successors, for qz and qf
// See ccc_cert_check.py for why that proves
//        1 - qf/2^58 <= P(never freezes) <= qz/2^58   for every universe.
// The two checkers must agree: same verdicts on the real certificates, same
// numbers of failures on the planted-bug certificates.
//
// Build (nauty 2.8.8, for instance the copy inside the pynauty source package):
//   g++ -O2 -std=c++17 -I NAUTY_DIR -o ccc_cert_check ccc_cert_check.cpp NAUTY_DIR/nauty.a
// Usage:  ./ccc_cert_check DIR E [PART PARTS]      (slice PART of PARTS, 1-based)
// nauty keeps static work space, so use several processes, not threads.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
extern "C" {
#include "nauty.h"
#include "nautinv.h"
}

typedef uint64_t u64;
typedef std::pair<int, int> Edge;
static const u64 ONE = 1ULL << 58;
static const int MAXE = 12, MAXNODES = 3 * MAXE;

struct Cert {
    int nv = 0, n = 0;
    graph c[MAXNODES];
    bool operator==(const Cert& o) const { return nv == o.nv && n == o.n && !memcmp(c, o.c, sizeof(graph) * n); }
};

// canonical form of the multigraph (vertices may carry any labels below 64)
static void certify(const Edge* e, int E, Cert& out) {
    int name[64];
    for (int i = 0; i < 64; ++i) name[i] = -1;
    int nv = 0;
    for (int k = 0; k < E; ++k) {
        if (name[e[k].first] < 0) name[e[k].first] = 0;
        if (name[e[k].second] < 0) name[e[k].second] = 0;
    }
    for (int i = 0; i < 64; ++i)
        if (name[i] == 0) name[i] = nv++;
    const int n = nv + E;
    static DEFAULTOPTIONS_DIGRAPH(options);
    options.getcanon = TRUE;
    options.defaultptn = FALSE;
    statsblk stats;
    graph g[MAXNODES];
    int lab[MAXNODES], ptn[MAXNODES], orbits[MAXNODES];
    EMPTYGRAPH(g, 1, n);
    for (int k = 0; k < E; ++k) {
        ADDONEARC(g, name[e[k].first], nv + k, 1);
        ADDONEARC(g, nv + k, name[e[k].second], 1);
    }
    for (int i = 0; i < n; ++i) { lab[i] = i; ptn[i] = 1; }
    ptn[nv - 1] = 0;
    ptn[n - 1] = 0;
    densenauty(g, lab, ptn, orbits, &options, &stats, 1, n, out.c);
    out.nv = nv;
    out.n = n;
}

static void* mapFile(const std::string& fn, size_t& bytes) {
    int fd = open(fn.c_str(), O_RDONLY);
    if (fd < 0) { fprintf(stderr, "cannot open %s\n", fn.c_str()); exit(2); }
    struct stat st;
    fstat(fd, &st);
    bytes = (size_t)st.st_size;
    void* p = bytes ? mmap(nullptr, bytes, PROT_READ, MAP_PRIVATE, fd, 0) : nullptr;
    close(fd);
    return p;
}

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s DIR E [PART PARTS]\n", argv[0]); return 2; }
    const std::string dir = argv[1];
    const int E = atoi(argv[2]);
    const int part = argc > 4 ? atoi(argv[3]) : 1, parts = argc > 4 ? atoi(argv[4]) : 1;
    if (E < 1 || E > MAXE) return 2;
    const int RW = 2 * E + 19;
    size_t b0, b1, b2, b3, b4;
    const uint8_t* R = (const uint8_t*)mapFile(dir + "/cert_E" + std::to_string(E) + ".bin", b0);
    const uint32_t* soff = (const uint32_t*)mapFile(dir + "/links_E" + std::to_string(E) + ".soff", b1);
    const uint32_t* sdat = (const uint32_t*)mapFile(dir + "/links_E" + std::to_string(E) + ".sdat", b2);
    const uint8_t* swt = (const uint8_t*)mapFile(dir + "/links_E" + std::to_string(E) + ".swt", b3);
    const uint32_t* rs = (const uint32_t*)mapFile(dir + "/links_E" + std::to_string(E) + ".rs", b4);
    const size_t N = b0 / RW;
    if (b0 % RW || b1 != 4 * (N + 1) || b4 != 4 * N || b2 != 4 * (size_t)soff[N] || b3 != (size_t)soff[N]) { fprintf(stderr, "file sizes do not fit\n"); return 2; }
    auto rec = [&](size_t i) { return R + i * (size_t)RW; };
    auto flagsOf = [&](size_t i) -> int { return rec(i)[2 * E]; };
    auto distOf = [&](size_t i) -> int { uint16_t d; memcpy(&d, rec(i) + 2 * E + 1, 2); return d; };
    auto qzOf = [&](size_t i) -> u64 { u64 q; memcpy(&q, rec(i) + 2 * E + 3, 8); return q; };
    auto qfOf = [&](size_t i) -> u64 { u64 q; memcpy(&q, rec(i) + 2 * E + 11, 8); return q; };
    auto edgesOf = [&](size_t i, Edge* e) { for (int k = 0; k < E; ++k) e[k] = {rec(i)[2 * k], rec(i)[2 * k + 1]}; };

    const auto t0 = std::chrono::steady_clock::now();
    u64 checked = 0, matches = 0, links = 0, failures = 0;
    u64 why[9] = {0};
    long long first = -1;
    int firstWhy = -1;
    auto fail = [&](size_t i, int w) { ++failures; ++why[w]; if (first < 0) { first = (long long)i; firstWhy = w; } };
    static const char* WHY[9] = {"value out of range", "listed successors although there is no match", "frozen flag is wrong", "restarted state is not the listed one",
                                 "frozen state without qf = 1 and distance 0", "flagged as having no match", "successors or match counts differ from the rule",
                                 "immortal flag, or no successor nearer to a frozen state", "not a super-solution"};
    std::vector<std::array<Edge, MAXE>> labelled;
    std::vector<int> labelledCount;
    std::vector<Cert> groups;
    std::vector<int> groupCount, groupUsed;
    for (size_t i = (size_t)(part - 1); i < N; i += (size_t)parts) {
        ++checked;
        Edge ed[MAXE];
        edgesOf(i, ed);
        const int fl = flagsOf(i), d = distOf(i);
        const u64 qz = qzOf(i), qf = qfOf(i);
        const bool frozenFlag = fl & 1, immortalFlag = fl & 2, noMatchFlag = fl & 4;
        if (qz > ONE || qf > ONE) fail(i, 0);
        // every match: loop occurrence a, non-loop edge occurrence j that avoids the loop's vertex
        labelled.clear();
        labelledCount.clear();
        int W = 0;
        for (int a = 0; a < E; ++a) {
            if (ed[a].first != ed[a].second) continue;
            const int A = ed[a].first;
            for (int j = 0; j < E; ++j) {
                const int b = ed[j].first, c = ed[j].second;
                if (b == c || b == A || c == A) continue;
                std::array<Edge, MAXE> s;
                int p = 0;
                for (int k = 0; k < E; ++k)
                    if (k != a && k != j) s[p++] = ed[k];
                s[p++] = {A, b};
                s[p++] = {c, A};
                std::sort(s.begin(), s.begin() + E);
                ++W;
                bool seen = false;
                for (size_t x = 0; x < labelled.size(); ++x)
                    if (std::equal(s.begin(), s.begin() + E, labelled[x].begin())) { ++labelledCount[x]; seen = true; break; }
                if (!seen) { labelled.push_back(s); labelledCount.push_back(1); }
            }
        }
        matches += (u64)W;
        bool frozen = false;
        u64 sumz = 0, sumf = 0, total = 1;
        bool allImmortal = true, nearer = false;
        if (W == 0) {
            int outdeg[64] = {0};
            for (int k = 0; k < E; ++k)
                if (ed[k].first != ed[k].second) ++outdeg[ed[k].first];
            Edge nw[MAXE], old[MAXE];
            for (int k = 0; k < E; ++k) {
                old[k] = ed[k];
                nw[k] = (ed[k].first != ed[k].second && outdeg[ed[k].second] == 0) ? Edge(ed[k].second, ed[k].second) : ed[k];
            }
            std::sort(nw, nw + E);
            std::sort(old, old + E);
            frozen = std::equal(nw, nw + E, old);
            const size_t t = rs[i];
            if (!noMatchFlag || soff[i] != soff[i + 1]) fail(i, 1);
            if (frozen != frozenFlag) fail(i, 2);
            Edge te[MAXE];
            edgesOf(t, te);
            Cert c1, c2;
            certify(nw, E, c1);
            certify(te, E, c2);
            if (!(c1 == c2)) fail(i, 3);
            if (frozen && (t != i || qf != ONE || d != 0)) fail(i, 4);
            sumz = qzOf(t); sumf = qfOf(t); total = 1;
            allImmortal = flagsOf(t) & 2;
            nearer = distOf(t) < d;
        } else {
            if (noMatchFlag || frozenFlag) fail(i, 5);
            groups.clear();
            groupCount.clear();
            for (size_t x = 0; x < labelled.size(); ++x) {
                Cert c;
                certify(labelled[x].data(), E, c);
                bool seen = false;
                for (size_t y = 0; y < groups.size(); ++y)
                    if (groups[y] == c) { groupCount[y] += labelledCount[x]; seen = true; break; }
                if (!seen) { groups.push_back(c); groupCount.push_back(labelledCount[x]); }
            }
            groupUsed.assign(groups.size(), 0);
            bool ok = (size_t)(soff[i + 1] - soff[i]) == groups.size();
            for (uint32_t k = soff[i]; k < soff[i + 1]; ++k) {
                const size_t t = sdat[k];
                const int w = swt[k];
                ++links;
                Edge te[MAXE];
                edgesOf(t, te);
                Cert c;
                certify(te, E, c);
                bool found = false;
                for (size_t y = 0; y < groups.size(); ++y)
                    if (!groupUsed[y] && groups[y] == c && groupCount[y] == w) { groupUsed[y] = 1; found = true; break; }
                if (!found) ok = false;
                sumz += (u64)w * qzOf(t);
                sumf += (u64)w * qfOf(t);
                if (!(flagsOf(t) & 2)) allImmortal = false;
                if (distOf(t) < d) nearer = true;
            }
            if (!ok) fail(i, 6);
            total = (u64)W;
        }
        if (frozen) continue;
        if (immortalFlag) { if (qz != ONE || !allImmortal) fail(i, 7); }
        else if (!nearer) fail(i, 7);
        if (total * qz < sumz) fail(i, 8);
        if (total * qf < sumf) fail(i, 8);
    }
    const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("{\"E\": %d, \"checker\": \"ccc_cert_check.cpp (nauty %d)\", \"universes_in_file\": %zu, \"universes_checked\": %llu, \"part\": \"%d/%d\", "
           "\"matches_recomputed\": %llu, \"links_checked\": %llu, \"failures\": %llu, \"first_failure\": ",
           E, NAUTYVERSIONID, N, (unsigned long long)checked, part, parts, (unsigned long long)matches, (unsigned long long)links, (unsigned long long)failures);
    if (first < 0) printf("null");
    else printf("[%lld, \"%s\"]", first, WHY[firstWhy]);
    printf(", \"seconds\": %.1f}\n", secs);
    return failures ? 1 : 0;
}
