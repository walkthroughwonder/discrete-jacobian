// Cross-check of the two canonical-form algorithms on every state.
//   xcanon gen STATES_BIN E SEED   lines "E a1 b1 ... aE bE" for ccc_fast --canon
//                                  (SEED 0: the canonical form itself; else a random relabelling and edge order)
//   xcanon verify STATES_BIN E     reads the engine's answers on stdin and compares them with the auditor's states
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
int main(int argc, char** argv) {
    if (argc < 4) return 1;
    std::string mode = argv[1];
    int E = atoi(argv[3]), W = 2 * E;
    FILE* f = fopen(argv[2], "rb");
    if (!f) return 1;
    std::vector<uint8_t> s(W);
    if (mode == "gen") {
        uint64_t seed = strtoull(argv[4], nullptr, 10);
        uint64_t x = seed * 0x9E3779B97F4A7C15ULL + 12345;
        auto rnd = [&]() { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; };
        std::vector<char> buf(1 << 20);
        setvbuf(stdout, buf.data(), _IOFBF, buf.size());
        while (fread(s.data(), 1, W, f) == (size_t)W) {
            int n = 0;
            for (int i = 0; i < W; ++i) if (s[i] + 1 > n) n = s[i] + 1;
            int perm[32], eo[16];
            for (int v = 0; v < n; ++v) perm[v] = v;
            for (int k = 0; k < E; ++k) eo[k] = k;
            if (seed) {
                for (int v = n - 1; v > 0; --v) { int j = rnd() % (v + 1); int t = perm[v]; perm[v] = perm[j]; perm[j] = t; }
                for (int k = E - 1; k > 0; --k) { int j = rnd() % (k + 1); int t = eo[k]; eo[k] = eo[j]; eo[j] = t; }
            }
            printf("%d", E);
            for (int k = 0; k < E; ++k) printf(" %d %d", perm[s[2 * eo[k]]], perm[s[2 * eo[k] + 1]]);
            putchar('\n');
        }
        fflush(stdout);   // the buffer above goes out of scope before exit
    } else {
        unsigned long long n = 0, bad = 0;
        while (fread(s.data(), 1, W, f) == (size_t)W) {
            bool ok = true;
            for (int i = 0; i < W; ++i) { int v; if (scanf("%d", &v) != 1) { printf("engine output ended early after %llu states\n", n); return 2; } if (v != s[i]) ok = false; }
            ++n; bad += !ok;
        }
        printf("E = %d: %llu states, engine canonical form differs from the auditor's on %llu\n", E, n, bad);
        return bad ? 3 : 0;
    }
    return 0;
}
