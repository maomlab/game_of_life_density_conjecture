/* Every period-2 orbit of Life on the twisted torus Z^2 / <(a,0),(s,b)> (N = a*b <= 32): one line
   "P2 a b s x y" per pair {x, y = step x} with x < y.  usage: [STILL=1] p2dump a b s
   (STILL=1: every still life instead, as lines "P2 a b s x x")
   (step function and table copied from cycles.c, whose header follows)
   All cycles of Life on the twisted torus
   Prints the maximum average density over cycles, and every cycle with average density > 1/2.
   Also records single-phase maxima (Elkies' questions): the densest phase of any cycle, the
   densest phase of a period-2 cycle, and the densest phase for each period; prints every
   period-2 cycle with a phase above 1/2 (P2PHASE) and every cycle with a phase above 3/4
   (PHASE34).  With DUMP_HALF=1 in the environment, prints every cycle of average density
   exactly 1/2 (HALF lines), for use as defect backgrounds.
   usage: cycles a b s */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int a, b, s, N;
static uint8_t *T;   /* T[(up<<2a)|(mid<<a)|down] = next mid row */

static int getb(uint32_t r, int i) { i = ((i % a) + a) % a; return (r >> i) & 1; }
static uint32_t rotr(uint32_t r, int k) {   /* out bit i = r bit (i+k) mod a */
    uint32_t o = 0;
    for (int i = 0; i < a; i++) o |= (uint32_t)getb(r, i + k) << i;
    return o;
}
static uint32_t rotup[256], rotdn[256];

static uint32_t MASK;
static inline uint32_t rotk(uint32_t r, int k) { k = ((k % a) + a) % a; return k == 0 ? r : (((r >> k) | (r << (a - k))) & MASK); }
static inline uint32_t step_bs(uint32_t x) {   /* bit-sliced fallback for a > 8 */
    uint32_t mask = MASK, y = 0;
    for (int j = 0; j < b; j++) {
        uint32_t mid = (x >> (j * a)) & mask, up, dn;
        if (j > 0) up = (x >> ((j - 1) * a)) & mask; else up = rotk((x >> ((b - 1) * a)) & mask, s);
        if (j < b - 1) dn = (x >> ((j + 1) * a)) & mask; else dn = rotk(x & mask, -s);
        uint32_t in[8] = { rotk(up, -1), up, rotk(up, 1), rotk(mid, -1), rotk(mid, 1), rotk(dn, -1), dn, rotk(dn, 1) };
        uint32_t s0 = 0, s1 = 0, s2 = 0;
        for (int k = 0; k < 8; k++) { uint32_t c0 = s0 & in[k]; s0 ^= in[k]; uint32_t c1 = s1 & c0; s1 ^= c0; s2 ^= c1; }
        y |= ((s1 & ~s2) & (s0 | mid)) << (j * a);
    }
    return y;
}
static inline uint32_t step(uint32_t x) {
    if (a > 8) return step_bs(x);
    uint32_t mask = (1u << a) - 1, y = 0;
    for (int j = 0; j < b; j++) {
        uint32_t mid = (x >> (j * a)) & mask;
        uint32_t up, dn;
        /* row j-1 */
        if (j > 0) up = (x >> ((j - 1) * a)) & mask; else up = rotup[(x >> ((b - 1) * a)) & mask];
        if (j < b - 1) dn = (x >> ((j + 1) * a)) & mask; else dn = rotdn[x & mask];
        y |= (uint32_t)T[(up << (2 * a)) | (mid << a) | dn] << (j * a);
    }
    return y;
}

int main(int argc, char **argv) {
    a = atoi(argv[1]); b = atoi(argv[2]); s = atoi(argv[3]); N = a * b;
    if (N > 32) { fprintf(stderr, "too big\n"); return 1; }
    MASK = (a == 32) ? 0xffffffffu : ((1u << a) - 1);
    /* (i, -1) == (i + s, b-1): row -1 = row b-1 rotated by s;  (i, b) == (i - s, 0) */
    if (a <= 8) for (uint32_t r = 0; r < (1u << a); r++) { rotup[r] = rotr(r, s); rotdn[r] = rotr(r, -s); }
    size_t TS = a <= 8 ? (size_t)1 << (3 * a) : 1;
    T = malloc(TS);
    for (size_t k = 0; a <= 8 && k < TS; k++) {
        uint32_t up = k >> (2 * a), mid = (k >> a) & ((1u << a) - 1), dn = k & ((1u << a) - 1);
        uint32_t o = 0;
        for (int i = 0; i < a; i++) {
            int c = getb(up, i - 1) + getb(up, i) + getb(up, i + 1) + getb(mid, i - 1) + getb(mid, i + 1)
                  + getb(dn, i - 1) + getb(dn, i) + getb(dn, i + 1);
            int cur = getb(mid, i);
            if (c == 3 || (cur && c == 2)) o |= 1u << i;
        }
        T[k] = o;
    }
    uint64_t NS = (uint64_t)1 << N;
    uint64_t cnt = 0;
    for (uint64_t x = 0; x < NS; x++) {
        uint32_t y = step((uint32_t)x);
        if (getenv("STILL") ? (y == x) : (y > x && step(y) == x)) { printf("P2 %d %d %d %u %u\n", a, b, s, (uint32_t)x, y); cnt++; }
    }
    fprintf(stderr, "a=%d b=%d s=%d: %llu period-2 pairs\n", a, b, s, (unsigned long long)cnt);
    return 0;
}
