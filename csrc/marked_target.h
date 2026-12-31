/* The target of a row, worked out instead of stored (2026-12-30; ROADMAP 4f).  csrc/marked_orbits.c numbers the vertices in the order of their keys a(6) b(6) k(25) q(25), and the key of a target follows
   from the key of the source, the byte of the row and the table.  So 4 of the 5 bytes of a row need not be kept.  The place of a key: the vertices with the same (a, b, k) are one run; a state k knows the
   two upper rows of its last two letters a and b, so at most 16 runs belong to it, told apart by the lower row of a and b; within the run a binary search for q.
   For C and CUDA: TG_FN goes before the functions; TGQ(t, i) is q of vertex i. */
#ifndef MARKED_TARGET_H
#define MARKED_TARGET_H
#include <stdint.h>
#ifdef __CUDACC__
#define TG_FN __device__ static inline
#define TGQ(t, i) ((t).q[i])
#else
#define TG_FN static inline
#define TGQ(t, i) ((uint32_t)((t).key[i] & 0x1FFFFFF))
#endif
/* key, blk: of the sources; q: of all vertices (card); tab: K x 64; run: K x 16 x (begin, end); top, bot, flip: 64 bytes each; own: 2^18 */
typedef struct { const uint64_t *key; const uint32_t *blk, *q; const int32_t *tab; const uint32_t *run; const uint8_t *top, *bot, *flip, *own; } Tg;

TG_FN int tg_slot(int a, int b) { return (a >> 2 & 1) | (a >> 4 & 2) | (b & 4) | (b >> 2 & 8); }

TG_FN int64_t tg_place(const Tg t, int a, int b, uint32_t k, uint32_t q) {              /* the vertex (a, b, k, q) or its flip, whichever has the smaller key */
    const int fa = t.flip[a], fb = t.flip[b];
    const uint64_t x = (uint64_t)a << 56 | (uint64_t)b << 50 | (uint64_t)k << 25 | q, y = (uint64_t)fa << 56 | (uint64_t)fb << 50 | (uint64_t)q << 25 | k;
    if (y < x) { const uint32_t s = k; k = q; q = s; a = fa; b = fb; }
    const uint32_t *r = t.run + 2 * ((uint64_t)k * 16 + tg_slot(a, b));
    uint32_t lo = r[0], n = r[1] - r[0];
    if (!n) return -1;
    while (n > 1) { const uint32_t h = n >> 1; if (TGQ(t, lo + h) <= q) lo += h; n -= h; }
    return TGQ(t, lo) == q ? (int64_t)lo : -1;
}

TG_FN int64_t tg_target(const Tg t, uint64_t key, uint32_t blk, uint32_t by) {
    const int a = (int)(key >> 56), b = (int)(key >> 50 & 63); const uint32_t k = (uint32_t)(key >> 25 & 0x1FFFFFF), q = (uint32_t)(key & 0x1FFFFFF);
    if (blk >> 30 & by >> 6 & 1) return tg_place(t, a, b, (uint32_t)t.tab[(uint64_t)k * 64 + (by & 63)], q);      /* silent: only the top or the bottom pair steps */
    if (blk >> 31 & by >> 7) return tg_place(t, a, b, k, (uint32_t)t.tab[(uint64_t)q * 64 + (by & 63)]);
    const int c = by & 63, o = t.own[a << 12 | b << 6 | c] << 5;
    return tg_place(t, b, c, (uint32_t)t.tab[(uint64_t)k * 64 + (t.top[c] | (by >> 6 & 1) << 4 | o)], (uint32_t)t.tab[(uint64_t)q * 64 + (t.bot[c] | (by >> 7) << 4 | o)]);
}
#endif
