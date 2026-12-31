/* Carrying a solved point between two marked graphs (search/marked_lp.py: old_vertices, places; search/marked_coarsen.py: carry), the parts that touch every vertex or files as large as the graph.
   A library: search/marked_graph.py shared('marked_carry').  In numpy, one core, these were four of the five minutes before a solve on 2.8e8 vertices.

   join:    for every vertex of a finer graph the place of its image in the sorted keys of the coarser one (-1: none), and whether it lies there upside down.
            Every 64th key in an array of its own, 32 searches side by side, so that a search waits for memory two or three times, not 28.
   gather:  numbers at rising places of a file, read in blocks in parallel (mapped files wait for one page after the other on scratch).
   places:  the row of a vertex with a given byte, -1: there is none. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <omp.h>
#define GROUP 32
#define STEP 64

static inline uint64_t f3(uint64_t e) { return (e & 1) << 2 | (e & 2) | e >> 2; }

int join(int64_t nold, const uint64_t *okey, int64_t n, const uint64_t *key, int64_t K, const int64_t *old, int64_t *at, uint8_t *up) {
    if (nold < 1) return 1;
    uint64_t fl[64]; for (uint64_t e = 0; e < 64; e++) fl[e] = f3(e & 7) | f3(e >> 3) << 3;
    int64_t ns = (nold + STEP - 1) / STEP, bad = 0;
    uint64_t *samp = malloc(8 * ns); if (!samp) return 2;
    #pragma omp parallel for schedule(static)
    for (int64_t j = 0; j < ns; j++) samp[j] = okey[j * STEP];
    #pragma omp parallel for schedule(dynamic, 4096) reduction(+: bad)
    for (int64_t g = 0; g < (n + GROUP - 1) / GROUP; g++) {
        int64_t i0 = g * GROUP; int m = n - i0 < GROUP ? (int)(n - i0) : GROUP;
        uint64_t q[GROUP]; int64_t lo[GROUP];
        for (int i = 0; i < m; i++) {
            uint64_t k = key[i0 + i], a = k >> 56 & 63, b = k >> 50 & 63, s = k >> 25 & 0x1FFFFFF, t = k & 0x1FFFFFF;
            if ((int64_t)s >= K || (int64_t)t >= K) { bad++; s = t = 0; }
            uint64_t x = a << 56 | b << 50 | (uint64_t)old[s] << 25 | (uint64_t)old[t], y = fl[a] << 56 | fl[b] << 50 | (uint64_t)old[t] << 25 | (uint64_t)old[s];
            up[i0 + i] = y < x; q[i] = y < x ? y : x; lo[i] = 0;
        }
        for (int64_t len = ns; len > 1;) {                    /* the last sample <= q, or the first */
            int64_t half = len / 2; len -= half;
            for (int i = 0; i < m; i++) { lo[i] += samp[lo[i] + half] <= q[i] ? half : 0; __builtin_prefetch(samp + lo[i] + len / 2); }
        }
        for (int i = 0; i < m; i++) { lo[i] *= STEP; __builtin_prefetch(okey + lo[i] + STEP / 2); }
        for (int64_t half = STEP / 2; half; half /= 2)
            for (int i = 0; i < m; i++) { if (lo[i] + half < nold && okey[lo[i] + half] <= q[i]) lo[i] += half; __builtin_prefetch(okey + lo[i] + half / 2); }
        for (int i = 0; i < m; i++) at[i0 + i] = okey[lo[i]] == q[i] ? lo[i] : -1;
    }
    free(samp);
    return bad ? 3 : 0;
}

int gather(const char *path, int64_t size, int64_t n, const int64_t *at, uint8_t *out) {
    int fd = open(path, O_RDONLY), bad = 0; if (fd < 0) return 1;
    int64_t total = lseek(fd, 0, SEEK_END) / size, most = (16 << 20) / size;         /* blocks of 16 MB, one after the other: 1.9 GB/s on scratch */
    for (int64_t i = 0; i < n; i++) if (at[i] < 0 || at[i] >= total || (i && at[i] < at[i - 1])) { close(fd); return 3; }
    #pragma omp parallel reduction(+: bad)
    {
        uint8_t *buf = malloc(most * size); if (!buf) bad++;
        #pragma omp for schedule(dynamic, 1)
        for (int64_t b = 0; b < (total + most - 1) / most; b++) {
            int64_t i = 0, j = n, a = b * most, end = a + most < total ? a + most : total;
            if (bad) continue;
            while (i < j) { int64_t m = (i + j) / 2; if (at[m] < a) i = m + 1; else j = m; }
            if (i == n || at[i] >= end) continue;
            for (int64_t got = 0; got < (end - a) * size;) {
                ssize_t r = pread(fd, buf + got, (end - a) * size - got, a * size + got);
                if (r <= 0) { bad++; break; }
                got += r;
            }
            if (size == 1) for (; i < n && at[i] < end; i++) out[i] = buf[at[i] - a];
            else for (; i < n && at[i] < end; i++) memcpy(out + i * size, buf + (at[i] - a) * size, size);
        }
        free(buf);
    }
    close(fd);
    return bad ? 2 : 0;
}

void places(const uint16_t *deg, const int64_t *first, const uint8_t *c, int64_t n, const int64_t *v, const uint8_t *byte, int64_t *e) {
    #pragma omp parallel for schedule(static)
    for (int64_t i = 0; i < n; i++) {
        if (i + 16 < n) { __builtin_prefetch(first + v[i + 16]); __builtin_prefetch(deg + v[i + 16]); }
        if (i + 8 < n) __builtin_prefetch(c + first[v[i + 8]]);
        const uint8_t *r = c + first[v[i]], *p = memchr(r, byte[i], deg[v[i]]);
        e[i] = p ? first[v[i]] + (p - r) : -1;
    }
}
