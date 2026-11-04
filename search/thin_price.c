/* Pricing for the 3 x k thin-window LP (column generation, p2_thin_colgen.py).

A 3 x k pattern is a word of k rows (6 bits: column i, phase t at bit i + 3t) whose consecutive
row triples are admissible 3x3 pair windows.  A certificate (c, h_H, h_V) is valid on a word P iff
    val(P) + kappa g(P) + h_H[R(P)] - h_H[L(P)] + h_V[T(P)] - h_V[B(P)] <= c,
with L, R the left / right two columns (4 bits per row) and B, T the bottom / top k - 1 rows.
Only closed words are priced: words whose four keys all occur in the restricted LP (a word with a
new key cannot carry mass alone, and its h there is free).  This program enumerates every word and
reports, for
every glue class (canonical 18-bit code) outside the motif set M, how many violating words contain
it and the largest violation; also the number of violating words made of allowed + M windows only.
usage: thin_price DIR THREADS   (DIR holds params.txt, tables.bin, hH.bin, hV.bin; writes price.bin) */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <math.h>

#define NC (1 << 18)
static int K, OJ;
static double C0, KAP, TOL;
static uint8_t *adm, *ok, *inM;          /* by 18-bit code; inM by canonical code */
static uint32_t *canon;
static uint8_t good[1 << 18];            /* by r0 | r1 << 6 | r2 << 12 */
static uint8_t gl[1 << 18], bad[1 << 18]; /* glue; glue outside M */
static uint32_t cls[1 << 18];

typedef struct { uint64_t *k; double *v; uint64_t mask; } table;
static table HH, HV;

static uint64_t mix(uint64_t x) {
    x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33;
    return x;
}
static double get(const table *t, uint64_t key) {
    uint64_t i = mix(key) & t->mask;
    for (;;) {
        if (t->k[i] == UINT64_MAX) return NAN;
        if (t->k[i] == key) return t->v[i];
        i = (i + 1) & t->mask;
    }
}
static void load(table *t, const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    uint64_t n;
    if (fread(&n, 8, 1, f) != 1) exit(1);
    uint64_t *ks = malloc(n * 8); double *vs = malloc(n * 8);
    if (fread(ks, 8, n, f) != n || fread(vs, 8, n, f) != n) { fprintf(stderr, "short %s\n", path); exit(1); }
    fclose(f);
    uint64_t sz = 1; while (sz < 2 * n + 16) sz <<= 1;
    t->mask = sz - 1; t->k = malloc(sz * 8); t->v = malloc(sz * 8);
    memset(t->k, 0xff, sz * 8);
    for (uint64_t j = 0; j < n; j++) {
        uint64_t i = mix(ks[j]) & t->mask;
        while (t->k[i] != UINT64_MAX) i = (i + 1) & t->mask;
        t->k[i] = ks[j]; t->v[i] = vs[j];
    }
    free(ks); free(vs);
}

/* 18-bit PAIR code of rows (r0, r1, r2): bit t*9 + 3*jj + i */
static uint32_t code3(int r0, int r1, int r2) {
    int rs[3] = {r0, r1, r2};
    uint32_t c = 0;
    for (int jj = 0; jj < 3; jj++)
        for (int t = 0; t < 2; t++)
            for (int i = 0; i < 3; i++)
                c |= (uint32_t)((rs[jj] >> (i + 3 * t)) & 1) << (t * 9 + 3 * jj + i);
    return c;
}
static inline uint64_t two(int r, int o) {
    return ((r >> o) & 1) | (((r >> (o + 1)) & 1) << 1) | (((r >> (3 + o)) & 1) << 2) | (((r >> (4 + o)) & 1) << 3);
}

typedef struct {
    int id, nth;
    double *mx; uint64_t *cnt;
    uint64_t words, open, viol, viol_inM;
    double worst;
} job;

static void leaf(job *J, const int *w) {
    uint64_t L = 0, R = 0, T = 0, B = 0;
    for (int j = 0; j < K; j++) {
        L |= two(w[j], 0) << (4 * j);
        R |= two(w[j], 1) << (4 * j);
        if (j < K - 1) B |= (uint64_t)w[j] << (6 * j);
        if (j > 0) T |= (uint64_t)w[j] << (6 * (j - 1));
    }
    double val = 0.5 * (((w[OJ] >> 1) & 1) + ((w[OJ] >> 4) & 1));
    int g = gl[w[OJ - 1] | w[OJ] << 6 | w[OJ + 1] << 12];
    double rc = val + KAP * g + get(&HH, R) - get(&HH, L) + get(&HV, T) - get(&HV, B) - C0;
    J->words++;
    if (isnan(rc)) { J->open++; return; }
    if (rc <= TOL) return;
    J->viol++;
    if (rc > J->worst) J->worst = rc;
    int any = 0;
    for (int j = 0; j + 2 < K; j++) {
        int s = w[j] | w[j + 1] << 6 | w[j + 2] << 12;
        if (!bad[s]) continue;
        any = 1;
        uint32_t c = cls[s];
        J->cnt[c]++;
        if (rc > J->mx[c]) J->mx[c] = rc;
    }
    if (!any) J->viol_inM++;
}

static void dfs(job *J, int *w, int d) {
    if (d == K) { leaf(J, w); return; }
    int base = w[d - 2] | w[d - 1] << 6;
    for (int r = 0; r < 64; r++) {
        if (!good[base | r << 12]) continue;
        w[d] = r;
        dfs(J, w, d + 1);
    }
}

static void *run(void *arg) {
    job *J = arg;
    int w[32];
    for (int p = J->id; p < 4096; p += J->nth) {
        w[0] = p & 63; w[1] = p >> 6;
        dfs(J, w, 2);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: thin_price DIR THREADS\n"); return 1; }
    char path[4096];
    snprintf(path, sizeof path, "%s/params.txt", argv[1]);
    FILE *f = fopen(path, "r");
    if (!f || fscanf(f, "%d %lf %lf %lf", &K, &C0, &KAP, &TOL) != 4) { fprintf(stderr, "params\n"); return 1; }
    fclose(f);
    OJ = K / 2;
    adm = malloc(NC); ok = malloc(NC); inM = malloc(NC); canon = malloc(NC * 4);
    snprintf(path, sizeof path, "%s/tables.bin", argv[1]);
    f = fopen(path, "rb");
    if (!f || fread(adm, 1, NC, f) != NC || fread(ok, 1, NC, f) != NC || fread(inM, 1, NC, f) != NC ||
        fread(canon, 4, NC, f) != NC) { fprintf(stderr, "tables\n"); return 1; }
    fclose(f);
    for (int s = 0; s < (1 << 18); s++) {
        uint32_t c = code3(s & 63, (s >> 6) & 63, s >> 12);
        good[s] = adm[c];
        gl[s] = adm[c] && !ok[c];
        cls[s] = canon[c];
        bad[s] = gl[s] && !inM[canon[c]];
    }
    snprintf(path, sizeof path, "%s/hH.bin", argv[1]); load(&HH, path);
    snprintf(path, sizeof path, "%s/hV.bin", argv[1]); load(&HV, path);
    int nth = atoi(argv[2]);
    job *J = calloc(nth, sizeof(job));
    pthread_t *th = malloc(nth * sizeof(pthread_t));
    for (int i = 0; i < nth; i++) {
        J[i].id = i; J[i].nth = nth;
        J[i].mx = calloc(NC, 8); J[i].cnt = calloc(NC, 8);
        pthread_create(&th[i], NULL, run, &J[i]);
    }
    double *mx = calloc(NC, 8); uint64_t *cnt = calloc(NC, 8);
    uint64_t words = 0, open = 0, viol = 0, vin = 0; double worst = 0;
    for (int i = 0; i < nth; i++) {
        pthread_join(th[i], NULL);
        words += J[i].words; open += J[i].open; viol += J[i].viol; vin += J[i].viol_inM;
        if (J[i].worst > worst) worst = J[i].worst;
        for (int c = 0; c < NC; c++) {
            cnt[c] += J[i].cnt[c];
            if (J[i].mx[c] > mx[c]) mx[c] = J[i].mx[c];
        }
    }
    printf("words %llu open %llu violating %llu (inside M: %llu) worst %.3e\n", (unsigned long long)words,
           (unsigned long long)open, (unsigned long long)viol, (unsigned long long)vin, worst);
    snprintf(path, sizeof path, "%s/price.bin", argv[1]);
    f = fopen(path, "wb");
    fwrite(mx, 8, NC, f); fwrite(cnt, 8, NC, f);
    fclose(f);
    return 0;
}
