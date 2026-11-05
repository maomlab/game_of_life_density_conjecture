/* Forward RUP checker for UNSAT proofs (ROADMAP U1).

   usage: drup_check FORMULA.cnf PROOF.drup
   FORMULA: DIMACS CNF.  PROOF: lemma lines "l1 ... lk 0", deletion lines "d l1 ... 0", as written
   by CaDiCaL (pysat get_proof).  Every lemma must be a reverse unit propagation (RUP) consequence of
   the formula and the earlier lemmas; deletions are ignored, which is sound because every kept
   clause is implied by the formula (it only makes checking slower).  The proof is accepted when a
   lemma is the empty clause, or unit propagation on the formula and all lemmas gives a conflict.
   Exit 0 and "VERIFIED" on success; exit 1 with the failing lemma otherwise.  RAT lemmas (not RUP)
   are reported as failures. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int nv = 0;
static int **cl = 0, *clen = 0, ncl = 0, capcl = 0;   /* clauses */
static int **wl = 0, *wn = 0, *wcap = 0;              /* watch lists per literal index */
static signed char *val = 0;                          /* value per variable: 0, 1, -1 */
static int *trail = 0, ntrail = 0;

static int li(int l) { return l > 0 ? 2 * l : 2 * (-l) + 1; }
static int lv(int l) { int v = val[abs(l)]; return l > 0 ? v : -v; }

static void grow(int v) {
  if (v <= nv) return;
  int old = nv; nv = v;
  val = realloc(val, nv + 1); memset(val + old + 1, 0, nv - old);
  wl = realloc(wl, sizeof(int *) * (2 * nv + 2)); wn = realloc(wn, sizeof(int) * (2 * nv + 2));
  wcap = realloc(wcap, sizeof(int) * (2 * nv + 2));
  for (int i = 2 * old + 2; i < 2 * nv + 2; i++) { wl[i] = 0; wn[i] = 0; wcap[i] = 0; }
  trail = realloc(trail, sizeof(int) * (nv + 1));
}

static void watch(int l, int c) {
  int i = li(l);
  if (wn[i] == wcap[i]) { wcap[i] = wcap[i] ? 2 * wcap[i] : 4; wl[i] = realloc(wl[i], sizeof(int) * wcap[i]); }
  wl[i][wn[i]++] = c;
}

static int assign(int l) { /* 0 on conflict */
  int v = lv(l);
  if (v == 1) return 1;
  if (v == -1) return 0;
  val[abs(l)] = l > 0 ? 1 : -1; trail[ntrail++] = l; return 1;
}

static int propagate(int from) { /* 0 on conflict */
  for (int q = from; q < ntrail; q++) {
    int fl = -trail[q], i = li(fl);              /* clauses watching the now-false literal */
    int k = 0;
    for (int j = 0; j < wn[i]; j++) {
      int c = wl[i][j], *C = cl[c], n = clen[c];
      if (C[0] == fl) { C[0] = C[1]; C[1] = fl; }
      if (lv(C[0]) == 1) { wl[i][k++] = c; continue; }
      int moved = 0;
      for (int m = 2; m < n; m++) if (lv(C[m]) != -1) {
        C[1] = C[m]; C[m] = fl; watch(C[1], c); moved = 1; break;
      }
      if (moved) continue;
      wl[i][k++] = c;
      if (!assign(C[0])) { for (j++; j < wn[i]; j++) wl[i][k++] = wl[i][j]; wn[i] = k; return 0; }
    }
    wn[i] = k;
  }
  return 1;
}

static int conflict_top = 0;
static void add_clause(int *lits, int n) {
  if (conflict_top) return;
  if (ncl == capcl) { capcl = capcl ? 2 * capcl : 1024; cl = realloc(cl, sizeof(int *) * capcl); clen = realloc(clen, sizeof(int) * capcl); }
  int *C = malloc(sizeof(int) * (n ? n : 1)); memcpy(C, lits, sizeof(int) * n);
  cl[ncl] = C; clen[ncl] = n;
  if (n == 0) { conflict_top = 1; return; }
  if (n == 1) { int t0 = ntrail; if (!assign(C[0]) || !propagate(t0)) conflict_top = 1; ncl++; return; }
  /* watch two non-false literals if possible */
  for (int a = 0; a < 2; a++) for (int m = a; m < n; m++) if (lv(C[m]) != -1) { int t = C[a]; C[a] = C[m]; C[m] = t; break; }
  watch(C[0], ncl); watch(C[1], ncl); ncl++;
  if (lv(C[0]) == -1) conflict_top = 1;                       /* all false */
  else if (lv(C[1]) == -1 && lv(C[0]) == 0) { int t0 = ntrail; if (!assign(C[0]) || !propagate(t0)) conflict_top = 1; }
}

static int rup(int *lits, int n) { /* 1 if lits is RUP */
  if (conflict_top) return 1;
  int t0 = ntrail, ok = 0;
  for (int i = 0; i < n; i++) if (!assign(-lits[i])) { ok = 1; break; }
  if (!ok) ok = !propagate(t0);
  for (int i = t0; i < ntrail; i++) val[abs(trail[i])] = 0;
  ntrail = t0;
  return ok;
}

static int *buf = 0, nbuf = 0, capbuf = 0;
static void push(int x) { if (nbuf == capbuf) { capbuf = capbuf ? 2 * capbuf : 64; buf = realloc(buf, sizeof(int) * capbuf); } buf[nbuf++] = x; }

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: drup_check FORMULA.cnf PROOF.drup\n"); return 2; }
  FILE *f = fopen(argv[1], "r"); if (!f) { perror(argv[1]); return 2; }
  char line[1 << 16]; long nform = 0;
  while (fgets(line, sizeof line, f)) {
    if (line[0] == 'c' || line[0] == 'p' || line[0] == '\n') continue;
    char *s = line; int x; int off;
    while (sscanf(s, "%d%n", &x, &off) == 1) { s += off; if (x == 0) { add_clause(buf, nbuf); nbuf = 0; nform++; } else { grow(abs(x)); push(x); } }
  }
  fclose(f);
  /* top-level propagation of the formula itself */
  if (!conflict_top && !propagate(0)) conflict_top = 1;
  FILE *g = fopen(argv[2], "r"); if (!g) { perror(argv[2]); return 2; }
  long nlem = 0, ndel = 0; int empty = 0;
  while (fgets(line, sizeof line, g)) {
    char *s = line; int del = 0, x, off;
    while (*s == ' ') s++;
    if (*s == 'd') { del = 1; s++; }
    nbuf = 0; int done = 0;
    while (sscanf(s, "%d%n", &x, &off) == 1) { s += off; if (x == 0) { done = 1; break; } grow(abs(x)); push(x); }
    if (!done) continue;
    if (del) { ndel++; continue; }
    nlem++;
    if (!rup(buf, nbuf)) { printf("FAILED: lemma %ld is not RUP:", nlem); for (int i = 0; i < nbuf; i++) printf(" %d", buf[i]); printf("\n"); return 1; }
    if (nbuf == 0) { empty = 1; break; }
    add_clause(buf, nbuf);
  }
  fclose(g);
  if (empty || conflict_top) { printf("VERIFIED: %ld clauses, %ld lemmas (%ld deletions ignored)\n", nform, nlem, ndel); return 0; }
  printf("FAILED: no empty clause and no top-level conflict (%ld lemmas)\n", nlem);
  return 1;
}
