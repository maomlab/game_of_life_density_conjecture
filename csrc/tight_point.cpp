/* Which rows of A x <= b every solution holds with equality, and a point at which these are equal and all others have slack EPS (2027-01-01): the end of phase 2 of search/marked_exact.py by
   Newton steps on the active rows, from a point that the first-order method has brought near.

     minimize  W^2/2 sum_T r^2 + 1/2 sum_{not T} max(r + eps, 0)^2,   r = A x - b,   T empty at first.
   The minimum is a least squares problem on the rows with r > -eps (LSMR, columns scaled to length 1; exact line search, the function is a parabola in pieces).  There the multipliers
   mu = W^2 r on T, max(r + eps, 0) elsewhere, satisfy A^T mu = 0: a row off T with mu > 0 is on a circulation without gain, so every solution has it tight (for eps small enough).  These rows
   join T, until the minimum is 0.  The weight W of the rows known: on a circulation through L of them and one unknown row, that row gets mu = EPS / (1 + L / W^2), with W = 1 too little to be seen.
    Nothing here is proof: the equations are solved exactly by tight_solve and every row is checked in integers.

   input: int64 m, n, nnz; double eps; int64 ptr[m+1]; int32 col[nnz]; int16 val[nnz]; double b[m]; double x[n]; perhaps uint8 T[m], the rows known to be tight        output: double x[n]; double mu[m]; uint8 T[m]
   usage: tight_point IN OUT [SECONDS] [INNER] [EARLY: a stage ends when a step gains less than this part] [SURE: mu / EPS from which a row joins] [W]       exit 0: minimum 0; 1: out of time; 4: no further row although the minimum is above 0 */
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef std::vector<double> V;
template <class T> static void rd(FILE *f, T *p, size_t n) { if (fread(p, sizeof(T), n, f) != n) { printf("short input\n"); exit(2); } }
static double norm(const V &a) { double s = 0; const int64_t n = a.size();
#pragma omp parallel for reduction(+ : s) schedule(static)
    for (int64_t i = 0; i < n; i++) s += a[i] * a[i];
    return sqrt(s); }
static void scale(V &a, double c) {
#pragma omp parallel for schedule(static)
    for (int64_t i = 0; i < (int64_t)a.size(); i++) a[i] *= c; }
static void rot(double a, double b, double &c, double &s, double &r) { r = hypot(a, b); if (r == 0) { c = 1; s = 0; } else { c = a / r; s = b / r; } }

struct Sub {                                     /* the active rows, by rows and by columns, columns scaled */
    int64_t m = 0, n = 0;
    std::vector<int64_t> rp, cp; std::vector<int32_t> ci, ri, cols; std::vector<float> rv, cv; V w;
    void mul(const V &x, V &y, double c) const { /* y = B x - c y */
#pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < m; i++) { double s = 0; for (int64_t e = rp[i]; e < rp[i + 1]; e++) s += rv[e] * w[ci[e]] * x[ci[e]]; y[i] = s - c * y[i]; } }
    void tmul(const V &u, V &y, double c) const {
#pragma omp parallel for schedule(dynamic, 4096)
        for (int64_t j = 0; j < n; j++) { double s = 0; for (int64_t e = cp[j]; e < cp[j + 1]; e++) s += cv[e] * u[ri[e]]; y[j] = s * w[j] - c * y[j]; } }
};

/* LSMR (Fong, Saunders 2011) for min |B x - g| ; returns the iterations */
static int lsmr(const Sub &B, const V &g, V &x, double tol, int most, double &ar) {
    V u = g, v(B.n, 0.0), h, hb(B.n, 0.0); x.assign(B.n, 0.0);
    const double normb = norm(u); ar = 0; if (normb == 0) return 0;
    scale(u, 1 / normb); B.tmul(u, v, 0); double beta = normb, alpha = norm(v); if (alpha == 0) return 0;
    scale(v, 1 / alpha); h = v;
    double zb = alpha * beta, ab = alpha, rho = 1, rhob = 1, cb = 1, sb = 0, bdd = beta, bd = 0, rdo = 1, tto = 0, tht = 0, zeta = 0, nA2 = alpha * alpha;
    for (int it = 1; it <= most; it++) {
        B.mul(v, u, alpha); beta = norm(u); if (beta > 0) scale(u, 1 / beta);
        B.tmul(u, v, beta); alpha = norm(v); if (alpha > 0) scale(v, 1 / alpha);
        double c, s, rold = rho; rot(ab, beta, c, s, rho); const double thn = s * alpha; ab = c * alpha;
        const double rbo = rhob, zo = zeta, thb = sb * rho; rot(cb * rho, thn, cb, sb, rhob); zeta = cb * zb; zb = -sb * zb;
        const double a1 = thb * rho / (rold * rbo), a2 = zeta / (rho * rhob), a3 = thn / rho; double nx = 0;
#pragma omp parallel for reduction(+ : nx) schedule(static)
        for (int64_t j = 0; j < B.n; j++) { hb[j] = h[j] - a1 * hb[j]; x[j] += a2 * hb[j]; h[j] = v[j] - a3 * h[j]; nx += x[j] * x[j]; }
        const double bh = c * bdd; bdd = -s * bdd; const double tho = tht; double co, so, rto; rot(rdo, thb, co, so, rto);
        tht = so * rhob; rdo = co * rhob; bd = -so * bd + co * bh; tto = (zo - tho * tto) / rto; const double td = (zeta - tht * tto) / rdo;
        const double nr = sqrt((bd - td) * (bd - td) + bdd * bdd); nA2 += beta * beta; const double nA = sqrt(nA2); nA2 += alpha * alpha;
        ar = nr > 0 ? fabs(zb) / (nA * nr) : 0;
        if (ar <= tol || nr <= tol * (normb + nA * sqrt(nx)) || alpha == 0) return it;
    }
    return most;
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    const double most = argc > 3 ? atof(argv[3]) : 1e9; const int inner = argc > 4 ? atoi(argv[4]) : 20000; double early = argc > 5 ? atof(argv[5]) : 1e-3, sure = argc > 6 ? atof(argv[6]) : 0.05; const double om = argc > 7 ? atof(argv[7]) : 10, om2 = om * om;
    auto t0 = std::chrono::steady_clock::now(); auto sec = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
    FILE *f = fopen(argv[1], "rb"); if (!f) return 2;
    int64_t hd[3]; double eps; rd(f, hd, 3); rd(f, &eps, 1); const int64_t m = hd[0], n = hd[1], nz = hd[2];
    std::vector<int64_t> ptr(m + 1); std::vector<int32_t> col(nz); std::vector<int16_t> val(nz); V b(m), x(n), r(m), Ad(m), d(n, 0.0), mu(m, 0.0), dx; std::vector<uint8_t> T(m, 0);
    rd(f, ptr.data(), m + 1); rd(f, col.data(), nz); rd(f, val.data(), nz); rd(f, b.data(), m); rd(f, x.data(), n); { uint8_t one; if (fread(&one, 1, 1, f) == 1) { T[0] = one; rd(f, T.data() + 1, m - 1); } } fclose(f);
    auto mul = [&](const V &y, V &o, const V *sub) {
#pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < m; i++) { double s = 0; for (int64_t e = ptr[i]; e < ptr[i + 1]; e++) s += val[e] * y[col[e]]; o[i] = sub ? s - (*sub)[i] : s; } };
    auto F = [&] { double s = 0;
#pragma omp parallel for reduction(+ : s) schedule(static)
        for (int64_t i = 0; i < m; i++) { const double q = T[i] ? om * r[i] : std::max(r[i] + eps, 0.0); s += q * q; }
        return s / 2; };
    auto near = [&] { double big = 0;                 /* good enough for the exact solution: equal to 1e-5 EPS, the others within half a percent of EPS */
#pragma omp parallel for reduction(max : big) schedule(static)
        for (int64_t i = 0; i < m; i++) big = std::max(big, T[i] ? fabs(r[i]) / (1e-5 * eps) : (r[i] + eps) / (0.005 * eps));
        return big < 1; };
    mul(x, r, &b); int64_t nT = 0; for (uint8_t q : T) nT += q; long its = 0; int code = 1; double f1 = F();
    printf("%ld rows x %ld columns, slack %g; %ld rows tight from the start\n", (long)m, (long)n, eps, (long)nT); fflush(stdout);
    std::vector<int32_t> num(n, -1);
    for (int outer = 0; outer < 200; outer++) {
        double tol = 1e-5; bool small = false;
        for (int k = 0; k < 1000; k++) {
            std::vector<int64_t> S; for (int64_t i = 0; i < m; i++) if (T[i] || r[i] > -eps * (1 + 1e-7)) S.push_back(i);
            Sub B; B.m = S.size(); B.rp.assign(B.m + 1, 0); V g(B.m);
            for (int64_t i = 0; i < B.m; i++) { const int64_t q = S[i]; g[i] = -(T[q] ? om * r[q] : r[q] + eps); B.rp[i + 1] = B.rp[i] + ptr[q + 1] - ptr[q]; for (int64_t e = ptr[q]; e < ptr[q + 1]; e++) if (num[col[e]] < 0) { num[col[e]] = (int32_t)B.cols.size(); B.cols.push_back(col[e]); } }
            B.n = B.cols.size(); B.ci.resize(B.rp[B.m]); B.rv.resize(B.rp[B.m]); B.ri.resize(B.rp[B.m]); B.cv.resize(B.rp[B.m]); B.cp.assign(B.n + 1, 0); B.w.assign(B.n, 0.0);
            for (int64_t i = 0; i < B.m; i++) for (int64_t e = ptr[S[i]], o = B.rp[i]; e < ptr[S[i] + 1]; e++, o++) { const int32_t j = num[col[e]]; B.ci[o] = j; const double c = T[S[i]] ? om * val[e] : val[e]; B.rv[o] = (float)c; B.cp[j + 1]++; B.w[j] += c * c; }
            for (int64_t j = 0; j < B.n; j++) { B.cp[j + 1] += B.cp[j]; B.w[j] = B.w[j] > 0 ? 1 / sqrt(B.w[j]) : 0; num[B.cols[j]] = -1; }
            { std::vector<int64_t> at(B.cp.begin(), B.cp.end() - 1); for (int64_t i = 0; i < B.m; i++) for (int64_t o = B.rp[i]; o < B.rp[i + 1]; o++) { const int64_t p = at[B.ci[o]]++; B.ri[p] = (int32_t)i; B.cv[p] = B.rv[o]; } }
            double ar; const int it = lsmr(B, g, dx, tol, inner, ar); its += it;
#pragma omp parallel for schedule(static)
            for (int64_t j = 0; j < n; j++) d[j] = 0;
            for (int64_t j = 0; j < B.n; j++) d[B.cols[j]] = dx[j] * B.w[j];
            mul(d, Ad, nullptr);
            std::vector<int64_t> q; for (int64_t i = 0; i < m; i++) if (T[i] || r[i] + eps + 4 * std::max(Ad[i], 0.0) > 0) q.push_back(i);
            double lo = 0, hi = 4, a = 0;
            for (int z = 0; z < 40; z++) { a = (lo + hi) / 2; double s = 0;
#pragma omp parallel for reduction(+ : s) schedule(static)
                for (int64_t i = 0; i < (int64_t)q.size(); i++) { const int64_t w = q[i]; const double y = (T[w] ? r[w] : r[w] + eps) + a * Ad[w]; s += Ad[w] * (T[w] ? om2 * y : std::max(y, 0.0)); }
                if (s > 0) hi = a; else lo = a; }
            if (fabs(a - 1) < 1e-3 * (tol < 1e-9 ? 1 : 0)) a = 1;
#pragma omp parallel for schedule(static)
            for (int64_t j = 0; j < n; j++) x[j] += a * d[j];
            mul(x, r, &b); const double f0 = f1; f1 = F(); small = f1 < 1e-24 * om2 * std::max(1.0, nT / 2e4) || near();
            printf("  %d.%d: %ld active x %ld, %d steps of LSMR to %.0e, length %.4g, f %.3e -> %.3e (%.0fs)\n", outer, k, (long)B.m, (long)B.n, it, tol, a, f0, f1, sec()); fflush(stdout);
            if (small || sec() > most) break;
            const bool last = f0 - f1 < early * f0;
            if (tol < 1e-9 && last) break;
            if (fabs(a - 1) < 0.1 || last) tol = 1e-12;      /* near the minimum: now exactly */
        }
        double sb = 0, sm = 0; int64_t nn = 0; const bool stop = small || sec() > most;
        for (int64_t i = 0; i < m; i++) { mu[i] = T[i] ? om2 * r[i] : std::max(r[i] + eps, 0.0); sb += mu[i] * b[i]; sm += mu[i]; if (!T[i] && mu[i] > sure * eps && !stop) { T[i] = 1; nn++; } }
        printf("%d: f %.3e, mu.b %.2e, sum of mu %.2e; %ld rows tight + %ld; %ld steps of LSMR (%.0fs)\n", outer, f1, sb, sm, (long)nT, (long)nn, its, sec()); fflush(stdout);
        nT += nn;
        if (small) { code = 0; break; }
        if (stop) break;
        if (!nn) { if (early <= 1e-7) { code = 4; break; } early = 1e-7; sure = 1e-3; }       /* none that is clear: now exactly */
        f1 = F();
    }
    double big = 0, off = -1e300; for (int64_t i = 0; i < m; i++) if (T[i]) big = std::max(big, fabs(r[i])); else off = std::max(off, r[i]);
    printf("%s: %ld rows tight, |r| there at most %.1e; the others have slack at least %.6f of %g (%.0fs)\n", code ? "NOT SETTLED" : "settled", (long)nT, big, -off / eps, eps, sec());
    f = fopen(argv[2], "wb"); fwrite(x.data(), 8, n, f); fwrite(mu.data(), 8, m, f); fwrite(T.data(), 1, m, f); fclose(f);
    return code;
}
