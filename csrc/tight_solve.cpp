/* Exact solution of the tight equations of a strip certificate (2026-12-26; replaces the Python elimination of search/strip_g3_exact.py for large systems).

   A x = b with small integer entries; class of an unknown: 0 = h, 1 = phi, 2 = window term.  Elimination without fractions: every row stays integral and is
   divided by its content.  Pivots: h first, then the rest; the column in the fewest live rows, in it the shortest row with an entry +-1 (any entry if there
   is none).  An eliminated column leaves all live rows, so back substitution in reverse order meets only later pivots and free unknowns.  Free unknowns get
   their given floating value rounded to a multiple of 2^-(LOG2Q-4); the pivots follow exactly over 2^LOG2Q, or over a larger power of 2 when a pivot entry
   other than +-1 asks for it.  With ODD (2026-12-28) also over an odd factor times a power of 2: the factor is what the pivots ask for.  The caller checks A x = b again.
   Every number is checked to stay below 2^62.

   input file: int64 m, n, nnz, LOG2Q; int64 ptr[m+1]; int32 col[nnz]; int64 val[nnz]; int64 b[m]; uint8 cls[n]; double x[n]
   output file: int64 LOG2D + (odd - 1) * 256; int64 num[n]  (x = num / (odd 2^LOG2D); odd = 1 without ODD)          usage: tight_solve IN OUT [ODD] */
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <queue>
#include <utility>
#include <vector>
typedef __int128 i128;
typedef std::pair<int32_t, int64_t> Ent;
static const int64_t LIM = (int64_t)1 << 62;
static int64_t chk(i128 x) { if (x > LIM || x < -LIM) { printf("coefficient overflow\n"); exit(3); } return (int64_t)x; }
template <class T> static std::vector<T> rd(FILE *f, size_t n) { std::vector<T> v(n); if (fread(v.data(), sizeof(T), n, f) != n) { printf("short input\n"); exit(2); } return v; }
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    auto t0 = std::chrono::steady_clock::now();
    auto sec = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
    FILE *f = fopen(argv[1], "rb"); if (!f) return 2;
    auto hd = rd<int64_t>(f, 4); const int64_t m = hd[0], n = hd[1], nnz = hd[2]; const int lq = (int)hd[3];
    auto ptr = rd<int64_t>(f, m + 1); auto col = rd<int32_t>(f, nnz); auto val = rd<int64_t>(f, nnz); auto rhs = rd<int64_t>(f, m); auto cls = rd<uint8_t>(f, n); auto xf = rd<double>(f, n);
    fclose(f);
    std::vector<std::vector<Ent>> R(m);
    std::vector<std::vector<int32_t>> CR(n);                      /* rows that ever held the column; checked when used */
    std::vector<int32_t> cnt(n, 0);
    for (int64_t i = 0; i < m; i++) { for (int64_t e = ptr[i]; e < ptr[i + 1]; e++) if (val[e]) { R[i].push_back({col[e], val[e]}); CR[col[e]].push_back((int32_t)i); cnt[col[e]]++; } std::sort(R[i].begin(), R[i].end()); }
    std::vector<uint8_t> done(m, 0);
    typedef std::pair<int64_t, int32_t> HE;                       /* (class, count) packed, column; lazy */
    std::priority_queue<HE, std::vector<HE>, std::greater<HE>> heap;
    auto pack = [&](int32_t c) { return ((int64_t)(cls[c] ? 1 : 0) << 40) | cnt[c]; };
    for (int64_t c = 0; c < n; c++) if (cnt[c]) heap.push({pack((int32_t)c), (int32_t)c});
    auto find = [&](const std::vector<Ent> &r, int32_t c) -> int64_t { auto it = std::lower_bound(r.begin(), r.end(), Ent(c, INT64_MIN)); return it != r.end() && it->first == c ? it->second : 0; };
    std::vector<std::pair<int32_t, int32_t>> piv;                 /* (row, column) */
    std::vector<Ent> tmp; size_t maxlen = 0; int64_t big = 0, other = 0, npiv[3] = {0, 0, 0}, fill = nnz;
    double tl = 0;
    while (!heap.empty()) {
        auto [k, c] = heap.top(); heap.pop();
        if (cnt[c] == 0 || k != pack(c)) continue;                /* outdated: a newer entry is in the heap */
        auto &cr = CR[c];
        int32_t best = -1; size_t bl = 0; bool bu = false; size_t w = 0;
        std::sort(cr.begin(), cr.end()); cr.erase(std::unique(cr.begin(), cr.end()), cr.end());
        for (int32_t r : cr) {
            if (done[r]) continue;
            int64_t v = find(R[r], c); if (!v) continue;
            cr[w++] = r; bool u = v == 1 || v == -1;
            if (best < 0 || (u && !bu) || (u == bu && R[r].size() < bl)) { best = r; bl = R[r].size(); bu = u; }
        }
        cr.resize(w);
        if (best < 0) { cnt[c] = 0; continue; }
        const std::vector<Ent> P = R[best]; const int64_t p = find(P, c);
        if (!bu) other++;
        done[best] = 1; piv.push_back({best, c}); npiv[cls[c]]++;
        for (auto &e : P) { cnt[e.first]--; if (e.first != c && cnt[e.first]) heap.push({pack(e.first), e.first}); }
        std::vector<int32_t> live(cr.begin(), cr.end());
        for (int32_t r : live) {
            if (r == best) continue;
            auto &Q = R[r]; const int64_t q = find(Q, c); if (!q) continue;
            int64_t g = std::gcd(p < 0 ? -p : p, q < 0 ? -q : q); int64_t a = p / g, b = q / g; if (a < 0) { a = -a; b = -b; }
            tmp.clear(); size_t i = 0, j = 0; int64_t cont = 0;
            while (i < Q.size() || j < P.size()) {
                int32_t ci = i < Q.size() ? Q[i].first : INT32_MAX, cj = j < P.size() ? P[j].first : INT32_MAX, cc = std::min(ci, cj);
                i128 v = 0; if (ci == cc) v += (i128)a * Q[i++].second; if (cj == cc) v -= (i128)b * P[j++].second;
                if (v != 0) {
                    int64_t x = chk(v); tmp.push_back({cc, x}); cont = std::gcd(cont, x < 0 ? -x : x);
                    if (ci != cc) { cnt[cc]++; CR[cc].push_back(r); heap.push({pack(cc), cc}); }
                } else if (ci == cc && cc != c) { cnt[cc]--; if (cnt[cc]) heap.push({pack(cc), cc}); }
                else if (ci == cc) cnt[cc]--;
            }
            i128 b2 = (i128)a * rhs[r] - (i128)b * rhs[best];
            if (tmp.empty()) { if (b2 != 0) { printf("INCONSISTENT: the tight rows have no common solution (row %d, right-hand side %lld)\n", r, (long long)b2); return 1; } rhs[r] = 0; done[r] = 1; }
            else {
                int64_t rr = chk(b2);
                if (cont > 1 && rr % cont == 0) { for (auto &e : tmp) e.second /= cont; rr /= cont; }
                rhs[r] = rr;
            }
            fill += (int64_t)tmp.size() - (int64_t)Q.size();
            Q.assign(tmp.begin(), tmp.end()); maxlen = std::max(maxlen, Q.size());
            for (auto &e : Q) big = std::max(big, e.second < 0 ? -e.second : e.second);
        }
        if (sec() - tl > 20) { tl = sec(); printf("  %zu pivots (h %lld, phi %lld, f %lld), %.1f M entries, longest row %zu, largest entry %lld (%.0fs)\n", piv.size(), (long long)npiv[0], (long long)npiv[1], (long long)npiv[2], fill / 1e6, maxlen, (long long)big, tl); fflush(stdout); }
    }
    for (int64_t i = 0; i < m; i++) if (!done[i] && !R[i].empty()) { printf("a row was left over\n"); return 3; }
    printf("rank %zu of %lld equations, %lld unknowns (h %lld, phi %lld, f %lld pivots); longest row %zu, largest entry %lld, %lld pivots other than +-1 (%.0fs)\n", piv.size(), (long long)m, (long long)n,
           (long long)npiv[0], (long long)npiv[1], (long long)npiv[2], maxlen, (long long)big, (long long)other, sec());
    std::vector<uint8_t> isp(n, 0); for (auto &q : piv) isp[q.second] = 1;
    int64_t odd = 1; const int64_t most = argc > 3 ? atoll(argv[3]) : 1;   /* the largest odd factor allowed */
    for (int ex = 0; lq + ex <= 44;) {
        std::vector<int64_t> X(n, 0); bool ok = true; int64_t need = 1;
        for (int64_t c = 0; c < n; c++) if (!isp[c]) X[c] = chk((i128)llround(ldexp(xf[c], lq - 4)) * ((int64_t)1 << (ex + 4)) * odd);
        const i128 D = ((i128)1 << (lq + ex)) * odd;
        for (size_t t = piv.size(); t-- && ok;) {
            i128 acc = (i128)rhs[piv[t].first] * D; int64_t p = 0;
            for (auto &e : R[piv[t].first]) if (e.first == piv[t].second) p = e.second; else acc -= (i128)e.second * X[e.first];
            if (acc % p != 0) { ok = false; int64_t q = p < 0 ? -p : p; need = q / std::gcd(q, (int64_t)((acc < 0 ? -acc : acc) % q)); } else X[piv[t].second] = chk(acc / p);
        }
        if (!ok) {
            while (need % 2 == 0) need /= 2;
            if (need == 1) ex += 2; else if (need <= most / odd) odd *= need; else { printf("an odd factor %lld is needed beside %lld, at most %lld is allowed\n", (long long)need, (long long)odd, (long long)most); break; }
            continue;
        }
        const double DD = ldexp((double)odd, lq + ex);
        double ch = 0; for (int64_t c = 0; c < n; c++) ch = std::max(ch, fabs((double)X[c] / DD - xf[c]));
        printf("solved over %lld * 2^%d; largest change %.2e (%.0fs)\n", (long long)odd, lq + ex, ch, sec());
        f = fopen(argv[2], "wb"); int64_t l = lq + ex + (odd - 1) * 256;
        if (!f || fwrite(&l, 8, 1, f) != 1 || fwrite(X.data(), 8, n, f) != (size_t)n || fclose(f)) return 2;
        return 0;
    }
    printf("the solution needs other denominators than powers of 2\n");
    return 1;
}
