"""Every oscillator with a time defect (a cell where F(F(x)) != x) on every small torus: is one of density 1/2 among them, and what does a defect cost?  (2026-12-28, ROADMAP A.1)

All lattices Z^2 / <(a, 0), (s, b)> with NMIN <= a b <= NMAX <= 32 cells, one of every class under the eight symmetries of the square, each by the complete enumeration of csrc/cycles.c with DEFECTS=1.
One text file a lattice in OUT; those that are there are not run again.  Memory: 5 bytes for each of the 2^N configurations, 21 GB a lattice at 32 cells.

usage: cycle_defects.py OUT NMIN NMAX        env JOBS (lattices at a time; as many as MEM_GB, 150, holds, at most the cores)"""
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG             # noqa: E402

SYM = [(p, 0, 0, q) for p in (1, -1) for q in (1, -1)] + [(0, p, q, 0) for p in (1, -1) for q in (1, -1)]


def normal(u, v):
    """the form (a, b, s) of the lattice spanned by u and v: rows (a, 0), (s, b), 0 <= s < a"""
    (x, y), (z, w) = u, v
    while y:                                                 # Euclid on the second coordinates
        q = w // y
        x, y, z, w = z - q * x, w - q * y, x, y
    if w < 0:
        z, w = -z, -w
    return abs(x), w, z % abs(x)


def lattices(n):
    """one lattice of every class with n cells; the widest with rows of at most 8 cells if there is one (csrc/cycles.c has a table for those)"""
    seen, out = set(), []
    for a in range(1, n + 1):
        if n % a:
            continue
        for s in range(a):
            if (a, n // a, s) in seen:
                continue
            orb = {normal((p * a, r * a), (p * s + q * (n // a), r * s + t * (n // a))) for p, q, r, t in SYM}
            seen |= orb
            out.append(max(orb, key=lambda t: (t[0] <= 8, t[0] if t[0] <= 8 else -t[0], -t[2])))
    return out


def run(out, a, b, s):
    f = f'{out}/{a * b:02d}_{a}_{b}_{s}.txt'
    if not os.path.exists(f):
        with open(f + '.tmp', 'w') as o:
            subprocess.run([MG.binary('cycles'), str(a), str(b), str(s)], stdout=o, env={**os.environ, 'DEFECTS': '1'}, check=True)
        os.replace(f + '.tmp', f)
    return open(f).read()


def main():
    out, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    assert 1 <= lo <= hi <= 32
    os.makedirs(out, exist_ok=True)
    MG.binary('cycles')
    n_lat = n_def = n_half = n_over = 0
    best, cores = (-1e9, ''), len(os.sched_getaffinity(0))
    for n in range(lo, hi + 1):
        L = lattices(n)
        jobs = int(os.environ.get('JOBS', '0')) or max(1, min(cores, int(float(os.environ.get('MEM_GB', '150')) * 1e9 / (6 * 2 ** n + 1e8))))
        with ThreadPoolExecutor(jobs) as pool:
            texts = list(pool.map(lambda t: run(out, *t), L))
        for t in texts:
            m = re.search(r'^DEFECTS .*cycles_with_defects=(\d+) of_density_half=(\d+)(?: best_ratio=\S+=(\S+))?.*$', t, re.M)
            n_lat, n_def, n_half, n_over = n_lat + 1, n_def + int(m.group(1)), n_half + int(m.group(2)), n_over + t.count('COUNTEREXAMPLE')
            if m.group(3) and float(m.group(3)) > best[0]:
                best = float(m.group(3)), m.group(0)
            for ln in t.splitlines():
                if ln.startswith(('HALFDEF', 'COUNTEREXAMPLE')):
                    print(ln, flush=True)
        print(f'{n} cells: {len(L)} lattices; so far {n_lat} lattices, {n_def} cycles with defects, {n_half} of density 1/2, {n_over} cycles above 1/2; largest (2 density - 1) / defects {best[0]:.6f}', flush=True)
    print(best[1])


if __name__ == '__main__':
    main()
