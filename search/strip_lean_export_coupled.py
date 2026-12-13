"""Export an exact COUPLED strip certificate (search/strip_coupled_exact.py) as a Lean data module for
StripRegular.TabCert2C (GolDensity/StripCoupledCert.lean; ROADMAP B.10, 2026-12-13).

The certificate: integer phi on (skeleton state, row-pair letter) and coupling functions g_rot, g_flip on
the window codes, over a common denominator D, with target eta.  The Lean form (StripRegular.EdgesW):
vertex potentials h1, h2 on the invariant R (the vertices reachable from the start, enumerated from the
window lists and the skeleton as StripRegular.TabCert2C.edges_of_vert does), computed here by
Bellman-Ford with the coupled edge weights

    next (a, b, k, kk) --d--> (b, d, k', kk'):  phi(kk, bot d) - phi(k, top d) + eta - D chi(b) - cpl(a, b, d),
    cpl(a, b, d) = g_rot(R w) - g_rot(w) + g_flip(F w) - g_flip(w)   (w the window (a, b, d)),

and C read off the terminal condition.  The Lean side recomputes R w and F w from the letters (`mv3 sR`,
`mv3 sF`); this script checks first that they agree with pairwin.rot90_table and the flip table.

Tables (GolDensity/NatTable.lean, chunked): vlist offsets and entries, phi (only depth 0, K = 1, for now:
the skeleton is the constant one, Sound by `sound_const`), vertex keys, h2, successor lists, and three
dense tables over the 2^18 letter triples a * 4096 + b * 64 + d: cpl, G_R, G_F.

usage: python3 search/strip_lean_export_coupled.py NAME CERT.npz ETA OUTDIR/ [BLOCK]"""
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
from strip_lean_export2 import Table, vkey  # noqa: E402


def lmap(s, u, v):
    p, a, b = s
    x, y = (v, u) if p else (u, v)
    return (-x if a else x), (-y if b else y)


def wbit(a, b, c, u, v, t):
    d = a if u == -1 else (b if u == 0 else c)
    return (d >> ((v + 1) + 3 * t)) & 1


def mv3(s, w):
    a, b, c = w
    out = []
    for u in (-1, 0, 1):
        L = 0
        for t in (0, 1):
            for v in (-1, 0, 1):
                U, V = lmap(s, u, v)
                L |= wbit(a, b, c, U, V, t) << ((v + 1) + 3 * t)
        out.append(L)
    return tuple(out)


SR, SF = (True, False, True), (False, True, False)
ALL_S = [(p, a, b) for p in (False, True) for a in (False, True) for b in (False, True)]


def main(name, cert_path, eta_t, out, block=512):
    t0 = time.time()
    z = np.load(cert_path, allow_pickle=True)
    XD, D = z['XD'].astype(object), int(z['D'])
    depth = int(z['depth'])
    names = [str(x) for x in z['names']]
    assert names == ['rot', 'flip'], names
    assert depth == 0, 'only depth 0 (the constant skeleton) for now'
    classes = [int(c) for c in z['classes']]
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(classes), adm)
    assert np.array_equal(W, z['W']), 'window set differs from the certificate'
    keys_phi = [int(k) for k in z['keys_phi']]
    nphi = len(keys_phi)
    assert len(XD) == nphi + 2 * len(W), (len(XD), nphi, len(W))
    phi = defaultdict(int)
    for i, kk in enumerate(keys_phi):
        phi[(kk // 16, kk % 16)] = int(XD[i])
    assert all(kk // 16 == 0 for kk in keys_phi)
    g = {}
    for ti, nm in enumerate(names):
        gt = np.zeros(pairwin.NCODES, dtype=object)
        gt[W] = XD[nphi + ti * len(W): nphi + (ti + 1) * len(W)]
        g[nm] = gt
    eta = eta_t * D
    assert eta.denominator == 1, 'eta * D not an integer'
    eta = int(eta)
    # letters of the windows; Lean's moved windows against pairwin's tables
    trip_of = {int(w): S.window_letters(int(w)) for w in W}
    code_of = {v: k for k, v in trip_of.items()}
    rot, flip = pairwin.rot90_table(), S.symmetry_tables(['flip'])[0]
    for w, tr in trip_of.items():
        assert mv3(SR, tr) == S.window_letters(int(rot[w])), ('rot', w)
        assert mv3(SF, tr) == S.window_letters(int(flip[w])), ('flip', w)
        for s in ALL_S:
            assert mv3(s, tr) in code_of, ('closure', w, s)
    print(f'{len(W)} windows: the Lean letter maps agree with rot90 and flip; the set is closed ({time.time() - t0:.0f}s)', flush=True)
    cpl = {}
    for w, tr in trip_of.items():
        cpl[tr] = int(g['rot'][int(rot[w])] - g['rot'][w] + g['flip'][int(flip[w])] - g['flip'][w])
    trip = defaultdict(list)
    for (a, b, d) in sorted(trip_of.values()):
        trip[(a, b)].append(d)
    top, bot = S.top, S.bot
    chi = S.chi_of_letter
    # the invariant (constant skeleton: k = kk = 0)
    R1 = sorted({(d0, 0, 0) for d0 in range(64)})
    nodes, edges = {}, []                 # node key -> index; edges (src, dst, weight)

    def node(key):
        if key not in nodes:
            nodes[key] = len(nodes)
        return nodes[key]
    h1 = {}
    for (d0, k, kk) in R1:
        h1[(d0, k, kk)] = phi[(0, bot(d0))] - phi[(0, top(d0))]
    firsts_of = defaultdict(set)
    for (a, b) in trip:
        firsts_of[a].add(b)
    todo = []
    first_edges = []                      # (d0, d1, node, weight from h1)
    for (d0, k, kk) in R1:
        for d1 in sorted(firsts_of.get(d0, ())):
            key = (False, d0, d1, 0, 0)
            new = key not in nodes
            j = node(key)
            first_edges.append((d0, d1, j, phi[(0, bot(d1))] - phi[(0, top(d1))]))
            if new:
                todo.append(key)
    while todo:
        key = todo.pop()
        f, a, b, k, kk = key
        for d in trip.get((a, b), ()):
            nk = (True, b, d, 0, 0)
            new = nk not in nodes
            wgt = phi[(0, bot(d))] - phi[(0, top(d))] + eta - D * chi(b) - cpl[(a, b, d)]
            edges.append((nodes[key], node(nk), wgt))
            if new:
                todo.append(nk)
    n = len(nodes)
    print(f'invariant: {n} vertices, {len(edges)} next edges, {len(first_edges)} first edges ({time.time() - t0:.0f}s)', flush=True)
    INF = None
    dist = [INF] * n
    for (d0, d1, j, w) in first_edges:
        v = h1[(d0, 0, 0)] + w
        if dist[j] is None or v < dist[j]:
            dist[j] = v
    src = np.array([e[0] for e in edges]); dst = np.array([e[1] for e in edges])
    wts = [e[2] for e in edges]
    assert max(abs(x) for x in wts) < 2 ** 62 and max(abs(x) for x in dist if x is not None) < 2 ** 62
    d_ = np.array([x if x is not None else 2 ** 62 for x in dist], dtype=np.int64)
    W_ = np.array(wts, dtype=np.int64)
    for sweep in range(n + 2):
        cand = d_[src] + W_
        old = d_.copy()
        np.minimum.at(d_, dst, cand)
        if np.array_equal(old, d_):
            break
    else:
        raise SystemExit('Bellman-Ford did not converge: a negative cycle (the certificate fails)')
    assert (d_ < 2 ** 61).all()
    h2 = {key: int(d_[i]) for key, i in nodes.items()}
    C = max(0, max(-h2[key] for key in nodes if key[0]))
    print(f'Bellman-Ford: {sweep} sweeps; C = {C}/{D} = {C / D:.4f}; eta = {eta}/{D} ({time.time() - t0:.0f}s)', flush=True)
    # independent re-check of every condition in integers
    for (d0, d1, j, w) in first_edges:
        assert h2[(False, d0, d1, 0, 0)] <= h1[(d0, 0, 0)] + w
    inv = {i: key for key, i in nodes.items()}
    for (s_, t_, w) in edges:
        assert h2[inv[t_]] <= h2[inv[s_]] + w
    for key in nodes:
        if key[0]:
            assert -C <= h2[key]
    print('integer check of start, first, next, term: PASS', flush=True)
    keys = sorted(nodes, key=lambda v: vkey(*v))
    num = {v: i for i, v in enumerate(keys)}
    nv = len(keys)
    off, E = [0], []
    for (f, a, b, k, kk) in keys:
        for d in trip.get((a, b), ()):
            E.append(d + 64 * num[(True, b, d, 0, 0)])
        off.append(len(E))
    firsts = []
    for (d0, k, kk) in R1:
        lst = []
        for d1 in range(64):
            if not trip.get((d0, d1)):
                continue
            lst.append((d1, num[(False, d0, d1, 0, 0)]))
        firsts.append(lst)
    vl = [trip.get((a, b), []) for a in range(64) for b in range(64)]
    voff, ve = [0], []
    for lst in vl:
        ve.extend(lst)
        voff.append(len(ve))
    p = name
    dense = lambda f: [f(i // 4096, i // 64 % 64, i % 64) for i in range(1 << 18)]  # noqa: E731
    GR = {tr: int(g['rot'][c]) for c, tr in trip_of.items()}
    GF = {tr: int(g['flip'][c]) for c, tr in trip_of.items()}
    T_voff = Table(f'{p}VOff', voff)
    T_ve = Table(f'{p}VE', ve)
    T_key = Table(f'{p}Key', [vkey(*v) for v in keys], W=61)
    T_hv = Table(f'{p}Hv', [h2[v] for v in keys], signed=True)
    T_off = Table(f'{p}Off', off)
    T_e = Table(f'{p}E', E)
    T_cpl = Table(f'{p}Cpl', dense(lambda a, b, d: cpl.get((a, b, d), 0)), signed=True)
    T_gr = Table(f'{p}GR', dense(lambda a, b, d: GR.get((a, b, d), 0)), signed=True)
    T_gf = Table(f'{p}GF', dense(lambda a, b, d: GF.get((a, b, d), 0)), signed=True)
    tables = [T_voff, T_ve, T_key, T_hv, T_off, T_e, T_cpl, T_gr, T_gf]
    cmax = max(cpl.values())
    phiL = [phi[(0, gg)] for gg in range(16)]
    Bphi = max(abs(x) for x in phiL)
    first_lit = ',\n    '.join('[' + ', '.join(f'({d}, {j})' for d, j in lst) + ']' for lst in firsts)
    h1_lit = ', '.join(str(h1[v]) for v in R1)
    R1_lit = ', '.join(f'({d0}, {k}, {kk})' for (d0, k, kk) in R1)
    mod = f'Strip{p}'
    ncls = len(classes)
    head = f'''/-!
# Exported coupled strip certificate `{p}` (B.10; generated by `search/strip_lean_export_coupled.py`, do not edit)

{ncls} window classes ({len(W)} windows), constant skeleton (depth 0), coupling by the quarter turn and
the column flip; exact potentials over `D = {D}`: slack η = {eta}/{D} = {Fraction(eta, D)}, level
C = {C}/{D}.  {nv} numbered product vertices, {len(E)} edges.
'''
    src_ = f'''import GolDensity.StripCoupledCert
import GolDensity.NatTable

{head}This module holds the data and the start checks; the vertex checks are in blocks
(`{mod}Blk*`), the window checks and the density bound in `{mod}Edges`.
-/

namespace StripRegular

{chr(10).join(t.lean_defs() for t in tables)}

set_option maxRecDepth 100000 in
def {p}First : List (List (ℕ × ℕ)) := [
    {first_lit}]

def {p}H1 : List ℤ := [{h1_lit}]

def {p}R1 : List (ℕ × ℕ × ℕ) := [{R1_lit}]

def {p}Phi : List ℤ := [{', '.join(str(x) for x in phiL)}]

def {p}T : TabCert2C where
  D := {D}
  step := fun _ _ => some 0
  phi := fun _ g => {p}Phi.getD g 0
  psi := fun _ => 0
  eta := {eta}
  C := {C}
  vlist := fun a b =>
    let o := {T_voff.get('a * 64 + b')}
    (List.range ({T_voff.get('a * 64 + b + 1')} - o)).map fun t => {T_ve.get('o + t')}
  h1 := fun d0 _ _ => ({p}H1.zip {p}R1).foldr (fun e acc => if e.2.1 = d0 then e.1 else acc) 0
  R1 := {p}R1
  nv := {nv}
  key := fun i => {T_key.get('i')}
  hv := fun i => {T_hv.get('i')}
  succ := fun i =>
    let o := {T_off.get('i')}
    (List.range ({T_off.get('i + 1')} - o)).map fun t =>
      let e := {T_e.get('o + t')}
      (e % 64, e / 64)
  first := fun n => {p}First.getD n []
  cpl := fun a b d => {T_cpl.get('a * 4096 + b * 64 + d')}

/-- The coupling functions (`G true`: the quarter turn, `G false`: the flip), in units of `1/D`. -/
def {p}G : Bool → ℕ × ℕ × ℕ → ℤ := fun t w =>
  if w.1 < 64 ∧ w.2.1 < 64 ∧ w.2.2 < 64 then
    (if t then {T_gr.get('w.1 * 4096 + w.2.1 * 64 + w.2.2')} else {T_gf.get('w.1 * 4096 + w.2.1 * 64 + w.2.2')})
  else 0

set_option maxHeartbeats 0 in
theorem {p}_start : {p}T.checkStart = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_first : {p}T.checkFirst = true := by decide +kernel

end StripRegular
'''
    outdir = os.path.dirname(out) or '.'
    open(os.path.join(outdir, f'{mod}.lean'), 'w').write(src_)
    # Each check is its own declaration: the kernel's caches are freed between declarations, and one
    # closure row costs ~1.5 GB (2026-12-13: eight rows in one theorem peaked at 48 GB).
    nb = -(-nv // block)
    vfiles = []
    per = 6
    for f0 in range(0, nb, per):
        thms = []
        for b in range(f0, min(nb, f0 + per)):
            thms.append(f'''set_option maxHeartbeats 0 in
theorem {p}_blk{b} : (List.range' {b * block} {min(block, nv - b * block)}).all {p}T.vertOK = true := by decide +kernel''')
        fn = f'{mod}BlkV{f0 // per}'
        vfiles.append(fn)
        open(os.path.join(outdir, f'{fn}.lean'), 'w').write(f'''import GolDensity.{mod}

{head}Vertex checks {f0}..{min(nb, f0 + per) - 1} (blocks of {block} vertices).
-/

namespace StripRegular

{chr(10).join(thms)}

end StripRegular
''')
    wfiles = []
    for f0 in range(0, 64, 16):
        rows = []
        for a0 in range(f0, f0 + 16):
            rows.append(f'''set_option maxHeartbeats 0 in
theorem {p}_cpl{a0} : {p}T.cplRow {p}G {a0} = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_cls{a0} : closedGenRow {p}T.vlist {a0} = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_cmax{a0} : {p}T.cplMaxRow {cmax} {a0} = true := by decide +kernel''')
        fn = f'{mod}BlkW{f0 // 16}'
        wfiles.append(fn)
        open(os.path.join(outdir, f'{fn}.lean'), 'w').write(f'''import GolDensity.{mod}

{head}Window checks for the first letters {f0}..{f0 + 15}: coupling terms, closure under the generators,
the coupling maximum.
-/

namespace StripRegular

{chr(10).join(rows)}

end StripRegular
''')
    chain = [f'  have h0 : TabCert2.UpTo {p}T.vertOK 0 := TabCert2.upTo_zero _']
    for b in range(nb):
        hi = min(nv, (b + 1) * block)
        chain.append(f'  have h{hi} : TabCert2.UpTo {p}T.vertOK {hi} := '
                     f'TabCert2.upTo_block h{b * block} {p}_blk{b}')
    rows64 = lambda nm: ', '.join(f'{p}_{nm}{a0}' for a0 in range(64))  # noqa: E731
    imports = '\n'.join(f'import GolDensity.{fn}' for fn in vfiles + wfiles)
    open(os.path.join(outdir, f'{mod}Edges.lean'), 'w').write(f'''{imports}

{head}The checks combined, and the density bound.
-/

namespace StripRegular

theorem {p}_upTo : TabCert2.UpTo {p}T.vertOK {p}T.nv := by
{chr(10).join(chain)}
  exact h{nv}

theorem {p}_edges : EdgesW {p}T.cert :=
  TabCert2C.edges_of_vert {p}T (by decide) {p}_start {p}_first {p}_upTo

theorem {p}_cplOK : {p}T.cplOK {p}G = true :=
  all_range_of_forall _ 64 fun a ha => by
    interval_cases a
    exacts [{rows64('cpl')}]

theorem {p}_closed : closedGen {p}T.vlist = true :=
  all_range_of_forall _ 64 fun a ha => by
    interval_cases a
    exacts [{rows64('cls')}]

theorem {p}_cmax : {p}T.cplMaxOK {cmax} = true :=
  all_range_of_forall _ 64 fun a ha => by
    interval_cases a
    exacts [{rows64('cmax')}]

theorem {p}_phi_le : ∀ k g, |(({p}T.phi k g : ℤ) : ℝ)| ≤ {Bphi} := by
  intro _ g
  have h : ∀ z ∈ {p}Phi, |z| ≤ {Bphi} := by decide
  show |(({p}Phi.getD g 0 : ℤ) : ℝ)| ≤ {Bphi}
  rcases Nat.lt_or_ge g {p}Phi.length with hg | hg
  · rw [List.getD_eq_getElem _ _ hg]
    exact_mod_cast h _ (List.getElem_mem hg)
  · rw [List.getD_eq_default _ _ hg]; norm_num

/-- **The density bound of `{p}`**: every configuration whose windows all lie in the window lists of
`{p}T` has phase-averaged density eventually at most `1/2 + η/2 = {Fraction(1, 2) + Fraction(eta, 2 * D)}`. -/
theorem {p}_density (x : Config) (hx : WinOK {p}T.vlist x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + (({p}T.eta : ℤ) : ℝ) / (2 * {p}T.D) + ε :=
  TabCert2C.density {p}T (by decide) {p}_edges (sound_const _) {p}G {p}_cplOK {p}_closed {cmax} {p}_cmax
    {Bphi} {p}_phi_le (fun _ => by show |((0 : ℤ) : ℝ)| ≤ {Bphi}; norm_num) x hx

end StripRegular
''')
    print('modules: ' + ' '.join([mod] + vfiles + wfiles + [mod + 'Edges']), flush=True)
    print(f'{mod}: {len(src_) / 1e6:.1f} MB data, {nb} vertex blocks; cmax {cmax}, |phi| <= {Bphi} ({time.time() - t0:.0f}s)', flush=True)


if __name__ == '__main__':
    a = sys.argv[1:]
    main(a[0], a[1], Fraction(a[2]), a[3], *(int(x) for x in a[4:5]))
