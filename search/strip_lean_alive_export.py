"""Export the soundness data of the extension skeleton of a strip certificate as Lean modules ((L3),
2026-12-05): the upward extension automata of depths 1..DEPTH, the layered simulation certificates
(StripRegular.SimCert: depth d against depth d - 1, joint states (k, n, p, c, kb)), and the product
check (StripRegular.ProdCert: the certificate skeleton against up x down).  The skeleton is rebuilt
exactly as in search/strip_lean_export2.py (same calls, same numbering), and the window lists are those
of the certificate module Strip{CERT}.lean (`{CERT}T.vlist`).
Writes OUTDIR/Strip{NAME}Data.lean, Strip{NAME}Blk*.lean and Strip{NAME}Sound.lean (the soundness of
the skeleton and, with Strip{CERT}Edges, the density theorem).
usage: python3 search/strip_lean_alive_export.py NAME CERT DEPTH OUTDIR/ [BLOCK] [PER_FILE]"""
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import strips as S  # noqa: E402
from strip_lean_export2 import Table  # noqa: E402


def jkey(k, n, p, c, kb):
    return (((k * 4 + n) * 64 + p) * 64 + c) * 2 ** 24 + kb


def main(name, certname, depth, outdir, block=2048, per_file=8):
    t0 = time.time()
    W_ = S.window_set('classes:' + os.environ.get('STRIP_CLASSES', os.path.join(os.path.dirname(__file__), '..', 'hpc/units/data/support_A2D_3x10.json')))
    up_top = S.extension_skeleton(W_, depth, 'up')
    down = S.extension_skeleton(W_, depth, 'down')
    sk_ud = S.product_skeleton(up_top, down)
    sk = S.with_words_env(sk_ud)                    # (2026-12-11) a word factor never rejects: ProdCert maps it away
    tab = S.skeleton_table(sk)                      # numbering as in strip_lean_export2.py
    K = sk.K
    trip = {}
    for code in map(int, W_):
        l, m, r = S.window_letters(code)
        trip.setdefault((l, m), set()).add(r)
    ups = {}
    for d in range(1, depth + 1):
        A = S.extension_skeleton(W_, d, 'up')
        ups[d] = (A, S.skeleton_table(A))
    print(f'product {K} states; up automata ' + ', '.join(f'd{d}: {ups[d][0].K}' for d in ups) +
          f' ({time.time() - t0:.0f}s)', flush=True)
    ups_tab_top = ups[depth][1]
    # product component maps
    u, dn = [], []
    for k in range(K):
        st = sk.states[k]
        if st == S.DEAD or not isinstance(st, tuple):     # the reject state: map to the up reject state
            ud = up_top.index[S.DEAD]
            assert all(int(ups_tab_top[ud, g]) < 0 for g in range(16))
            u.append(ud); dn.append(ud)
            continue
        if sk is not sk_ud:                          # (k_ud, word state): the up x down component
            st = sk_ud.states[st[0]]
        ku, kd = st
        u.append(int(ku))
        dn.append(int(up_top.index[down.states[kd]]))
    assert u[0] == 0 and dn[0] == 0
    p = name
    tables, sims = [], []
    for d in range(1, depth + 1):
        A, tA = ups[d]
        tables.append(Table(f'{p}U{d}', [int(tA[k, g]) + 1 for k in range(A.K) for g in range(16)]))
    for d in range(1, depth + 1):
        A, tA = ups[d]
        tB = ups[d - 1][1] if d > 1 else None
        start = (0, 0, 0, 0, 0)
        num = {start: 0}
        order = [start]
        succ = []
        i = 0
        while i < len(order):
            k, n, pp, c, kb = order[i]
            i += 1
            cands = sorted(trip.get((pp, c), ())) if n >= 2 else range(64)
            lst = []
            for e in cands:
                kb2 = int(tB[kb, S.top(e)]) if tB is not None else 0
                if kb2 < 0:
                    continue
                k2 = int(tA[k, S.bot(e)])
                assert k2 >= 0, ('depth', d, 'A rejects a witnessed letter')
                s2 = (k2, min(n + 1, 2), c, e, kb2)
                if s2 not in num:
                    num[s2] = len(order)
                    order.append(s2)
                lst.append(e + 64 * num[s2])
            succ.append(lst)
        off, E = [0], []
        for lst in succ:
            E.extend(lst)
            off.append(len(E))
        keys = [jkey(*s) for s in order]
        tables += [Table(f'{p}S{d}Key', keys), Table(f'{p}S{d}Off', off), Table(f'{p}S{d}E', E)]
        sims.append((d, len(order), len(E)))
        print(f'simulation depth {d}: {len(order)} joint states, {len(E)} edges ({time.time() - t0:.0f}s)', flush=True)
    tables += [Table(f'{p}PU', u), Table(f'{p}PD', dn)]
    T = {t.name: t for t in tables}
    defs = []
    for d in range(1, depth + 1):
        defs.append(f'def {p}U{d}s : ℕ → ℕ → Option ℕ := fun k g => '
                    f'match {T[f"{p}U{d}"].get("k * 16 + g")} with | 0 => none | n + 1 => some n')
    for d, nj, ne in sims:
        stepB = f'{p}U{d - 1}s' if d > 1 else '(fun _ _ => some 0)'
        defs.append(f'''def {p}Sim{d} : SimCert where
  stepA := {p}U{d}s
  stepB := {stepB}
  vlist := {certname}T.vlist
  nj := {nj}
  key := fun i => {T[f"{p}S{d}Key"].get("i")}
  succ := fun i =>
    let o := {T[f"{p}S{d}Off"].get("i")}
    (List.range ({T[f"{p}S{d}Off"].get("i + 1")} - o)).map fun t =>
      let e := {T[f"{p}S{d}E"].get("o + t")}
      (e % 64, e / 64)''')
    defs.append(f'''def {p}Prod : ProdCert where
  step := {certname}T.step
  stepU := {p}U{depth}s
  K := {K}
  u := fun k => {T[f"{p}PU"].get("k")}
  dn := fun k => {T[f"{p}PD"].get("k")}''')
    starts = '\n\n'.join(f'theorem {p}Sim{d}_start : {p}Sim{d}.startOK = true := by decide +kernel' for d, _, _ in sims)
    head = f'''/-!
# Soundness data of the extension skeleton of `{certname}` ((L3); generated by
`search/strip_lean_alive_export.py`, do not edit)

Upward extension automata of depths 1..{depth} on the 69 window classes, layered simulation
certificates ({", ".join(f"depth {d}: {nj} joint states" for d, nj, _ in sims)}) and the product check
({K} states).
'''
    src = f'''import GolDensity.Strip{certname}
import GolDensity.StripAlive

{head}-/

namespace StripRegular

{chr(10).join(t.lean_defs() for t in tables)}

-- (2026-12-11) a section, so that the definitions which use a `noncomputable` certificate
-- (search/strip_lean_export3.py) are marked `noncomputable` too; the rest still compile
noncomputable section

{(chr(10) + chr(10)).join(defs)}

end

{starts}

set_option maxHeartbeats 0 in
theorem {p}_flip : FlipSym {certname}T.vlist = true := by decide +kernel

theorem {p}Prod_start : 0 < {p}Prod.K ∧ {p}Prod.u 0 = 0 ∧ {p}Prod.dn 0 = 0 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel⟩

end StripRegular
'''
    open(os.path.join(outdir, f'Strip{p}Data.lean'), 'w').write(src)
    # blocks: (predicate, count, label)
    jobs = [(f'{p}Sim{d}.jOK', nj, f'S{d}') for d, nj, _ in sims] + [(f'{p}Prod.rowOK', K, 'P')]
    thms, chains = [], []
    for pred, cnt, lab in jobs:
        nb = -(-cnt // block)
        chain = [f'  have h0 : TabCert2.UpTo {pred} 0 := TabCert2.upTo_zero _']
        for b in range(nb):
            lo, ln = b * block, min(block, cnt - b * block)
            thms.append(f'''set_option maxHeartbeats 0 in
theorem {p}_{lab}_blk{b} : (List.range' {lo} {ln}).all {pred} = true := by decide +kernel''')
            chain.append(f'  have h{lo + ln} : TabCert2.UpTo {pred} {lo + ln} := TabCert2.upTo_block h{lo} {p}_{lab}_blk{b}')
        chain.append(f'  exact h{cnt}')
        chains.append((pred, cnt, lab, chain))
    files = -(-len(thms) // per_file)
    for fi in range(files):
        open(os.path.join(outdir, f'Strip{p}Blk{fi}.lean'), 'w').write(f'''import GolDensity.Strip{p}Data

{head}Block checks {fi * per_file} to {min(len(thms), (fi + 1) * per_file) - 1}.
-/

namespace StripRegular

{chr(10).join(thms[fi * per_file:(fi + 1) * per_file])}

end StripRegular
''')
    imports = '\n'.join(f'import GolDensity.Strip{p}Blk{fi}' for fi in range(files))
    upto = []
    for pred, cnt, lab, chain in chains:
        upto.append(f'''theorem {p}_{lab}_upTo : TabCert2.UpTo {pred} {cnt} := by
{chr(10).join(chain)}''')
    sound = [f'theorem {p}U0_sound : Sound {certname}T.vlist (fun _ _ => some 0) := sound_const _']
    for d, nj, _ in sims:
        prev = f'{p}U{d - 1}_sound' if d > 1 else f'{p}U0_sound'
        sound.append(f'theorem {p}U{d}_sound : Sound {certname}T.vlist {p}U{d}s :=\n'
                     f'  {p}Sim{d}.sound {prev} {p}Sim{d}_start {p}_S{d}_upTo')
    sound.append(f'theorem {p}_sound : Sound {certname}T.vlist {certname}T.step :=\n'
                 f'  {p}Prod.sound_of_upTo {p}U{depth}_sound {p}_flip {p}Prod_start {p}_P_upTo')
    open(os.path.join(outdir, f'Strip{p}Sound.lean'), 'w').write(f'''{imports}

{head}The block checks combined: `{p}_sound` says that the skeleton of `{certname}` never rejects the
row-pair word of a configuration whose windows lie in the window set.
-/

namespace StripRegular

{(chr(10) + chr(10)).join(upto)}

{(chr(10) + chr(10)).join(sound)}

end StripRegular
''')
    print(f'Strip{p}Data: {len(src) / 1e6:.1f} MB; {len(thms)} blocks in {files} files ({time.time() - t0:.0f}s)', flush=True)


if __name__ == '__main__':
    a = sys.argv[1:]
    main(a[0], a[1], int(a[2]), a[3], *(int(x) for x in a[4:6]))
