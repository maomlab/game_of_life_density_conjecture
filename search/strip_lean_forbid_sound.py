"""Lean soundness of a skeleton with forbidden-factor pruning (2026-12-19; [CA] I.1, search/strip_forbid.py).

The pruning factor D_w rejects a row-pair word with a factor of width w that has no admissible row above
(F_up) or below (F_down).  Built in the split form (FORBID_SPLIT=1: D_w^up x D_w^down, each minimized), every
state of the certificate's skeleton (cascade x D_w^up x D_w^down [x words]) maps to a state of D_w^up for the
word and to a state of D_w^up for its vertical flip (F_down is F_up read on flipped letters).  That is the
StripRegular.ProdCert form, so the soundness of the whole skeleton follows from the soundness of D_w^up,
which is one StripRegular.SimCert against the constant automaton: the configuration's own row above is the
witness, joint states (D_w^up state, count, last two 3-row columns).

emit(p, certname, sk, inner, fp, up, dn, W_, outdir) writes Strip{p}FData.lean, Strip{p}FBlk*.lean and
Strip{p}FSound.lean, whose theorem {p}F_sound : Sound {certname}T.vlist {certname}T.step is the `halive`
hypothesis of the coupled density theorem.  `sk` is the certificate skeleton (numbered by skeleton_table
already), `inner` its part without words (sk itself when WORDS is unset), `fp` the product up x dn inside
`inner`, `up`, `dn` the two factors."""
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import strips as S  # noqa: E402
from strip_lean_export2 import Table  # noqa: E402


def jkey(k, n, p, c, kb):
    return (((k * 4 + n) * 64 + p) * 64 + c) * 2 ** 24 + kb


def flipN(g):
    return (g // 2) % 2 + 2 * (g % 2) + 4 * ((g // 8) % 2) + 8 * ((g // 4) % 2)


def emit(p, certname, sk, inner, fp, up, dn, W_, outdir, block=2048, per_file=8, log=print):
    t0 = time.time()
    q = p + 'F'
    K = sk.K
    # the down factor read as the up factor on flipped letters: a map from dn's states to up's
    dmap = {0: 0}
    stack = [(0, 0)]
    while stack:
        kd, ku = stack.pop()
        for g in range(16):
            kd2, ku2 = dn.step(kd, g), up.step(ku, flipN(g))
            assert dn.dead(kd2) == up.dead(ku2), 'F_down is not F_up on flipped letters'
            if dn.dead(kd2):
                continue
            if kd2 in dmap:
                assert dmap[kd2] == ku2, 'down state maps to two up states'
                continue
            dmap[kd2] = ku2
            stack.append((kd2, ku2))
    tU = S.skeleton_table(up)              # numbering: up's own (start 0); dead entries -1
    KU = up.K
    ud = up.index[S.DEAD] if S.DEAD in up.index else None
    # product component maps
    u, dmp = [], []
    for k in range(K):
        st = sk.states[k]
        if st == S.DEAD:
            assert ud is not None
            u.append(ud)
            dmp.append(ud)
            continue
        if sk is not inner:
            st = inner.states[st[0]]
        kf = st[-1]                         # inner = cascade x fp: the last component
        ku, kd = fp.states[kf]
        u.append(int(ku))
        dmp.append(int(dmap[kd]))
    assert u[0] == 0 and dmp[0] == 0
    # the simulation certificate of D_w^up against the constant automaton
    trip = {}
    for code in map(int, W_):
        a, b, c = S.window_letters(code)
        trip.setdefault((a, b), set()).add(c)
    def simulate(tA, tB):
        """Joint states of the automaton tA (bottom pair of the band) against tB (its top pair; None: never rejects)."""
        start = (0, 0, 0, 0, 0)
        num, order, succ, i = {start: 0}, [start], [], 0
        A, B = tA.tolist(), None if tB is None else tB.tolist()
        TOPS, BOTS = [S.top(e) for e in range(64)], [S.bot(e) for e in range(64)]
        while i < len(order):
            k, n, pp, c, kb = order[i]
            i += 1
            cands = sorted(trip.get((pp, c), ())) if n >= 2 else range(64)
            lst = []
            for e in cands:
                kb2 = 0 if B is None else B[kb][TOPS[e]]
                if kb2 < 0:
                    continue
                k2 = A[k][BOTS[e]]
                assert k2 >= 0, 'the automaton rejects a word with rows above'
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
        return order, off, E
    # (2026-12-25) chosen words that die only after 2 or 3 rows (search/strip_table_split_words.py): `up` has layers = n, and is checked
    # against the n-row extension automaton of the window set, that against the (n - 1)-row one, and so on down to nothing
    # (2026-12-26) or against given automata (`below`): the check adds a row itself, so words that die after n rows need n - 1 of them
    layers = getattr(up, 'below', None) or [np.asarray(S.skeleton_table(S.extension_skeleton(W_, d, 'up'))) for d in range(1, getattr(up, 'layers', 0) + 1)]
    order, off, E = simulate(np.asarray(tU), layers[-1] if layers else None)
    under = [(d + 1, t, *simulate(t, layers[d - 1] if d else None)) for d, t in enumerate(layers)]
    for d, t, o_, _, e_ in under:
        log(f'{q}: automaton {d} below, {len(t)} states; simulation {len(o_)} joint states, {len(e_)} edges ({time.time() - t0:.0f}s)')
    nj = len(order)
    log(f'{q}: D_w^up {KU} states; simulation {nj} joint states, {len(E)} edges; product check {K} states '
        f'({time.time() - t0:.0f}s)')
    tables = [Table(f'{q}U', [int(tU[k, g]) + 1 for k in range(KU) for g in range(16)]),
              Table(f'{q}SKey', [jkey(*s) for s in order]), Table(f'{q}SOff', off), Table(f'{q}SE', E),
              Table(f'{q}PU', u), Table(f'{q}PD', dmp)]
    for d, t, o_, f_, e_ in under:
        tables += [Table(f'{q}X{d}', [int(x) + 1 for x in t.reshape(-1)]), Table(f'{q}Y{d}Key', [jkey(*s_) for s_ in o_]),
                   Table(f'{q}Y{d}Off', f_), Table(f'{q}Y{d}E', e_)]
    T = {t.name: t for t in tables}
    def sim(name, stepA, below, count, tb):
        stepB = f'{q}X{below}s' if below else '(fun _ _ => some 0)'
        return f'''def {name} : SimCert where
  stepA := {stepA}
  stepB := {stepB}
  vlist := {certname}T.vlist
  nj := {count}
  key := fun i => {T[f"{tb}Key"].get("i")}
  succ := fun i =>
    let o := {T[f"{tb}Off"].get("i")}
    (List.range ({T[f"{tb}Off"].get("i + 1")} - o)).map fun t =>
      let e := {T[f"{tb}E"].get("o + t")}
      (e % 64, e / 64)'''
    defs = []
    for d, *_ in under:
        defs.append(f'def {q}X{d}s : ℕ → ℕ → Option ℕ := fun k g => '
                    f'match {T[f"{q}X{d}"].get("k * 16 + g")} with | 0 => none | n + 1 => some n')
    for d, _, o_, _, _ in under:
        defs.append(sim(f'{q}Y{d}im', f'{q}X{d}s', d - 1, len(o_), f'{q}Y{d}'))
    defs += [f'def {q}Us : ℕ → ℕ → Option ℕ := fun k g => '
            f'match {T[f"{q}U"].get("k * 16 + g")} with | 0 => none | n + 1 => some n',
            sim(f'{q}Sim', f'{q}Us', len(under), nj, f'{q}S'),
            f'''def {q}Prod : ProdCert where
  step := {certname}T.step
  stepU := {q}Us
  K := {K}
  u := fun k => {T[f"{q}PU"].get("k")}
  dn := fun k => {T[f"{q}PD"].get("k")}''']
    under_start = ''.join(f'\ntheorem {q}Y{d}im_start : {q}Y{d}im.startOK = true := by decide +kernel\n' for d, *_ in under)
    head = f'''/-!
# Soundness of the pruned skeleton of `{certname}` (generated by `search/strip_lean_forbid_sound.py`, do not edit)

The forbidden-factor automaton `D_w^up` ({KU} states), its simulation certificate against the constant
automaton ({nj} joint states: the configuration's row above is the witness) and the product check of the
certificate's skeleton ({K} states) against `D_w^up` on the word and on its vertical flip.
'''
    src = f'''import GolDensity.Strip{certname}
import GolDensity.StripAlive

{head}-/

namespace StripRegular

{chr(10).join(t.lean_defs() for t in tables)}

noncomputable section

{(chr(10) + chr(10)).join(defs)}

end

theorem {q}Sim_start : {q}Sim.startOK = true := by decide +kernel
{under_start}

set_option maxHeartbeats 0 in
theorem {q}_flip : FlipSym {certname}T.vlist = true := by decide +kernel

theorem {q}Prod_start : 0 < {q}Prod.K ∧ {q}Prod.u 0 = 0 ∧ {q}Prod.dn 0 = 0 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel⟩

end StripRegular
'''
    open(os.path.join(outdir, f'Strip{q}Data.lean'), 'w').write(src)
    jobs = [(f'{q}Sim.jOK', nj, 'S'), (f'{q}Prod.rowOK', K, 'P')] + [(f'{q}Y{d}im.jOK', len(o_), f'Y{d}') for d, _, o_, _, _ in under]
    thms, chains = [], []
    for pred, cnt, lab in jobs:
        nb = -(-cnt // block)
        chain = [f'  have h0 : TabCert2.UpTo {pred} 0 := TabCert2.upTo_zero _']
        for b in range(nb):
            lo, ln = b * block, min(block, cnt - b * block)
            thms.append(f'''set_option maxHeartbeats 0 in
theorem {q}_{lab}_blk{b} : (List.range' {lo} {ln}).all {pred} = true := by decide +kernel''')
            chain.append(f'  have h{lo + ln} : TabCert2.UpTo {pred} {lo + ln} := TabCert2.upTo_block h{lo} {q}_{lab}_blk{b}')
        chain.append(f'  exact h{cnt}')
        chains.append((lab, cnt, pred, chain))
    files = -(-len(thms) // per_file)
    for fi in range(files):
        open(os.path.join(outdir, f'Strip{q}Blk{fi}.lean'), 'w').write(f'''import GolDensity.Strip{q}Data

{head}Block checks {fi * per_file} to {min(len(thms), (fi + 1) * per_file) - 1}.
-/

namespace StripRegular

{chr(10).join(thms[fi * per_file:(fi + 1) * per_file])}

end StripRegular
''')
    imports = '\n'.join(f'import GolDensity.Strip{q}Blk{fi}' for fi in range(files))
    upto = [f'''theorem {q}_{lab}_upTo : TabCert2.UpTo {pred} {cnt} := by
{chr(10).join(chain)}''' for lab, cnt, pred, chain in chains]
    below_sound, under_sound = '(sound_const _)', ''
    for d, *_ in under:
        under_sound += f'''theorem {q}X{d}_sound : Sound {certname}T.vlist {q}X{d}s :=
  {q}Y{d}im.sound {below_sound} {q}Y{d}im_start {q}_Y{d}_upTo

'''
        below_sound = f'{q}X{d}_sound'
    open(os.path.join(outdir, f'Strip{q}Sound.lean'), 'w').write(f'''{imports}

{head}The block checks combined: `{q}_sound` says that the pruned skeleton of `{certname}` never rejects the
row-pair word of a configuration whose windows lie in the window set.
-/

namespace StripRegular

{(chr(10) + chr(10)).join(upto)}

{under_sound}theorem {q}U_sound : Sound {certname}T.vlist {q}Us :=
  {q}Sim.sound {below_sound} {q}Sim_start {q}_S_upTo

theorem {q}_sound : Sound {certname}T.vlist {certname}T.step :=
  {q}Prod.sound_of_upTo {q}U_sound {q}_flip {q}Prod_start {q}_P_upTo

end StripRegular
''')
    log(f'Strip{q}Data: {len(src) / 1e6:.1f} MB; {len(thms)} blocks in {files} files ({time.time() - t0:.0f}s)')
    return [f'Strip{q}Data'] + [f'Strip{q}Blk{fi}' for fi in range(files)] + [f'Strip{q}Sound']
