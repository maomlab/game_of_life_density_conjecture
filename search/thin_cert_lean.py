"""Stage 3 prototype: Lean data and checks for a coupled thin certificate (ThinCoupled interface).

Reads logs/thincoupled/cert3x{k}.npz (thin_cert_export.py: gH on actual horizontal keys, hV on
actual vertical keys, units 1/D) and the solver solution (for the rotation orbit values Z), and
  1. re-implements GolDensity/ThinCoupled/Defs.lean (code3, two, pack, keyL/R/T/B, rho, midSum,
     the inequality of ThinCoupledOK with cn = cD, cd = D) and checks every allowed word exactly;
  2. writes Lean: binary search trees (KT) for hH, hV, zq split by key prefix into data modules,
     the successor masks of the allowed set, dispatch functions, and one check module per bottom
     row r0 (decide +kernel over the nested pruned quantifiers).
usage: python3 thin_cert_lean.py K SOLUTION.npy [NH=256] [NV=256]   (run from search/)"""
import os
import sys
import numpy as np
from p2_wide_thin import setup, words, square_orbit, square_rot_inv, pack
from p2_family_core import tables

ROOT = '../GolDensity/ThinCoupled'


def code3(a, b, c):
    return a % 8 + b % 8 * 8 + c % 8 * 64 + a // 8 % 8 * 512 + b // 8 % 8 * 4096 + c // 8 % 8 * 32768


def rows_of(s):
    a = s % 8 + (s // 512 % 8) * 8
    b = s // 8 % 8 + (s // 4096 % 8) * 8
    c = s // 64 % 8 + (s // 32768 % 8) * 8
    return a, b, c


def rho(s):
    out = 0
    for t in (0, 1):
        for j in range(3):
            for i in range(3):
                out |= ((s >> (t * 9 + 3 * j + i)) & 1) << (t * 9 + 3 * (2 - i) + j)
    return out


def two(r, o):
    nb = lambda b: (r >> b) & 1
    return nb(o) + 2 * nb(o + 1) + 4 * nb(3 + o) + 8 * nb(4 + o)


def lean_int(v):
    v = int(v)
    return f"(Int.ofNat {v})" if v >= 0 else f"(Int.negSucc {-v - 1})"


def tree(keys, vals, fmt):
    """Balanced KT literal over sorted keys."""
    if len(keys) == 0:
        return ".nil"
    m = len(keys) // 2
    return f"(.node {int(keys[m])} {fmt(vals[m])}\n {tree(keys[:m], vals[:m], fmt)}\n {tree(keys[m + 1:], vals[m + 1:], fmt)})"


def main():
    k, sol = int(sys.argv[1]), sys.argv[2]
    NH = int(os.environ.get('NH', '251')); NV = int(os.environ.get('NV', '251'))   # primes: even groups
    d = np.load(f'logs/thincoupled/cert3x{k}.npz')
    D, cD = int(d['D']), int(d['cD'])
    hk, gH, vk, hV = d['hkeys'], d['gH'], d['vkeys'], d['hV']
    # rotation orbit values on code3 codes (units 1/D), from the same rounding as thin_cert_export
    Q = D // (12 if k % 2 == 0 else 6)
    ix = np.load(sol.replace('.npy', '_index.npz'))
    oH, oV, orbs = ix['oH'][:, 0], ix['oV'][:, 0], ix['orbs'][:, 0]
    xs = np.load(sol)
    Z = np.round(xs[1 + len(oH) + len(oV):] * Q).astype(np.int64) * (D // Q)
    _, ok, adm = tables()
    ok2 = ok.copy(); ok2[np.load('logs/p2_allowed_A2_extra.npy')] = True
    allowed = adm & ok2                                      # indexed by code3 (row_codes layout)
    A = np.flatnonzero(allowed)
    zcodes = np.unique(np.r_[A, [rho(int(s)) for s in A]])
    rp = np.array([[r for r in rows_of(int(s))] for s in zcodes], dtype=np.int64)   # row-packed rows
    oc = square_orbit(rp, 3)[:, 0]
    pos = np.searchsorted(orbs, oc)
    zval = np.where((pos < len(orbs)) & (orbs[np.minimum(pos, len(orbs) - 1)] == oc), Z[np.minimum(pos, len(orbs) - 1)], 0)
    zq = dict(zip(zcodes.tolist(), zval.tolist()))
    # 1. exact check of the interface inequality on every allowed word
    T3 = setup(3, 'A2')
    x, N = words(T3, 3, k, reps_only=False)
    x = x.astype(np.int64)
    pc = np.array([bin(v).count('1') for v in range(64)])
    mid = pc[x[:, k // 2 - 1]] + pc[x[:, k // 2]] if k % 2 == 0 else 2 * pc[x[:, k // 2]]
    twoA = np.array([[two(r, o) for r in range(64)] for o in (0, 1)])
    KL = sum(twoA[0][x[:, j]] << (4 * j) for j in range(k))
    KR = sum(twoA[1][x[:, j]] << (4 * j) for j in range(k))
    KB = sum(x[:, j] << (6 * j) for j in range(k - 1))
    KT = sum(x[:, j + 1] << (6 * j) for j in range(k - 1))
    look = lambda keys, vals, q: vals[np.searchsorted(keys, q)]
    for keys, q in ((hk, KL), (hk, KR), (vk, KB), (vk, KT)):
        assert (keys[np.searchsorted(keys, q)] == q).all()
    rhoA = {s: rho(s) for s in zq}
    Fz = np.zeros(N, dtype=np.int64)
    for j in range(k - 2):
        s = code3(x[:, j], x[:, j + 1], x[:, j + 2])
        assert allowed[s].all()
        u, inv = np.unique(s, return_inverse=True)
        Fz += np.array([zq[int(c)] - zq[rhoA[int(c)]] for c in u])[inv]
    delta = look(hk, gH, KR) - look(hk, gH, KL) + look(vk, hV, KT) - look(vk, hV, KB) + Fz
    lhs = [int(m) * D * D + 12 * D * int(dl) for m, dl in zip(mid[:3], delta[:3])]
    worst = (mid * (D // 12) + delta - cD).max()           # same inequality divided by 12 D
    print(f"3x{k}: {N} allowed words; interface inequality holds on all: {worst <= 0} (max slack {worst}); "
          f"c = {cD}/{D} = {cD / D:.9f}", flush=True)
    assert worst <= 0
    # 2. Lean data
    os.makedirs(f'{ROOT}/Proto{k}', exist_ok=True)
    mods = []
    for name, keys, vals, nmod in (('H', hk, gH, NH), ('V', vk, hV, NV)):
        grp = keys % nmod
        for g in range(nmod):
            sel = np.flatnonzero(grp == g)
            body = tree(keys[sel], vals[sel], lean_int)
            with open(f'{ROOT}/Proto{k}/{name}{g}.lean', 'w') as f:
                f.write(f"import GolDensity.ThinCoupled.KT\n\nset_option maxRecDepth 100000\n\nnamespace ThinCoupled.Proto{k}\n\n"
                        f"/-- {name} table, keys with key % {nmod} = {g}: {len(sel)} entries. -/\n"
                        f"noncomputable def {name}{g} : KT :=\n{body}\n\nend ThinCoupled.Proto{k}\n")
            mods.append(f'{name}{g}')
    zk = np.array(sorted(zq)); zv = np.array([zq[s] for s in zk])
    with open(f'{ROOT}/Proto{k}/Z.lean', 'w') as f:
        f.write(f"import GolDensity.ThinCoupled.KT\n\nset_option maxRecDepth 100000\n\nnamespace ThinCoupled.Proto{k}\n\n/-- zq: {len(zk)} window codes. -/\n"
                f"noncomputable def Zt : KT :=\n{tree(zk, zv, lean_int)}\n\nend ThinCoupled.Proto{k}\n")
    # successor masks of the allowed set: key a * 64 + b -> 64-bit mask of allowed c
    # (kept as Python ints: numpy would turn masks >= 2^63 into floats and drop low bits)
    mk, mv = [], []
    for a in range(64):
        for b in range(64):
            m = sum(1 << c for c in range(64) if allowed[code3(a, b, c)])
            if m:
                mk.append(a * 64 + b); mv.append(m)
    with open(f'{ROOT}/Proto{k}/Mask.lean', 'w') as f:
        f.write(f"import GolDensity.ThinCoupled.KT\n\nset_option maxRecDepth 100000\n\nnamespace ThinCoupled.Proto{k}\n\n/-- successor masks: {len(mk)} pairs. -/\n"
                f"noncomputable def Mt : KT :=\n{tree(np.array(mk), mv, lean_int)}\n\nend ThinCoupled.Proto{k}\n")
    imports = "\n".join(f"import GolDensity.ThinCoupled.Proto{k}.{m}" for m in mods + ['Z', 'Mask'])
    ht = lambda name, nmod: tree(np.arange(nmod), [f'{name}{g}' for g in range(nmod)], lambda s: s)
    with open(f'{ROOT}/Proto{k}/Tables.lean', 'w') as f:
        f.write(f"""import GolDensity.ThinCoupled.Defs
{imports}

/-! Dispatch for the 3x{k} prototype certificate (generated by search/thin_cert_lean.py). -/

namespace ThinCoupled.Proto{k}

noncomputable def HT : KTT := {ht('H', NH)}
noncomputable def VT : KTT := {ht('V', NV)}

noncomputable def hH (q : ℕ) : ℤ := (HT.findT (q % {NH})).find q
noncomputable def hV (q : ℕ) : ℤ := (VT.findT (q % {NV})).find q
noncomputable def zq (q : ℕ) : ℤ := Zt.find q

/-- The allowed windows (A2), read through the successor masks. -/
noncomputable def allowed (s : ℕ) : Bool :=
  Nat.testBit (Int.toNat (Mt.find ((s % 8 + s / 512 % 8 * 8) * 64 + (s / 8 % 8 + s / 4096 % 8 * 8))))
    (s / 64 % 8 + s / 32768 % 8 * 8)

def D : ℕ := {D}
def cn : ℕ := {cD}

end ThinCoupled.Proto{k}
""")
    print(f"wrote {len(mods)} table modules, Z ({len(zk)}), Mask ({len(mk)} pairs) and Tables.lean", flush=True)


if __name__ == '__main__':
    main()
