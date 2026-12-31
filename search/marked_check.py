"""Independent check of an exact certificate for strips with a third generation (2026-12-27, ROADMAP P.5).

What is read: the set of windows, the table (steps, which states have silent steps, and a rule when to take them), and the integers phi, f, Theta, eta over D.
What is checked here:
  1  the set of windows contains only pairs (x, F(x)) and is closed under the eight symmetries;
  2  every word of a row pair has a run, chosen by the word alone: at every state and for every next two letters the rule names a step, and the table has it; at most four silent steps in a row;
  3  the table has the vertical flip as a symmetry, the rule too, and phi is odd under it (so phi cancels between the two strips that contain a row pair);
  4  f sums to 0 over the eight images of every block (x, y, z); Theta needs nothing (it cancels over the generations of an oscillator);
  4b ties on four columns, if the certificate has them: psi(x on four columns, y on the first three) at one generation against the next needs nothing (it cancels over the generations, as Theta);
     mir(x, y on four columns) is odd under the mirror image (left and right), so it cancels between a strip and its mirror image, which is a strip of one of the eight images;
  5  every step that an oscillator can make satisfies the inequality with some potential: csrc/marked_check.c, on a step graph that it makes from the table and the windows (a block of which
     some image is on no infinite path of the graph is in no oscillator; those steps are left out).
Then every oscillator whose windows (x, F(x)), in all generations, lie in the set has density at most 1/2 + eta / (2 D).
Shares no code with the solver and the exact stage: letters, blocks and symmetries are made here from the cells.

PART: the certificate's table if it is only a part of TABLE (the states that the strips of the set reach): phi is carried over by following both from the start, and is 0 elsewhere.

usage: marked_check.py CERT.exact.npz TABLE.npz SECTOR.npy|all WORK_PREFIX [PART.npz]        env LOG2CAP=25, MAXSW=3000, H0=file (int64 pairs, a hint), STORE=1 (every step is kept, 4 bytes and a bit each, and not looked up again: round 20 in 8 minutes instead of 43),
FOLD=1 (a strip and the same strip upside down are one vertex: half the memory; the weights are tested for it first),
CLOSED=1 (a certificate of search/marked_lean_close.py: every allowed step needs its inequality, no step is kept, 17 bytes a vertex; LIST=PRE writes the vertices with their potentials),
LISTED=PRE [PART_OF='I N'] (one pass over such a list and nothing else: 16 bytes a vertex, in parts if wanted)"""
import os
import resource
import subprocess
import sys
import time

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
T0 = time.time()
say = lambda m: print(f'{m} ({time.time() - T0:.0f}s)', flush=True)   # noqa: E731
CELL = lambda r, c: r + 3 * c   # noqa: E731    bit of row r, column c of a 3 x 3 block


def moved(f):
    """the 512 patterns after the cell (r, c) has gone to f(r, c)"""
    q = np.arange(512)
    return sum(((q >> CELL(r, c)) & 1) << CELL(*f(r, c)) for r in range(3) for c in range(3))


TURN, MIRROR = moved(lambda r, c: (c, 2 - r)), moved(lambda r, c: (r, 2 - c))


def eight():
    out = [np.arange(512)]
    for _ in range(3):
        out.append(TURN[out[-1]])
    return out + [MIRROR[g] for g in out]


D4 = eight()
FLIP = moved(lambda r, c: (2 - r, c))


def possible():
    """ok[x | y << 9]: can y be the next generation on the 3 x 3 block x?  Every cell by itself: c of its neighbours are seen alive, u are not seen."""
    q = np.arange(512)
    ok = np.ones((512, 512), dtype=bool)                    # [x, y]
    for r in range(3):
        for c in range(3):
            near = [(i, j) for i in range(3) for j in range(3) if (i, j) != (r, c) and abs(i - r) <= 1 and abs(j - c) <= 1]
            seen, u = sum((q >> CELL(i, j)) & 1 for i, j in near), 8 - len(near)
            live = (q >> CELL(r, c)) & 1
            can = np.zeros((2, 512), dtype=bool)
            for v in range(u + 1):
                n = seen + v
                next_ = (n == 3) | ((live == 1) & (n == 2))
                can[1] |= next_
                can[0] |= ~next_
            y = (q >> CELL(r, c)) & 1
            ok &= can[:, :][y].T
    return ok.T.ravel()                                     # index x | y << 9


def read_windows(sector):
    ok = possible()
    if sector == 'all':
        return ok
    code = np.load(sector).astype(np.int64)                 # bit (column + 3 row) + 9 t
    x, y = (sum(((code >> (c + 3 * r + 9 * t)) & 1) << CELL(r, c) for r in range(3) for c in range(3)) for t in (0, 1))
    win = np.zeros(1 << 18, dtype=bool)
    win[x | y << 9] = True
    assert ok[win].all(), 'the set has a pair that is not (x, F(x))'
    return win


# a letter: x outer 1, x inner 2, y outer 4, y inner 8, mark outer 16, mark inner 32; upside down the outer and the inner row change places
UPSIDE = np.array([sum(1 << (b ^ 1) for b in range(6) if e >> b & 1) for e in range(64)])
QUIET = (48, 51, 60)


def rule(kind, silent, m1, m2):
    """the step at a state when the next letter has a mark (m1) and the one after it (m2): 0 = read, or a silent letter.  Any rule would do; this is the one of the table's maker."""
    out = np.zeros(len(kind), dtype=np.int64)
    out[silent & (kind == 2)] = 51 if m1 else 60
    if m2 and not m1:
        out[silent & (kind == 3)] = 48
    return out


def carried(phi, part, tab):
    """phi of the table `part` on the table that contains it"""
    to = np.full(len(part), -1, dtype=np.int64)
    to[0], front = 0, np.array([0])
    while len(front):
        t = part[front]
        ok = t >= 0
        u = tab[to[front]][ok]
        assert (u >= 0).all()
        n, i = np.unique(t[ok], return_index=True)
        fresh = to[n] < 0
        to[n[fresh]] = u[i[fresh]]
        front = n[fresh]
    on = np.flatnonzero(to >= 0)
    assert len(np.unique(to[on])) == len(on) and not phi[to < 0].any()
    out = np.zeros(tab.shape, dtype=np.int64)
    out[to[on]] = phi[on]
    return out


def check_runs(tab, silent, kind):
    """2: nodes (state, m1, m2) that a word can lead to, all of them with their step"""
    K, e = len(tab), np.arange(64)
    assert (tab[silent][:, [i for i in range(16, 64) if i not in QUIET]] < 0).all(), 'a state with silent steps reads a mark'
    seen = np.zeros((K, 2, 2), dtype=bool)
    step = np.stack([[rule(kind, silent, a, b) for b in (0, 1)] for a in (0, 1)])       # [m1, m2, state]
    front = [(0, 0, b) for b in (0, 1)]                      # the marks of the column before the first are not used
    front = {(a, b): np.array([s for s, a_, b_ in front if (a_, b_) == (a, b)], dtype=np.int64) for a in (0, 1) for b in (0, 1)}
    quiet_depth, last_quiet = 0, {k: np.zeros(0, dtype=np.int64) for k in front}
    while any(len(v) for v in front.values()):
        new = {k: [] for k in front}
        for (a, b), s in front.items():
            s = s[~seen[s, a, b]]
            seen[s, a, b] = True
            if not len(s):
                continue
            st = step[a, b, s]
            q = st > 0
            t = tab[s[q], st[q]]
            assert (t >= 0).all(), 'the rule names a silent step that the table does not have'
            new[a, b].append(t)
            r = s[~q]
            letters = e[(e >= 16) == bool(a)]
            t = tab[r][:, letters]
            assert (t >= 0).all(), 'a word without a run'
            t = np.unique(t)
            for c in (0, 1):
                new[b, c].append(t)
        front = {k: np.unique(np.concatenate(v)) if v else np.zeros(0, dtype=np.int64) for k, v in new.items()}
    # silent steps in a row: at most four from every state
    for a in (0, 1):
        for b in (0, 1):
            s = np.flatnonzero(seen[:, a, b])
            for n in range(5):
                st = step[a, b, s]
                s = np.unique(tab[s[st > 0], st[st > 0]])
                if not len(s):
                    break
            assert not len(s), 'silent steps without end'
            quiet_depth = max(quiet_depth, n)
    return seen.any(axis=(1, 2)), quiet_depth


def check_flip(tab, silent, kind, phi):
    """3: the state of every word upside down, followed from the start"""
    K = len(tab)
    m = np.full(K, -1, dtype=np.int64)
    m[0] = 0
    front = np.array([0])
    while len(front):
        t, u = tab[front], tab[m[front]][:, UPSIDE]
        assert ((t >= 0) == (u >= 0)).all(), 'the flip is not a symmetry of the table'
        ok = t >= 0
        t, u = t[ok].astype(np.int64), u[ok].astype(np.int64)
        t, i = np.unique(t, return_index=True)
        fresh = m[t] < 0
        m[t[fresh]] = u[i[fresh]]
        front = t[fresh]
    on = np.flatnonzero(m >= 0)
    for i in range(0, len(on), 1 << 17):
        s = on[i:i + (1 << 17)]
        t, u = tab[s], tab[m[s]][:, UPSIDE]
        assert (np.where(t >= 0, m[np.maximum(t, 0)], -1) == u).all(), 'the flip is not a symmetry of the table'
        assert (phi[m[s]][:, UPSIDE] == -phi[s]).all(), 'phi is not odd under the flip'
    assert (m[m[on]] == on).all() and (silent[m[on]] == silent[on]).all() and (kind[m[on]] == kind[on]).all()
    return m


def letters_behind(tab, silent):
    """the last three letters of every state (6 bits each, the newest lowest), from the table's own steps; dead cells before the start.  The marks of the oldest are not used."""
    K, keep = len(tab), 0o7777 | 15 << 12
    inf = np.full(K, -1, dtype=np.int64)
    inf[0] = 0
    e, front = np.arange(64), np.array([0])
    after = lambda s: np.where(silent[s][:, None] & (e >= 16), inf[s][:, None], ((inf[s][:, None] << 6) | e) & keep)   # noqa: E731
    while len(front):
        t, v = tab[front], after(front)
        ok = t >= 0
        n, i = np.unique(t[ok], return_index=True)
        fresh = inf[n] < 0
        inf[n[fresh]] = v[ok][i[fresh]]
        front = n[fresh].astype(np.int64)
    on = np.flatnonzero(inf >= 0)
    for i in range(0, len(on), 1 << 17):
        s = on[i:i + (1 << 17)]
        t = tab[s]
        assert ((inf[np.maximum(t, 0)] == after(s)) | (t < 0)).all(), 'a state does not know its last three letters'
    return np.maximum(inf, 0)


def block_of(code):
    """the certificate's number of a block (letters of the three columns, x in bits 0-2 and y in bits 3-5 of each, 18 bits; then the marks of the three columns, 9 bits) as x | y << 9 | z << 18"""
    x = y = d = 0
    for i in range(3):
        let, mk = (code >> (9 + 6 * (2 - i))) & 63, (code >> (3 * (2 - i))) & 7
        x, y, d = x | (let & 7) << (3 * i), y | (let >> 3) << (3 * i), d | mk << (3 * i)
    return x | y << 9 | (x ^ d) << 18


def weights(win, Z, D, eta, scale):
    """4, and the weight of every block with (x, y) and (y, z) in the set"""
    x, y = np.arange(1 << 18)[win] & 511, np.arange(1 << 18)[win] >> 9
    o = np.argsort(x, kind='stable')
    n = np.bincount(x, minlength=512)
    st = np.cumsum(n) - n
    rep = n[y]
    i = np.repeat(np.arange(len(x)), rep)
    z = y[o[st[y[i]] + np.arange(len(i)) - np.repeat(np.cumsum(rep) - rep, rep)]]
    B = x[i] | y[i] << 9 | z << 18                          # every block of the set
    act = lambda g, b: g[b & 511] | g[(b >> 9) & 511] << 9 | g[b >> 18] << 18   # noqa: E731
    given = np.full(1 << 27, False)
    val = np.zeros(1 << 27, dtype=np.int64)
    c = block_of(Z['codes'].astype(np.int64))
    assert len(np.unique(c)) == len(c)
    F = Z['F'].astype(np.int64) * scale
    given[c], val[c] = True, F
    c = act(FLIP, c)                                        # the certificate names a block or its flip, for both: the same value
    assert (~given[c] | (val[c] == F)).all(), 'f is not invariant under the flip'
    given[c], val[c] = True, F
    if 'more' in Z:                                         # weights of blocks that need none here (search/marked_lean_close.py): all images of a block, the sums are tested below
        c = Z['more'].astype(np.int64)
        assert len(np.unique(c)) == len(c) and win[c & 0x3FFFF].all() and win[c >> 9].all()
        given[c], val[c] = True, val[c] + Z['more_f'].astype(np.int64) * scale        # on top of what the certificate says about them (70074 windows, 2026-12-30: small weights on pruned blocks), 0 where it says nothing
        assert given[act(FLIP, c)].all() and (val[act(FLIP, c)] == val[c]).all(), 'f is not invariant under the flip'
    tot, out = np.zeros(len(B), dtype=np.int64), np.zeros(len(B), dtype=np.int64)
    for g in D4:
        b = act(g, B)
        assert win[b & 0x3FFFF].all() and win[b >> 9].all(), 'the set is not closed under the symmetries'
        tot += np.where(given[b], val[b], 0)
        out += ~given[b]
    assert (tot[out == 0] == 0).all(), 'f does not sum to 0'
    assert (tot[out > 0] % out[out > 0] == 0).all()
    f = np.where(given[B], val[B], np.where(out > 0, -tot // np.maximum(out, 1), 0))        # images that the certificate leaves open: equal shares of the balance
    val[B] = f
    assert (sum(val[act(g, B)] for g in D4) == 0).all(), 'f does not sum to 0'
    theta = np.zeros(1 << 18, dtype=np.int64)               # Theta(x, y): any function; here constant on the classes of the certificate, 0 where it says nothing
    p = Z['pairs'].astype(np.int64)
    for g in D4:
        theta[g[p & 511] | g[p >> 9] << 9] = Z['theta'].astype(np.int64) * scale
    chi = ((B >> CELL(1, 2)) & 1) + ((B >> (9 + CELL(1, 2))) & 1) - 1
    wt = np.zeros(1 << 27, dtype=np.int64)
    wt[B] = scale * (D * chi - eta) + f + theta[B & 0x3FFFF] - theta[B >> 9]
    return wt, len(B), int((~given[B]).sum())


def four_columns(Z, scale):
    """4b: psi by x on the columns 0-3 (bit r + 3 i for row r of column i, 12 bits) | y on the columns 0-2 << 12, mir by x | y << 12 on the columns 0-3"""
    psi, mir = np.zeros(1 << 21, dtype=np.int64), np.zeros(1 << 24, dtype=np.int64)
    for a, at, v in ((psi, Z['psi_at'], Z['psi']), (mir, Z['mir_at'], Z['mir'])):
        assert len(np.unique(at)) == len(at) == len(v)
        a[at] = v.astype(np.int64) * scale
    c = np.arange(1 << 12)
    back = sum((c >> (3 * i) & 7) << (3 * (3 - i)) for i in range(4))
    m = mir.reshape(1 << 12, 1 << 12)
    assert (m[back][:, back] == -m).all(), 'mir is not odd under the mirror image'
    return psi, mir


def same_upside_down(wt, psi, mir):
    """for FOLD=1: the weights of a strip and of the same strip upside down agree, number by number.  A step has the weight of its block, phi of its two pairs, which change places, and the ties"""
    q, top = np.arange(1 << 18), FLIP[np.arange(1 << 18) & 511] | FLIP[np.arange(1 << 18) >> 9] << 9
    for z in range(512):                                     # blocks x | y << 9 | z << 18
        if not (wt[(z << 18) + q] == wt[(int(FLIP[z]) << 18) + top]).all():
            return False
    if psi is None:
        return True
    row = lambda v, n: sum((v >> 3 * i + 2 & 1) << 3 * i | (v >> 3 * i + 1 & 1) << 3 * i + 1 | (v >> 3 * i & 1) << 3 * i + 2 for i in range(n))     # noqa: E731
    a, b = np.arange(1 << 21), np.arange(1 << 24)
    return bool((psi[row(a, 7)] == psi).all() and (mir[row(b, 8)] == mir).all())


def main():
    cert, table, sector, work = sys.argv[1:5]
    Z, T = np.load(cert), np.load(table)
    tab, silent = T['tab'], (T['last'] >> 20 & 1) == 1
    kind = T['kind'] if 'kind' in T.files else np.zeros(len(tab), dtype=np.int8)
    phi, D, eta, scale = Z['PHI'].astype(np.int64), int(Z['D']), int(Z['eta_num']), 840       # 840: every number of images left open divides it
    closed, given = os.environ.get('CLOSED', '0') == '1', os.environ.get('LISTED')
    if closed or given:
        assert 'more' in Z, 'CLOSED=1 and LISTED are for certificates with weights for the blocks that no oscillator has (search/marked_lean_close.py)'
        scale = 1                                            # and then no image is left open: a rest would be found below
    if len(sys.argv) > 5:
        phi = carried(phi, np.load(sys.argv[5])['tab'], tab)
    assert phi.shape == tab.shape and D > 0
    win = read_windows(sector)
    say(f'{int(win.sum())} windows, all of them pairs (x, F(x)); table of {len(tab)} states, {int(silent.sum())} with silent steps; D = {D}, eta = {eta}')
    on, depth = check_runs(tab, silent, kind)
    say(f'every word has a run, chosen by the word alone: {int(on.sum())} states used, at most {depth} silent steps in a row')
    check_flip(tab, silent, kind, phi)
    say('the flip is a symmetry of the table, phi is odd under it')
    inf = letters_behind(tab, silent)
    wt, n, left = weights(win, Z, D, eta, scale)
    say(f'{n} blocks of three generations, closed under the eight symmetries; f sums to 0 over the images of each ({left} that the certificate leaves open take the balance)')
    for f in ('.psi', '.mir'):
        if os.path.exists(work + f):
            os.remove(work + f)
    big, psi, mir = max(int(np.abs(phi).max()) * scale, int(np.abs(wt).max())), None, None
    if 'psi' in Z.files:
        psi, mir = four_columns(Z, scale)
        psi.tofile(work + '.psi'), mir.tofile(work + '.mir')
        big = max(big, int(np.abs(psi).max()), int(np.abs(mir).max()))
        say(f'ties on four columns: psi at {len(Z["psi"])} places, mir at {len(Z["mir"])}, odd under the mirror image')
    assert big < 1 << 48
    fold = os.environ.get('FOLD', '0') == '1'
    if fold:
        assert same_upside_down(wt, psi, mir), 'the weights are not the same upside down: FOLD=0'
        say('every weight is the same upside down: a strip and its image under the flip are one vertex')
    with open(work + '.tab', 'wb') as f:
        np.array([len(tab)], dtype=np.int32).tofile(f)
        tab.astype(np.int32).tofile(f)
    silent.astype(np.uint8).tofile(work + '.sil'), inf.astype(np.int32).tofile(work + '.inf'), win.astype(np.uint8).tofile(work + '.win'), wt.tofile(work + '.wt'), (phi * scale).tofile(work + '.phi')
    exe, src = os.path.join(ROOT, 'bin', 'marked_check'), os.path.join(ROOT, 'csrc', 'marked_check.c')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(['gcc', '-O3', '-march=x86-64-v3', '-fopenmp', '-o', exe, src], check=True)
    call = [exe, work, os.environ.get('LOG2CAP', '25'), os.environ.get('MAXSW', '3000')] + ([os.environ['H0']] if os.environ.get('H0') else [])
    if given:                                                # one pass over a list of vertices with their potentials, or over a part of it: PART_OF='2 8'
        call = [exe, work, 'list', given] + os.environ.get('PART_OF', '0 1').split()
    r = subprocess.run(call, stdout=subprocess.PIPE, text=True,
                       env=dict(os.environ, FOLD=str(int(fold))))
    say(f'{r.stdout.strip()} [{resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * 1024 / 1e9:.1f} GB]')
    if r.returncode:
        raise SystemExit('NOT SHOWN')
    if given and os.environ.get('PART_OF', '0 1') != '0 1':
        return say(f'part {os.environ["PART_OF"]} holds; all parts together: density at most 1/2 + {eta} / {2 * D}')
    say(f'HOLDS (checked in integers, not a Lean proof): every oscillator whose pairs (x, F(x)) on 3 x 3 blocks lie in this set of {int(win.sum())} has density at most 1/2 + {eta} / {2 * D}')


if __name__ == '__main__':
    main()
