"""search/strip_coarsen.py: merging states keeps the language of the automaton, the balance of the multipliers and the feasibility of the potentials."""
import os
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "search"), str(ROOT / "src")]


@pytest.fixture(scope="module")
def lp(tmp_path_factory):
    """The 69 classes with D_4 and three letters of memory in every state, its edges, and the table without the letters."""
    d = tmp_path_factory.mktemp("lp")
    env = dict(BASE_CLASSES=str(ROOT / "hpc/units/data/S69_classes.json"), SKEL_CLASSES=str(ROOT / "hpc/units/data/S69_classes.json"), FORBID="4",
               EXT_CACHE_DIR=str(d), LOG2CAP="22", OMP_NUM_THREADS="1")
    old = {k: os.environ.get(k) for k in env}
    os.environ.update(env)
    import strip_implicit_lp as L
    from strip_mirror import with_letters
    W = L.read_classes(env["BASE_CLASSES"])
    T0 = np.asarray(L.skeleton(W, 1))
    out = with_letters(T0, 3)
    T = np.asarray(out[0] if isinstance(out, tuple) else out).astype(np.int64)
    ed = L.edges(W, T, str(d / "fine"))
    yield d, L, W, T0, T, ed
    for k, v in old.items():
        os.environ.pop(k) if v is None else os.environ.update({k: v})


def _same_language(A, B, n=400, length=40, seed=0):
    g = np.random.default_rng(seed)
    a = b = np.zeros(n, dtype=np.int64)
    alive = 0
    for _ in range(length):
        ok = A[a] >= 0                                                # half of the walks follow A's own letters, the others random ones
        w = np.where(np.arange(n) % 2 == 0, np.argmax(ok * g.random(ok.shape), axis=1), g.integers(0, 16, n))
        a2, b2 = A[a, w], B[b, w]
        assert ((a2 < 0) == (b2 < 0)).all()
        alive += int((a2 >= 0).sum())
        a, b = np.maximum(a2, 0), np.maximum(b2, 0)
    return alive


def test_merging_without_a_dual_undoes_the_letters(lp):
    import strip_coarsen as SC
    _, _, _, T0, T, _ = lp
    X = T
    for _ in range(6):
        f = SC.families(X)
        lab = np.where(np.bincount(f)[f] > 1, len(X) + f, np.arange(len(X)))
        X, order, new = SC.merge(X, lab)
        assert (T.shape[1] == X.shape[1]) and new[0] == 0
    assert len(X) < len(T) and len(X) <= len(T0) + 1
    assert _same_language(T, X) > 1000


def test_the_carried_point(lp, monkeypatch):
    import strip_coarsen as SC
    import strip_sym as SY
    from gol_density import strips as S
    from strip_marked import iso
    d, L, W, _, T, ed = lp
    K, g = len(T), np.random.default_rng(1)
    # a circulation: the random walk that takes every row of a vertex with the same probability
    deg = ed["deg"].astype(np.int64)
    src = np.repeat(np.arange(len(deg)), deg)
    pi = np.full(len(deg), 1 / len(deg))
    for _ in range(4000):
        pi = (pi + np.bincount(ed["dst"], pi[src] / deg[src], len(deg))) / 2
    mu = pi[src] / deg[src]
    # potentials with the symmetries of the LP (even under the swap, odd under the flip), different within families; h random
    ss, sv = iso(T, T, SC.GS), iso(T, T, SC.GF)
    P = g.normal(size=(K, 16))
    P = P + P[ss][:, SC.GS]
    P = P - P[sv][:, SC.GF]
    M = np.zeros((K, 16))
    TOP, BOT = S._topbot()
    TB = np.array([SY.flip_pair(int(x)) for x in BOT])
    q = ed["key"].astype(np.int64)
    k, r = (q >> 25) & 0x1FFFFFF, q & 0x1FFFFFF
    np.add.at(M, (k[src], np.asarray(TOP)[ed["c"]]), mu), np.add.at(M, (r[src], TB[ed["c"]]), mu)
    h = g.normal(size=len(deg))
    np.savez(d / "t.npz", tab=T, old=np.arange(K))
    np.savez(d / "c.npz", phi=P, pmass=M, h=h, key=ed["key"], f=np.zeros(len(W)), W=W, eta=0.0)
    np.savez(d / "k.npz", mu=mu, iterations=1, omega=1.0, kkt=0.0, primal=0.0, dual=0.0)
    monkeypatch.setenv("CARRY", " ".join(str(d / x) for x in ("fine", "k.npz", "new", "nc.npz", "nk.npz")))
    monkeypatch.setattr(sys, "argv", ["x", str(d / "t.npz"), str(d / "c.npz"), str(d / "n.npz"), "0.5", "2"])
    SC.main()
    n, c, m = np.load(d / "n.npz"), np.load(d / "nc.npz"), np.load(d / "nk.npz")["mu"].astype(np.float64)
    T2, new = n["tab"].astype(np.int64), n["fine"].astype(np.int64)
    assert 1 < len(T2) < K and new[0] == 0
    ok = T >= 0
    assert ((T2[new] >= 0) == ok).all() and (T2[new][ok] == new[T[ok]]).all()              # the quotient map is one of automata: same language
    e2 = L.edges(W, T2, str(d / "new"))
    s2 = np.repeat(np.arange(len(e2["deg"])), e2["deg"].astype(np.int64))
    out, inn = np.bincount(s2, m, len(e2["deg"])), np.bincount(e2["dst"], m, len(e2["deg"]))
    assert abs(m.sum() - mu.sum()) < 1e-5 and np.abs(out - inn).max() < 1e-6              # nothing lost, still a circulation
    # rows: h[dst] - h[src] + phi + phi; with the merged phi used on both tables, merging does not raise the worst one
    kk, rr = (e2["key"].astype(np.int64) >> 25) & 0x1FFFFFF, e2["key"].astype(np.int64) & 0x1FFFFFF
    p2 = c["phi"].astype(np.float64)
    assert np.allclose(p2, p2[iso(T2, T2, SC.GS)][:, SC.GS], atol=1e-5) and np.allclose(p2, -p2[iso(T2, T2, SC.GF)][:, SC.GF], atol=1e-5)
    coarse = c["h"][e2["dst"]] - c["h"][s2] + p2[kk[s2], np.asarray(TOP)[e2["c"]]] + p2[rr[s2], TB[e2["c"]]]
    fine = h[ed["dst"]] - h[src] + p2[new[k[src]], np.asarray(TOP)[ed["c"]]] + p2[new[r[src]], TB[ed["c"]]]
    assert coarse.max() <= fine.max() + 1e-5
