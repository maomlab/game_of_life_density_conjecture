"""The coupled thin-window LP.

For a window ``width`` columns wide and ``k`` rows tall, a *certificate* consists of

* a number c (the density bound),
* a horizontal potential h_H on (width-1)-column keys (the left and right parts of a word),
* a vertical potential h_V on (k-1)-row keys (the top and bottom parts of a word),
* optionally a rotation term z on width x width squares,

such that for every word w of the sector

    val(w) - c + h_H(right(w)) - h_H(left(w)) + h_V(top(w)) - h_V(bottom(w)) + F_z(w) <= 0,

where val(w) is the density of the middle row(s) and F_z(w) is the sum over the width x width
sub-squares s of w of z[orbit(s)] - z[orbit(rot^-1 s)].

Summed over a large box of a period-2 configuration all of whose windows lie in the sector, the
potentials telescope, and the rotation term cancels after averaging over the four rotations of the
configuration (the sector must be closed under the rotation).  So c is an upper bound for the
density of such configurations (Lean: ``ThinCoupled.thinCoupled_sound``).

The LP minimizes c.  Its dual variables are a probability measure on words whose marginals are
invariant under horizontal and vertical shifts (and whose square marginal is rotation invariant): a
*pseudo-measure*.  The LP value is the largest density of a pseudo-measure.

Symmetry reduction: one row per orbit of the shape group; h_H is odd under the mirror and h_V odd
under the up-down flip, both even under the other generators (:func:`words.canon_keys`).
"""
from __future__ import annotations

from dataclasses import dataclass, field

import numpy as np
import scipy.sparse as sp

from . import words as W


@dataclass
class ThinLP:
    """Index form of the LP ``min c  s.t.  A y <= -val`` with y = (c, h_H, h_V, z)."""

    width: int
    k: int
    rot: bool
    x: np.ndarray            #: orbit-representative words (N, k)
    n_all: int               #: number of all words (before symmetry reduction)
    val: np.ndarray          #: density of the middle row(s) of each word
    colL: np.ndarray         #: index into h_H of the left key
    colR: np.ndarray
    sL: np.ndarray           #: sign (+1, -1, 0) of the left key
    sR: np.ndarray
    colT: np.ndarray         #: index into h_V of the top key
    colB: np.ndarray
    sT: np.ndarray
    sB: np.ndarray
    zpos: np.ndarray | None  #: (N, nsq) index into z of orbit(s) for each sub-square
    zneg: np.ndarray | None  #: (N, nsq) index into z of orbit(rot^-1 s)
    oH: np.ndarray           #: sorted packed codes of the horizontal key orbits
    oV: np.ndarray
    orbs: np.ndarray         #: sorted packed codes of the square orbits
    hkey: int = 0            #: rows of the horizontal keys (k unless reduced)
    vkey: int = 0
    meta: dict = field(default_factory=dict)

    @property
    def N(self) -> int:
        return len(self.x)

    @property
    def nH(self) -> int:
        return len(self.oH)

    @property
    def nV(self) -> int:
        return len(self.oV)

    @property
    def nZ(self) -> int:
        return len(self.orbs) if self.rot else 0

    @property
    def nv(self) -> int:
        return 1 + self.nH + self.nV + self.nZ

    def split(self, y: np.ndarray):
        """(c, h_H, h_V, z) from a solution vector."""
        nH, nV = self.nH, self.nV
        return y[0], y[1:1 + nH], y[1 + nH:1 + nH + nV], y[1 + nH + nV:]

    def matrix(self) -> sp.csc_matrix:
        """The constraint matrix A (N x nv) in CSC form."""
        N, nH, nV = self.N, self.nH, self.nV
        r = np.arange(N)
        rows = [r] * 5
        cols = [np.zeros(N, dtype=np.int64), 1 + self.colL, 1 + self.colR,
                1 + nH + self.colT, 1 + nH + self.colB]
        vals = [-np.ones(N), -self.sL.astype(float), self.sR.astype(float),
                self.sT.astype(float), -self.sB.astype(float)]
        if self.rot:
            for j in range(self.zpos.shape[1]):
                rows += [r, r]
                cols += [1 + nH + nV + self.zpos[:, j], 1 + nH + nV + self.zneg[:, j]]
                vals += [np.ones(N), -np.ones(N)]
        A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                          shape=(N, self.nv))
        A.sum_duplicates()
        A.eliminate_zeros()
        return A

    def row_values(self, y: np.ndarray) -> np.ndarray:
        """val(w) - c + (transfers) for every orbit row, without forming the matrix: the amount by
        which the certificate y violates each row (<= 0 means satisfied)."""
        c, hH, hV, z = self.split(y)
        out = self.val - c + self.sR * hH[self.colR] - self.sL * hH[self.colL] \
            + self.sT * hV[self.colT] - self.sB * hV[self.colB]
        if self.rot:
            out = out + z[self.zpos].sum(axis=1) - z[self.zneg].sum(axis=1)
        return out

    _ARRAYS = ("x", "val", "colL", "colR", "sL", "sR", "colT", "colB", "sT", "sB", "oH", "oV", "orbs")

    def save(self, path) -> None:
        """Write the LP to an uncompressed .npz (word enumeration is the slow, CPU-only step; a GPU
        job can then start from the file)."""
        arrays = {name: getattr(self, name) for name in self._ARRAYS}
        if self.rot:
            arrays["zpos"], arrays["zneg"] = self.zpos, self.zneg
        meta = np.array([self.width, self.k, int(self.rot), self.n_all, self.hkey, self.vkey], dtype=np.int64)
        np.savez(path, meta=meta, **arrays)

    @classmethod
    def load(cls, path) -> "ThinLP":
        with np.load(path) as f:
            width, k, rot, n_all, hkey, vkey = (int(v) for v in f["meta"])
            kw = {name: f[name] for name in cls._ARRAYS}
            zpos, zneg = (f["zpos"], f["zneg"]) if rot else (None, None)
        return cls(width=width, k=k, rot=bool(rot), n_all=n_all, hkey=hkey, vkey=vkey, zpos=zpos, zneg=zneg, **kw)

    def certificate_bound(self, y: np.ndarray) -> tuple[float, float]:
        """(bound, max violation): c + max(0, largest violation) is a valid density bound for the
        sector, up to floating-point rounding, whatever the quality of y."""
        viol = float(self.row_values(y).max())
        return float(y[0]) + max(0.0, viol), viol


def middle_density(x: np.ndarray, width: int, k: int) -> np.ndarray:
    """Density of the middle row (the two middle rows for even k) of words."""
    pc = np.array([bin(v).count("1") for v in range(1 << (2 * width))])
    if k % 2:
        return pc[x[:, k // 2]] / (2 * width)
    return (pc[x[:, k // 2 - 1]] + pc[x[:, k // 2]]) / (4 * width)


def build_lp(width: int, k: int, T: np.ndarray, rot: bool = True, max_limited: int | None = None,
             hkey: int | None = None, vkey: int | None = None, words: np.ndarray | None = None) -> ThinLP:
    """Enumerate the words and assemble the LP in index form.

    ``T``: row triples of the sector (:func:`words.row_triples`).  ``hkey`` / ``vkey``: use only the
    centred hkey rows of the horizontal keys and the centred vkey rows of the vertical keys (fewer
    variables; the value is then >= the full LP's).  ``words``: precomputed orbit representatives.
    """
    if words is None:
        x, nall = W.enumerate_words(T, width, k, max_limited)
    else:
        x, nall = words, -1
    N = len(x)
    val = middle_density(x, width, k)
    lmask = (1 << (width - 1)) - 1
    left = (x & lmask) | ((x >> width) & lmask) << (width - 1)
    right = ((x >> 1) & lmask) | ((x >> (width + 1)) & lmask) << (width - 1)
    hk = k if hkey is None else hkey
    vk = k - 1 if vkey is None else vkey
    assert (k - hk) % 2 == 0 and (k - 1 - vk) % 2 == 0, "centred sub-keys need matching parity"
    b0, a0 = (k - hk) // 2, (k - 1 - vk) // 2
    cL, sL = W.canon_keys(left[:, b0:b0 + hk].astype(np.int64), width - 1, 0)
    cR, sR = W.canon_keys(right[:, b0:b0 + hk].astype(np.int64), width - 1, 0)
    cT, sT = W.canon_keys(x[:, 1 + a0:1 + a0 + vk].astype(np.int64), width, 2)
    cB, sB = W.canon_keys(x[:, a0:a0 + vk].astype(np.int64), width, 2)
    oH, colH = np.unique(np.concatenate([cL, cR]), axis=0, return_inverse=True)
    oV, colV = np.unique(np.concatenate([cT, cB]), axis=0, return_inverse=True)
    colH, colV = colH.ravel(), colV.ravel()
    zpos = zneg = None
    orbs = np.zeros((0, 1), dtype=np.uint64)
    if rot:
        nsq = k - width + 1
        sqrows = np.concatenate([x[:, j:j + width] for j in range(nsq)]).astype(np.int64)
        u, inv = np.unique(W.pack(sqrows, 2 * width), axis=0, return_inverse=True)
        inv = inv.ravel()
        first = np.zeros(len(u), dtype=np.int64)
        first[inv] = np.arange(len(inv))
        ur = sqrows[first]
        o1 = W.square_orbit(ur, width)
        o2 = W.square_orbit(W.square_rot_inv(ur, width), width)
        orbs, oi = np.unique(np.concatenate([o1, o2]), axis=0, return_inverse=True)
        oi = oi.ravel()
        z1, z2 = oi[:len(u)], oi[len(u):]
        zpos = np.stack([z1[inv[j * N:(j + 1) * N]] for j in range(nsq)], axis=1)
        zneg = np.stack([z2[inv[j * N:(j + 1) * N]] for j in range(nsq)], axis=1)
    return ThinLP(width=width, k=k, rot=rot, x=x, n_all=nall, val=val,
                  colL=colH[:N], colR=colH[N:], sL=sL, sR=sR,
                  colT=colV[:N], colB=colV[N:], sT=sT, sB=sB,
                  zpos=zpos, zneg=zneg, oH=oH, oV=oV, orbs=orbs, hkey=hk, vkey=vk)
