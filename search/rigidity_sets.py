"""The finite data of GolDensity/Rigidity.lean: rigidity of the double stripes.

Horizontal double stripes: phase 0 = rows 0, 1 mod 4 live, phase 1 = rows 2, 3.  For a row y of
residue rho = y mod 4 whose rows y + 1, y + 2 are the stripes, a column holds the cells of rows y
and y - 1 in both phases (bit 0 = phase 0 row y, bit 1 = phase 1 row y, bits 2, 3 = row y - 1),
and a triple of columns (a, b, c) is valid when the four Life equations centred on the middle
column in rows y + 1 and y hold (V in the Lean file, same argument order).  The script computes
the pairs reachable forward from the collar pair (bgc, bgc) and the pairs from which it is
reachable, checks that every pair in both has the stripes in row y, and prints both sets as bit
masks (bit 16 a + b), which are maskF and maskB in the Lean file.
usage: python3 rigidity_sets.py   (run from search/)"""


def bgA(r):
    return int(r < 2)


def bgB(r):
    return int(r >= 2)


def rule(c, k):
    return int(k in (2, 3)) if c else int(k == 3)


def eqn(c, *rest):
    return rule(c, sum(rest[:8])) == rest[8]


def bits(a):
    return [(a >> k) & 1 for k in range(4)]


def V(rho, a, b, c):
    u1, w1 = bgA((rho + 1) % 4), bgB((rho + 1) % 4)
    u2, w2 = bgA((rho + 2) % 4), bgB((rho + 2) % 4)
    a0, a1, a2, a3 = bits(a)
    b0, b1, b2, b3 = bits(b)
    c0, c1, c2, c3 = bits(c)
    return (eqn(u1, a0, u1, u2, b0, u2, c0, u1, u2, w1) and eqn(w1, a1, w1, w2, b1, w2, c1, w1, w2, u1)
            and eqn(b0, a2, a0, u1, b2, u1, c2, c0, u1, b1) and eqn(b1, a3, a1, w1, b3, w1, c3, c1, w1, b0))


def bgc(rho):
    r3 = (rho + 3) % 4
    return bgA(rho) | bgB(rho) << 1 | bgA(r3) << 2 | bgB(r3) << 3


def main():
    for rho in range(4):
        g = bgc(rho)
        F, st = {(g, g)}, [(g, g)]
        while st:
            a, b = st.pop()
            for c in range(16):
                if V(rho, a, b, c) and (b, c) not in F:
                    F.add((b, c))
                    st.append((b, c))
        Bk, st = {(g, g)}, [(g, g)]
        while st:
            b, c = st.pop()
            for a in range(16):
                if V(rho, a, b, c) and (a, b) not in Bk:
                    Bk.add((a, b))
                    st.append((a, b))
        assert all((b & 1) == bgA(rho) and (b >> 1) & 1 == bgB(rho) for a, b in F & Bk)
        print(f"rho = {rho}: {len(F)} forward, {len(Bk)} backward, {len(F & Bk)} in both; row forced")
        print(f"  maskF = {sum(1 << (16 * a + b) for a, b in F)}")
        print(f"  maskB = {sum(1 << (16 * a + b) for a, b in Bk)}")


if __name__ == '__main__':
    main()
