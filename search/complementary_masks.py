"""Masks for GolDensity/Complementary.lean: a period-2 oscillator whose cells are all rotors.

Rows of 5 cells (bit i = column x - 2 + i).  E(a, b, c): both equations life A = not A and
life (not A) = A hold at the three middle cells of row b (rows a, b, c = y - 1, y, y + 1).
predM has bit 32 b + c iff some a has E(a, b, c); succM has bit 32 a + b iff some c has E(a, b, c).
Check: E(b, c, d), (b, c) in predM, (c, d) in succM imply that the 3 x 3 window (columns 1..3 of
b, c, d) is a double-stripe window: horizontal (rows constant, b != d) or vertical (columns
constant, column 1 != column 3).  This is the 5 x 5 statement: an all-rotor 5 x 5 patch has a
double-stripe 3 x 3 interior.  Prints the two masks for the Lean file.
usage: python3 complementary_masks.py   (run from search/)"""


def bit(r, i):
    return (r >> i) & 1


def life(c, n):
    return 1 if (n == 3 or (c and n == 2)) else 0


def E(a, b, c):
    for i in (1, 2, 3):
        n = (sum(bit(a, i + d) for d in (-1, 0, 1)) + bit(b, i - 1) + bit(b, i + 1)
             + sum(bit(c, i + d) for d in (-1, 0, 1)))
        x = bit(b, i)
        if life(x, n) != 1 - x or life(1 - x, 8 - n) != x:
            return False
    return True


def DS(b, c, d):
    H = all(bit(r, 1) == bit(r, 2) == bit(r, 3) for r in (b, c, d)) and bit(b, 2) != bit(d, 2)
    V = all(bit(b, i) == bit(c, i) == bit(d, i) for i in (1, 2, 3)) and bit(c, 1) != bit(c, 3)
    return H or V


def main():
    R = range(32)
    T = {(a, b, c) for a in R for b in R for c in R if E(a, b, c)}
    pred = {(b, c) for (a, b, c) in T}
    succ = {(a, b) for (a, b, c) in T}
    bad = [t for t in T if (t[0], t[1]) in pred and (t[1], t[2]) in succ and not DS(*t)]
    print(f"-- {len(T)} valid row triples, {len(pred)} pairs with a predecessor, {len(succ)} with a successor, "
          f"{len(bad)} violations")
    print("predM =", sum(1 << (32 * b + c) for (b, c) in pred))
    print("succM =", sum(1 << (32 * a + b) for (a, b) in succ))


if __name__ == '__main__':
    main()
