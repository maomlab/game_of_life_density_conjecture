import random, subprocess
def plane_step(a, b, s, x):
    # cell (i,j) for any integers: reduce mod lattice <(a,0),(s,b)>
    def val(i, j):
        q, r = divmod(j, b)
        i -= q * s
        return (x >> (r * a + (i % a))) & 1
    y = 0
    for j in range(b):
        for i in range(a):
            c = sum(val(i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0))
            cur = val(i, j)
            if c == 3 or (cur and c == 2):
                y |= 1 << (j * a + i)
    return y
random.seed(1)
bad = 0
for (a, b, s) in [(10, 1, 3), (12, 2, 5), (9, 3, 4), (11, 2, 0), (16, 1, 7), (4, 4, 0), (4, 4, 1), (5, 3, 2), (3, 5, 1), (2, 6, 1), (1, 7, 0), (6, 4, 5), (7, 3, 3), (8, 3, 5)]:
    for _ in range(30):
        x = random.getrandbits(a * b)
        out = int(subprocess.check_output(["./cycles", str(a), str(b), str(s), str(x)]))
        if out != plane_step(a, b, s, x):
            bad += 1; print("MISMATCH", a, b, s, x)
print("mismatches", bad)
