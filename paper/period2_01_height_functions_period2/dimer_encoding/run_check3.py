import random, sys, time
from global_check import build, count_pm
from fast_orient import orient_count
cases = [
 ["SSSR","SSSR","DDDR","DDDR"],      # 2x3 stator block: violates HB
 ["SSRD","SSRD","DRRR","RRRD"],      # 2x2 block (tight) + neutral
 ["SSSD","SDDR","RRRR","DRSR"],
 ["SSRR","SSRR","RRDD","RRDD"],      # tight block, far D block
 ["SSSS","DDDD","RRRR","RRRR"],      # full stator row (tight wrapping annulus)
 ["SSSS","RRRR","DDDD","RRRR"],
 ["SSS","SSS","DDD"],                # 3x3: 6 S, 3 D -> #S>#D infeasible
]
random.seed(3)
for _ in range(40):   # dense random 4x4 patterns, k up to 6
    k = random.randint(4, 7)
    cells = list("S"*k + "D"*k + "R"*(16-2*k)); random.shuffle(cells)
    cases.append(["".join(cells[4*i:4*i+4]) for i in range(4)])
mm = feas = infeas = 0
for g in cases:
    grid = [list(r) for r in g]
    plain, weighted = orient_count(grid)
    n, adj = build(grid)
    pm = count_pm(n, adj)
    feas += plain > 0; infeas += plain == 0; mm += pm != weighted
    print("OK " if pm == weighted else "BAD", "/".join(g), f"orient={plain} weighted={weighted} PM={pm}", flush=True)
print("cases", len(cases), "mismatches", mm, "feasible", feas, "infeasible", infeas)
