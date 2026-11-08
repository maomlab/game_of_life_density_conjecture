"""Stage 3: Lean check modules per bottom row r0 for the 3xK prototype (ThinCoupled interface).
For each second row r1 a Bool enumeration of the remaining rows (nested List.all, pruned by the
allowed windows) is proved true by decide +kernel (one declaration each, so the kernel cache stays
small) and converted to the nested statement; the r0 theorem combines the 64 cases.
usage: python3 thin_chk_gen.py K r0 [r0 ...]   (run from search/)"""
import sys
k = int(sys.argv[1])


def parts(r0, r1):
    rs = [str(r0), str(r1)] + [f"r{i}" for i in range(2, k)]
    w = "[" + ", ".join(rs) + "]"
    ineq = (f"(midSum {k} {w} : ℤ) * D * D + 12 * D * (hH (keyR {w}) - hH (keyL {w}) +\n"
            f"      hV (keyT {w}) - hV (keyB {w}) + FzF zq {w}) ≤ 12 * D * cn")
    b = f"decide ({ineq})"
    for i in range(k - 1, 1, -1):
        b = f"(List.range 64).all fun r{i} => (!allowed (code3 {rs[i - 2]} {rs[i - 1]} r{i}) ||\n      {b})"
    q = [f"∀ r{i}, r{i} < 64 → allowed (code3 {rs[i - 2]} {rs[i - 1]} r{i}) = true →" for i in range(2, k)]
    return b, "\n    ".join(q), ineq


for r0 in map(int, sys.argv[2:]):
    out = [f"""import GolDensity.ThinCoupled.Proto{k}.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto{k}
open ThinCoupled
"""]
    for r1 in range(64):
        b, q, ineq = parts(r0, r1)
        out.append(f"""noncomputable def chkB{r0}_{r1} : Bool :=
  {b}

theorem chk{r0}_{r1} :
    {q}
    {ineq} := by
  have h : chkB{r0}_{r1} = true := by decide +kernel
  simp only [chkB{r0}_{r1}, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h
""")
    rs = [str(r0), "r1"] + [f"r{i}" for i in range(2, k)]
    w = "[" + ", ".join(rs) + "]"
    q = ["∀ r1, r1 < 64 →"] + [f"∀ r{i}, r{i} < 64 → allowed (code3 {rs[i - 2]} {rs[i - 1]} r{i}) = true →" for i in range(2, k)]
    ineq = (f"(midSum {k} {w} : ℤ) * D * D + 12 * D * (hH (keyR {w}) - hH (keyL {w}) +\n"
            f"      hV (keyT {w}) - hV (keyB {w}) + FzF zq {w}) ≤ 12 * D * cn")
    q = "\n    ".join(q)
    out.append(f"""/-- Every allowed 3x{k} word with bottom row {r0} satisfies the certificate inequality. -/
theorem chk{r0} :
    {q}
    {ineq} := by
  intro r1 h1
  interval_cases r1
""" + "".join(f"  · exact chk{r0}_{r1}\n" for r1 in range(64)) + f"""
end ThinCoupled.Proto{k}
""")
    open(f'../GolDensity/ThinCoupled/Proto{k}/Chk{r0}.lean', 'w').write("\n".join(out))
