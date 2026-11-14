"""Assembly for the packed coupled certificate of height K (after thin_cert_lean2.py):
  <DIR>/Ok.lean: kernel check over the 4096 successor masks: every allowed third row is in the
     successor list, and the packed window slot equals zq s - zq (rho s);
  <NS>.lean: proto_ok : ThinCoupledOK K Proto6.allowed hH hV zq D cn D, from the per-row checks
     (fast form) and symbolic lemmas (keys = prefix + 2^m * last digit, midSum, the window sum);
  <NS>Density.lean: glue_free_density_le from thinCoupled_sound and Proto6.allowed_rho.
usage: [DIR=Proto8] [NS=Proto8] python3 thin_ok_gen2.py K   (run from search/)"""
import os
import sys

k = int(sys.argv[1])
DIR = os.environ.get('DIR', f'Proto{k}'); NS = os.environ.get('NS', f'Proto{k}')
root = f'../GolDensity/ThinCoupled/{DIR}'
hb, vb = 4 * (k - 1), 6 * (k - 2)

open(f'{root}/Ok.lean', 'w').write(f"""import GolDensity.ThinCoupled.{DIR}.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.{NS}
open ThinCoupled

/-- Over the set bits of the 4096 successor masks: the third row is in the successor list and
the packed window slot is `zq s - zq (rho s)`. -/
noncomputable def okB : Bool :=
  allB 4096 fun key => allB 64 fun c =>
    !Nat.testBit (msk (key / 64) (key % 64)) c ||
      (decide (c ∈ succ (key / 64) (key % 64)) &&
        decide (zq (code3 (key / 64) (key % 64) c) - zq (rhoF (code3 (key / 64) (key % 64) c)) =
          zrS (key / 64) (key % 64) c))

theorem ok_true : okB = true := by decide +kernel

theorem ok_at (a b c : ℕ) (ha : a < 64) (hb : b < 64) (hc : c < 64) (h : Nat.testBit (msk a b) c = true) :
    c ∈ succ a b ∧ zq (code3 a b c) - zq (rhoF (code3 a b c)) = zrS a b c := by
  have h1 := (allB_iff 64 _).mp ((allB_iff 4096 _).mp ok_true (a * 64 + b) (by omega)) c hc
  have e1 : (a * 64 + b) / 64 = a := by omega
  have e2 : (a * 64 + b) % 64 = b := by omega
  simp only [e1, e2, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1

/-- The allowed windows read through the successor masks. -/
theorem allowed_code3 (a b c : ℕ) (ha : a < 64) (hb : b < 64) (hc : c < 64) :
    Proto6.allowed (code3 a b c) = Nat.testBit (msk a b) c := by
  rw [Proto6.allowed_eq]
  unfold msk code3
  have d1 : (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) % 8
      + (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) / 512 % 8 * 8
      = a := by omega
  have d2 : (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) / 8 % 8
      + (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) / 4096 % 8 * 8
      = b := by omega
  have d3 : (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) / 64 % 8
      + (a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768) / 32768 % 8 * 8
      = c := by omega
  rw [d1, d2, d3]

end ThinCoupled.{NS}
""")

rs = [f"r{i}" for i in range(k)]
w = "[" + ", ".join(rs) + "]"


def horner(f, xs, base):
    e = f"{f}{xs[-1]}"
    for t in reversed(xs[:-1]):
        e = f"({f}{t} + {base} * {e})"
    return e


Lp = horner("tL ", rs[:-1], 16); Rp = horner("tR ", rs[:-1], 16)
Tp = horner("", rs[1:-1], 64); Bp = horner("", rs[:-2], 64)
mid = f"pcF {rs[k // 2 - 1]} + pcF {rs[k // 2]}" if k % 2 == 0 else f"2 * pcF {rs[k // 2]}"
zs = " + ".join(f"zrS {rs[j]} {rs[j + 1]} {rs[j + 2]}" for j in range(k - 2))
fast = (f"((({mid} : ℕ) : ℤ) * Q + (slotZ (HPf {Rp}) (tR {rs[-1]}) - slotZ (HPf {Lp}) (tL {rs[-1]}) +\n"
        f"      slotZ (VPf {Tp}) {rs[-1]} - slotZ (VPf {Bp}) {rs[-2]} + ({zs})) ≤ (cn : ℤ))")
bnd = " ".join(f"(h{i} : r{i} < 64)" for i in range(k))
imports = "\n".join(f"import GolDensity.ThinCoupled.{DIR}.Chk{r0}" for r0 in range(64))
chkargs = []
for i in range(1, k):
    chkargs += [f"r{i}"] + ([f"h{i}"] if i == 1 else [f"s{i}"])
cases = "".join(f"    · exact c{r0} {' '.join(chkargs)}\n" for r0 in range(64))
winsl = ", ".join(f"code3 r{i} r{i + 1} r{i + 2}" for i in range(k - 2))
zsum_lhs = " + ".join(f"(zq (code3 r{j} r{j+1} r{j+2}) - zq (rhoF (code3 r{j} r{j+1} r{j+2})))" for j in range(k - 2))
lt_tL = " ".join(f"tL_lt r{i}" for i in range(k)); lt_tR = " ".join(f"tR_lt r{i}" for i in range(k))
open(f'../GolDensity/ThinCoupled/{NS}.lean', 'w').write(f"""{imports}
import GolDensity.ThinCoupled.{DIR}.Ok

/-!
# The 3x{k} coupled certificate in packed tables

`proto_ok`: the coupled thin certificate of height {k} on the A2-allowed windows satisfies
`ThinCoupledOK`.  The per-row kernel checks (`{DIR}/Chk*.lean`, from `search/thin_cert_lean2.py`)
state the certificate inequality in a fast form (packed prefix tables, successor lists, window
slots); this file converts it: each key is its prefix plus `2^m` times its last digit, `midSum` is
read off the two middle rows, and the window sum uses `{DIR}/Ok.lean`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.{NS}
open ThinCoupled

theorem split_key (p d m : ℕ) (hp : p < 2 ^ m) : (p + 2 ^ m * d) % 2 ^ m = p ∧ (p + 2 ^ m * d) / 2 ^ m = d := by
  constructor
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hp
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp, zero_add]

theorem keyL_eq (r0 {' '.join(rs[1:])} : ℕ) :
    hH (keyL {w}) = slotZ (HPf {Lp}) (tL {rs[-1]}) := by
  have e : keyL {w} = {Lp} + 2 ^ {hb} * tL {rs[-1]} := by
    simp only [keyL, pack, List.map, two0_eq]; ring
  have hp : {Lp} < 2 ^ {hb} := by
    have := And.intro {' (And.intro '.join(f'(tL_lt r{i})' for i in range(k - 1))} {')' * (k - 2)}
    norm_num; omega
  unfold hH; rw [e, (split_key _ _ _ hp).1, (split_key _ _ _ hp).2]

theorem keyR_eq (r0 {' '.join(rs[1:])} : ℕ) :
    hH (keyR {w}) = slotZ (HPf {Rp}) (tR {rs[-1]}) := by
  have e : keyR {w} = {Rp} + 2 ^ {hb} * tR {rs[-1]} := by
    simp only [keyR, pack, List.map, two1_eq]; ring
  have hp : {Rp} < 2 ^ {hb} := by
    have := And.intro {' (And.intro '.join(f'(tR_lt r{i})' for i in range(k - 1))} {')' * (k - 2)}
    norm_num; omega
  unfold hH; rw [e, (split_key _ _ _ hp).1, (split_key _ _ _ hp).2]

theorem keyT_eq {bnd} :
    hV (keyT {w}) = slotZ (VPf {Tp}) {rs[-1]} := by
  have e : keyT {w} = {Tp} + 2 ^ {vb} * {rs[-1]} := by
    simp only [keyT, pack, List.tail]; ring
  have hp : {Tp} < 2 ^ {vb} := by norm_num; omega
  unfold hV; rw [e, (split_key _ _ _ hp).1, (split_key _ _ _ hp).2]

theorem keyB_eq {bnd} :
    hV (keyB {w}) = slotZ (VPf {Bp}) {rs[-2]} := by
  have e : keyB {w} = {Bp} + 2 ^ {vb} * {rs[-2]} := by
    simp only [keyB, pack, List.dropLast]; ring
  have hp : {Bp} < 2 ^ {vb} := by norm_num; omega
  unfold hV; rw [e, (split_key _ _ _ hp).1, (split_key _ _ _ hp).2]

theorem proto_ok : ThinCoupledOK {k} Proto6.allowed hH hV zq D cn D := by
  intro w hlen hrows hwins
  match w, hlen with
  | {w}, _ =>
    have hr : ∀ r ∈ {w}, r < 64 := hrows
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hr
    obtain ⟨{', '.join(f'h{i}' for i in range(k))}⟩ := hr
    have hw : wins {w} = [{winsl}] := rfl
    rw [hw] at hwins
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hwins
    obtain ⟨{', '.join(f'a{i}' for i in range(2, k))}⟩ := hwins
{chr(10).join(f"    rw [allowed_code3 _ _ _ h{i-2} h{i-1} h{i}] at a{i}" for i in range(2, k))}
{chr(10).join(f"    obtain ⟨s{i}, z{i}⟩ := ok_at _ _ _ h{i-2} h{i-1} h{i} a{i}" for i in range(2, k))}
    have hf : {fast} := by
      interval_cases r0
{cases.replace('    · ', '      · ')}
    have hz : FzF zq {w} = {zs} := by
      simp only [FzF, wins, List.map, List.sum_cons, List.sum_nil, add_zero]
      rw [{', '.join(f'← z{i}' for i in range(2, k))}]
      ring
    have hm : midSum {k} {w} = {mid} := by simp [midSum, List.getD, pc_eq]
    rw [Fz_eq, hz, hm, keyL_eq, keyR_eq, keyT_eq {' '.join(f'_ _' if False else '' for _ in [])}{' '.join(f'h{i}' for i in range(k))}, keyB_eq {' '.join(f'h{i}' for i in range(k))}]
    have h12 := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℤ) ≤ 12 * D)
    norm_num [D, Q] at h12 ⊢
    linarith

end ThinCoupled.{NS}
""")

open(f'../GolDensity/ThinCoupled/{NS}Density.lean', 'w').write(f"""import GolDensity.ThinCoupled.{NS}
import GolDensity.ThinCoupled.Sound

/-!
# Glue-free density bound from the 3x{k} coupled certificate

`glue_free_density_le`: every configuration whose 3x3 pair windows (both generations) all lie in
the A2 allowed set has density at most `cn / D`, from `proto_ok` and the soundness theorem
`thinCoupled_sound`; the allowed set is that of the 3x6 prototype (`Proto6.allowed_rho`).
-/

namespace ThinCoupled.{NS}
open ThinCoupled

theorem glue_free_density_le (x : Config) (hx : ∀ i j : ℤ, Proto6.allowed (winCode x i j) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ (cn : ℝ) / D + ε :=
  thinCoupled_sound (k := {k}) (by norm_num) (by norm_num [D]) (by norm_num [D]) Proto6.allowed_rho
    proto_ok x hx

end ThinCoupled.{NS}
""")
print("wrote Ok.lean,", f"{NS}.lean,", f"{NS}Density.lean")
