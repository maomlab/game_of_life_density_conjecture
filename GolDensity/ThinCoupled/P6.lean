import GolDensity.ThinCoupled.P6.Chk0
import GolDensity.ThinCoupled.P6.Chk1
import GolDensity.ThinCoupled.P6.Chk2
import GolDensity.ThinCoupled.P6.Chk3
import GolDensity.ThinCoupled.P6.Chk4
import GolDensity.ThinCoupled.P6.Chk5
import GolDensity.ThinCoupled.P6.Chk6
import GolDensity.ThinCoupled.P6.Chk7
import GolDensity.ThinCoupled.P6.Chk8
import GolDensity.ThinCoupled.P6.Chk9
import GolDensity.ThinCoupled.P6.Chk10
import GolDensity.ThinCoupled.P6.Chk11
import GolDensity.ThinCoupled.P6.Chk12
import GolDensity.ThinCoupled.P6.Chk13
import GolDensity.ThinCoupled.P6.Chk14
import GolDensity.ThinCoupled.P6.Chk15
import GolDensity.ThinCoupled.P6.Chk16
import GolDensity.ThinCoupled.P6.Chk17
import GolDensity.ThinCoupled.P6.Chk18
import GolDensity.ThinCoupled.P6.Chk19
import GolDensity.ThinCoupled.P6.Chk20
import GolDensity.ThinCoupled.P6.Chk21
import GolDensity.ThinCoupled.P6.Chk22
import GolDensity.ThinCoupled.P6.Chk23
import GolDensity.ThinCoupled.P6.Chk24
import GolDensity.ThinCoupled.P6.Chk25
import GolDensity.ThinCoupled.P6.Chk26
import GolDensity.ThinCoupled.P6.Chk27
import GolDensity.ThinCoupled.P6.Chk28
import GolDensity.ThinCoupled.P6.Chk29
import GolDensity.ThinCoupled.P6.Chk30
import GolDensity.ThinCoupled.P6.Chk31
import GolDensity.ThinCoupled.P6.Chk32
import GolDensity.ThinCoupled.P6.Chk33
import GolDensity.ThinCoupled.P6.Chk34
import GolDensity.ThinCoupled.P6.Chk35
import GolDensity.ThinCoupled.P6.Chk36
import GolDensity.ThinCoupled.P6.Chk37
import GolDensity.ThinCoupled.P6.Chk38
import GolDensity.ThinCoupled.P6.Chk39
import GolDensity.ThinCoupled.P6.Chk40
import GolDensity.ThinCoupled.P6.Chk41
import GolDensity.ThinCoupled.P6.Chk42
import GolDensity.ThinCoupled.P6.Chk43
import GolDensity.ThinCoupled.P6.Chk44
import GolDensity.ThinCoupled.P6.Chk45
import GolDensity.ThinCoupled.P6.Chk46
import GolDensity.ThinCoupled.P6.Chk47
import GolDensity.ThinCoupled.P6.Chk48
import GolDensity.ThinCoupled.P6.Chk49
import GolDensity.ThinCoupled.P6.Chk50
import GolDensity.ThinCoupled.P6.Chk51
import GolDensity.ThinCoupled.P6.Chk52
import GolDensity.ThinCoupled.P6.Chk53
import GolDensity.ThinCoupled.P6.Chk54
import GolDensity.ThinCoupled.P6.Chk55
import GolDensity.ThinCoupled.P6.Chk56
import GolDensity.ThinCoupled.P6.Chk57
import GolDensity.ThinCoupled.P6.Chk58
import GolDensity.ThinCoupled.P6.Chk59
import GolDensity.ThinCoupled.P6.Chk60
import GolDensity.ThinCoupled.P6.Chk61
import GolDensity.ThinCoupled.P6.Chk62
import GolDensity.ThinCoupled.P6.Chk63
import GolDensity.ThinCoupled.P6.Ok

/-!
# The 3x6 coupled certificate in packed tables

`proto_ok`: the coupled thin certificate of height 6 on the A2-allowed windows satisfies
`ThinCoupledOK`.  The per-row kernel checks (`P6/Chk*.lean`, from `search/thin_cert_lean2.py`)
state the certificate inequality in a fast form (packed prefix tables, successor lists, window
slots); this file converts it: each key is its prefix plus `2^m` times its last digit, `midSum` is
read off the two middle rows, and the window sum uses `P6/Ok.lean`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.P6
open ThinCoupled

theorem split_key (p d m : ℕ) (hp : p < 2 ^ m) : (p + 2 ^ m * d) % 2 ^ m = p ∧ (p + 2 ^ m * d) / 2 ^ m = d := by
  constructor
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hp
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp, zero_add]

theorem keyL_eq (r0 r1 r2 r3 r4 r5 : ℕ) :
    hH (keyL [r0, r1, r2, r3, r4, r5]) = slotZ (HPf (tL r0 + 16 * (tL r1 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) := by
  have e : keyL [r0, r1, r2, r3, r4, r5] = (tL r0 + 16 * (tL r1 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4)))) + 2 ^ 20 * tL r5 := by
    simp only [keyL, pack, List.map, two0_eq]; ring
  have hp : (tL r0 + 16 * (tL r1 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4)))) < 2 ^ 20 := by
    have := And.intro (tL_lt r0) (And.intro (tL_lt r1) (And.intro (tL_lt r2) (And.intro (tL_lt r3) (And.intro (tL_lt r4) ))))
    norm_num; omega
  unfold hH; rw [e, (split_key _ _ _ hp).1, (split_key _ _ _ hp).2]

theorem keyR_eq (r0 r1 r2 r3 r4 r5 : ℕ) :
    hH (keyR [r0, r1, r2, r3, r4, r5]) = slotZ (HPf (tR r0 + 16 * (tR r1 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) := by
  have e : keyR [r0, r1, r2, r3, r4, r5] = (tR r0 + 16 * (tR r1 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4)))) + 2 ^ 20 * tR r5 := by
    simp only [keyR, pack, List.map, two1_eq]; ring
  have hp : (tR r0 + 16 * (tR r1 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4)))) < 2 ^ 20 := by
    have := And.intro (tR_lt r0) (And.intro (tR_lt r1) (And.intro (tR_lt r2) (And.intro (tR_lt r3) (And.intro (tR_lt r4) ))))
    norm_num; omega
  unfold hH; rw [e, (split_key _ _ _ hp).1, (split_key _ _ _ hp).2]

theorem keyT_eq (h0 : r0 < 64) (h1 : r1 < 64) (h2 : r2 < 64) (h3 : r3 < 64) (h4 : r4 < 64) (h5 : r5 < 64) :
    hV (keyT [r0, r1, r2, r3, r4, r5]) = slotZ (VPf (r1 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 := by
  have e : keyT [r0, r1, r2, r3, r4, r5] = (r1 + 64 * (r2 + 64 * (r3 + 64 * r4))) + 2 ^ 24 * r5 := by
    simp only [keyT, pack, List.tail]; ring
  have hp : (r1 + 64 * (r2 + 64 * (r3 + 64 * r4))) < 2 ^ 24 := by norm_num; omega
  unfold hV; rw [e, (split_key _ _ _ hp).1, (split_key _ _ _ hp).2]

theorem keyB_eq (h0 : r0 < 64) (h1 : r1 < 64) (h2 : r2 < 64) (h3 : r3 < 64) (h4 : r4 < 64) (h5 : r5 < 64) :
    hV (keyB [r0, r1, r2, r3, r4, r5]) = slotZ (VPf (r0 + 64 * (r1 + 64 * (r2 + 64 * r3)))) r4 := by
  have e : keyB [r0, r1, r2, r3, r4, r5] = (r0 + 64 * (r1 + 64 * (r2 + 64 * r3))) + 2 ^ 24 * r4 := by
    simp only [keyB, pack, List.dropLast]; ring
  have hp : (r0 + 64 * (r1 + 64 * (r2 + 64 * r3))) < 2 ^ 24 := by norm_num; omega
  unfold hV; rw [e, (split_key _ _ _ hp).1, (split_key _ _ _ hp).2]

theorem proto_ok : ThinCoupledOK 6 Proto6.allowed hH hV zq D cn D := by
  intro w hlen hrows hwins
  match w, hlen with
  | [r0, r1, r2, r3, r4, r5], _ =>
    have hr : ∀ r ∈ [r0, r1, r2, r3, r4, r5], r < 64 := hrows
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
    have hw : wins [r0, r1, r2, r3, r4, r5] = [code3 r0 r1 r2, code3 r1 r2 r3, code3 r2 r3 r4, code3 r3 r4 r5] := rfl
    rw [hw] at hwins
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hwins
    obtain ⟨a2, a3, a4, a5⟩ := hwins
    rw [allowed_code3 _ _ _ h0 h1 h2] at a2
    rw [allowed_code3 _ _ _ h1 h2 h3] at a3
    rw [allowed_code3 _ _ _ h2 h3 h4] at a4
    rw [allowed_code3 _ _ _ h3 h4 h5] at a5
    obtain ⟨s2, z2⟩ := ok_at _ _ _ h0 h1 h2 a2
    obtain ⟨s3, z3⟩ := ok_at _ _ _ h1 h2 h3 a3
    obtain ⟨s4, z4⟩ := ok_at _ _ _ h2 h3 h4 a4
    obtain ⟨s5, z5⟩ := ok_at _ _ _ h3 h4 h5 a5
    have hf : (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR r0 + 16 * (tR r1 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL r0 + 16 * (tL r1 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (r1 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (r0 + 64 * (r1 + 64 * (r2 + 64 * r3)))) r4 + (zrS r0 r1 r2 + zrS r1 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
      interval_cases r0
      · exact c0 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c1 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c2 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c3 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c4 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c5 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c6 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c7 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c8 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c9 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c10 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c11 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c12 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c13 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c14 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c15 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c16 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c17 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c18 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c19 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c20 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c21 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c22 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c23 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c24 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c25 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c26 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c27 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c28 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c29 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c30 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c31 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c32 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c33 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c34 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c35 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c36 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c37 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c38 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c39 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c40 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c41 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c42 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c43 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c44 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c45 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c46 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c47 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c48 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c49 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c50 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c51 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c52 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c53 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c54 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c55 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c56 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c57 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c58 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c59 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c60 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c61 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c62 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5
      · exact c63 r1 h1 r2 s2 r3 s3 r4 s4 r5 s5

    have hz : FzF zq [r0, r1, r2, r3, r4, r5] = zrS r0 r1 r2 + zrS r1 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5 := by
      simp only [FzF, wins, List.map, List.sum_cons, List.sum_nil, add_zero]
      rw [← z2, ← z3, ← z4, ← z5]
      ring
    have hm : midSum 6 [r0, r1, r2, r3, r4, r5] = pcF r2 + pcF r3 := by simp [midSum, List.getD, pc_eq]
    rw [Fz_eq, hz, hm, keyL_eq, keyR_eq, keyT_eq h0 h1 h2 h3 h4 h5, keyB_eq h0 h1 h2 h3 h4 h5]
    have h12 := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℤ) ≤ 12 * D)
    norm_num [D, Q] at h12 ⊢
    linarith

end ThinCoupled.P6
