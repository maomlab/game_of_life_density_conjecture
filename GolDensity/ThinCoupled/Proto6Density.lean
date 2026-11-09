import GolDensity.ThinCoupled.Proto6
import GolDensity.ThinCoupled.Sound

/-!
# The 3×6 prototype as a density theorem

`proto6_ok` (the coupled thin certificate of height 6, `Proto6.lean`) and the soundness theorem
`thinCoupled_sound` (`Sound.lean`) need one more fact: the allowed set is closed under the rotation
`rho` of 3×3 pair-window codes.  A decision over all `2^18` codes is too expensive for the kernel,
so it is split:

* `close_ok`: a kernel check over the 4096 successor masks of `Mt`, visiting only their set bits:
  every allowed code is mapped by `rho` to an allowed code;
* `rho4`: `rho` has order four on codes below `2^18` (`rot_r6` four times, symbolic);
* `allowed` and `rho` only read the bits below 18.

So `rho` permutes the allowed codes, which gives `allowed_rho`, and with it
`glue_free_density_le`: every configuration whose 3×3 pair windows are all allowed (the A2 windows,
as encoded in `Proto6/Mask.lean`) has density at most `cn / D = 6373180 / 12582912 ≈ 0.506495`.
-/

namespace ThinCoupled.Proto6
open ThinCoupled

/-- `f i` holds for every `i < n` (structural recursion, cheap in the kernel). -/
def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

theorem allBelow_spec : ∀ (n : ℕ) (f : ℕ → Bool), allBelow n f = true → ∀ i < n, f i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, f, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact allBelow_spec n f h.2 i hi
    · exact h.1

/-- For every key of two rows and every set bit `c` of its successor mask (an allowed code), the
rotated code is allowed. -/
noncomputable def closeChk : Bool :=
  allBelow 4096 fun key =>
    allBelow 64 fun c =>
      !(Nat.testBit (Int.toNat (Mt.find key)) c) || allowed (rhoFast (code3 (key / 64) (key % 64) c))

theorem close_ok : closeChk = true := by decide +kernel

/-- Rows 0, 1, 2 of a code, the key of its first two rows, and its third row. -/
theorem allowed_eq (t : ℕ) : allowed t = Nat.testBit (Int.toNat (Mt.find
    ((t % 8 + t / 512 % 8 * 8) * 64 + (t / 8 % 8 + t / 4096 % 8 * 8))))
    (t / 64 % 8 + t / 32768 % 8 * 8) := rfl

/-- A number below `2^18` is the sum of its six octal digits (`Nat.mod_pow_succ` unrolled). -/
theorem sum_oct (t : ℕ) (ht : t < 2 ^ 18) : t % 8 + t / 8 % 8 * 8 + t / 64 % 8 * 64 +
    t / 512 % 8 * 512 + t / 4096 % 8 * 4096 + t / 32768 % 8 * 32768 = t := by
  have h : t = t % 8 ^ 6 := (Nat.mod_eq_of_lt (by norm_num at ht ⊢; omega)).symm
  conv_rhs => rw [h]
  simp only [Nat.mod_pow_succ, pow_zero, Nat.mod_one]
  norm_num
  ring

/-- `rho` maps allowed codes to allowed codes (from `close_ok`). -/
theorem close (t : ℕ) (ht : t < 2 ^ 18) (hal : allowed t = true) : allowed (rho t) = true := by
  have hA : t % 8 + t / 512 % 8 * 8 < 64 := by omega
  have hB : t / 8 % 8 + t / 4096 % 8 * 8 < 64 := by omega
  have hC : t / 64 % 8 + t / 32768 % 8 * 8 < 64 := by omega
  have d1 : (t % 8 + t / 512 % 8 * 8) % 8 = t % 8 := by omega
  have d2 : (t % 8 + t / 512 % 8 * 8) / 8 % 8 = t / 512 % 8 := by omega
  have d3 : (t / 8 % 8 + t / 4096 % 8 * 8) % 8 = t / 8 % 8 := by omega
  have d4 : (t / 8 % 8 + t / 4096 % 8 * 8) / 8 % 8 = t / 4096 % 8 := by omega
  have d5 : (t / 64 % 8 + t / 32768 % 8 * 8) % 8 = t / 64 % 8 := by omega
  have d6 : (t / 64 % 8 + t / 32768 % 8 * 8) / 8 % 8 = t / 32768 % 8 := by omega
  have hcode : code3 (t % 8 + t / 512 % 8 * 8) (t / 8 % 8 + t / 4096 % 8 * 8)
      (t / 64 % 8 + t / 32768 % 8 * 8) = t := by
    unfold code3
    rw [d1, d2, d3, d4, d5, d6]
    have := sum_oct t ht
    omega
  rw [allowed_eq] at hal
  generalize t % 8 + t / 512 % 8 * 8 = a at hal hcode hA
  generalize t / 8 % 8 + t / 4096 % 8 * 8 = b at hal hcode hB
  generalize t / 64 % 8 + t / 32768 % 8 * 8 = c at hal hcode hC
  have h1 := allBelow_spec 64 _ (allBelow_spec 4096 _ close_ok (a * 64 + b) (by omega)) c hC
  have e1 : (a * 64 + b) / 64 = a := by omega
  have e2 : (a * 64 + b) % 64 = b := by omega
  simp only [e1, e2, hal, Bool.not_true, Bool.false_or] at h1
  rw [hcode] at h1
  rw [rho_eq_fast]
  exact h1

/-- A number below `2^18` is the sum of its bits (`Nat.mod_pow_succ` unrolled). -/
theorem sum_bits (u : ℕ) (hu : u < 2 ^ 18) : u =
    nb u 0 + 2 * nb u 1 + 4 * nb u 2 + 8 * nb u 3 + 16 * nb u 4 + 32 * nb u 5 + 64 * nb u 6 +
    128 * nb u 7 + 256 * nb u 8 + 512 * nb u 9 + 1024 * nb u 10 + 2048 * nb u 11 + 4096 * nb u 12 +
    8192 * nb u 13 + 16384 * nb u 14 + 32768 * nb u 15 + 65536 * nb u 16 + 131072 * nb u 17 := by
  have h : u = u % 2 ^ 18 := (Nat.mod_eq_of_lt hu).symm
  conv_lhs => rw [h]
  simp only [Nat.mod_pow_succ, pow_zero, Nat.mod_one, nb]
  norm_num

/-- A code below `2^18` from its 18 bits. -/
theorem code_bits (u : ℕ) (hu : u < 2 ^ 18) :
    u = code3 (r6 (nb u 0) (nb u 1) (nb u 2) (nb u 9) (nb u 10) (nb u 11))
      (r6 (nb u 3) (nb u 4) (nb u 5) (nb u 12) (nb u 13) (nb u 14))
      (r6 (nb u 6) (nb u 7) (nb u 8) (nb u 15) (nb u 16) (nb u 17)) := by
  have b : ∀ k, nb u k ≤ 1 := fun k => Nat.le_of_lt_succ (nb_lt u k)
  rw [code3_r6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12)
    (b 13) (b 14) (b 15) (b 16) (b 17)]
  conv_lhs => rw [sum_bits u hu]
  ring

theorem rho4 (u : ℕ) (hu : u < 2 ^ 18) : rho (rho (rho (rho u))) = u := by
  have b : ∀ k, nb u k ≤ 1 := fun k => Nat.le_of_lt_succ (nb_lt u k)
  conv_lhs => rw [code_bits u hu]
  rw [← rot_r6 (b 0) (b 1) (b 2) (b 9) (b 10) (b 11) (b 3) (b 4) (b 5) (b 12) (b 13) (b 14)
      (b 6) (b 7) (b 8) (b 15) (b 16) (b 17)]
  rw [← rot_r6 (b 2) (b 5) (b 8) (b 11) (b 14) (b 17) (b 1) (b 4) (b 7) (b 10) (b 13) (b 16)
      (b 0) (b 3) (b 6) (b 9) (b 12) (b 15)]
  rw [← rot_r6 (b 8) (b 7) (b 6) (b 17) (b 16) (b 15) (b 5) (b 4) (b 3) (b 14) (b 13) (b 12)
      (b 2) (b 1) (b 0) (b 11) (b 10) (b 9)]
  rw [← rot_r6 (b 6) (b 3) (b 0) (b 15) (b 12) (b 9) (b 7) (b 4) (b 1) (b 16) (b 13) (b 10)
      (b 8) (b 5) (b 2) (b 17) (b 14) (b 11)]
  exact (code_bits u hu).symm

/-- `rho` and `allowed` only read the bits below 18. -/
theorem nb_mod (s k : ℕ) (hk : k < 18) : nb (s % 2 ^ 18) k = nb s k := by
  unfold nb
  interval_cases k <;> norm_num <;> omega

theorem rho_mod (s : ℕ) : rho (s % 2 ^ 18) = rho s := by
  rw [rho_eq_fast, rho_eq_fast]
  unfold rhoFast
  simp only [nb_mod s _ (by norm_num : (0 : ℕ) < 18), nb_mod s _ (by norm_num : (1 : ℕ) < 18),
    nb_mod s _ (by norm_num : (2 : ℕ) < 18), nb_mod s _ (by norm_num : (3 : ℕ) < 18),
    nb_mod s _ (by norm_num : (4 : ℕ) < 18), nb_mod s _ (by norm_num : (5 : ℕ) < 18),
    nb_mod s _ (by norm_num : (6 : ℕ) < 18), nb_mod s _ (by norm_num : (7 : ℕ) < 18),
    nb_mod s _ (by norm_num : (8 : ℕ) < 18), nb_mod s _ (by norm_num : (9 : ℕ) < 18),
    nb_mod s _ (by norm_num : (10 : ℕ) < 18), nb_mod s _ (by norm_num : (11 : ℕ) < 18),
    nb_mod s _ (by norm_num : (12 : ℕ) < 18), nb_mod s _ (by norm_num : (13 : ℕ) < 18),
    nb_mod s _ (by norm_num : (14 : ℕ) < 18), nb_mod s _ (by norm_num : (15 : ℕ) < 18),
    nb_mod s _ (by norm_num : (16 : ℕ) < 18), nb_mod s _ (by norm_num : (17 : ℕ) < 18)]

theorem allowed_mod (s : ℕ) : allowed (s % 2 ^ 18) = allowed s := by
  rw [allowed_eq, allowed_eq]
  have h1 : s % 2 ^ 18 % 8 = s % 8 := by omega
  have h2 : s % 2 ^ 18 / 512 % 8 = s / 512 % 8 := by omega
  have h3 : s % 2 ^ 18 / 8 % 8 = s / 8 % 8 := by omega
  have h4 : s % 2 ^ 18 / 4096 % 8 = s / 4096 % 8 := by omega
  have h5 : s % 2 ^ 18 / 64 % 8 = s / 64 % 8 := by omega
  have h6 : s % 2 ^ 18 / 32768 % 8 = s / 32768 % 8 := by omega
  rw [h1, h2, h3, h4, h5, h6]

/-- **The allowed set is closed under the rotation.** -/
theorem allowed_rho (s : ℕ) : allowed (rho s) = allowed s := by
  rw [← rho_mod s, ← allowed_mod s]
  set u := s % 2 ^ 18 with hu
  have hlt : u < 2 ^ 18 := Nat.mod_lt _ (by norm_num)
  cases h : allowed u
  · by_contra hne
    have h1 : allowed (rho u) = true := by simpa using hne
    have h2 := close _ (rho_lt _) h1
    have h3 := close _ (rho_lt _) h2
    have h4 := close _ (rho_lt _) h3
    rw [rho4 u hlt, h] at h4
    exact Bool.false_ne_true h4
  · exact close u hlt h

/-- **Glue-free density bound from the 3×6 certificate.** Every configuration whose 3×3 pair
windows (both generations: `x` and `life x`) all lie in the A2 allowed set has density at most
`6373180 / 12582912 ≈ 0.506495`; in particular every such period-2 oscillator. -/
theorem glue_free_density_le (x : Config) (hx : ∀ i j : ℤ, allowed (winCode x i j) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ (cn : ℝ) / D + ε :=
  thinCoupled_sound (k := 6) (by norm_num) (by norm_num [D]) (by norm_num [D]) allowed_rho
    proto6_ok x hx

end ThinCoupled.Proto6
