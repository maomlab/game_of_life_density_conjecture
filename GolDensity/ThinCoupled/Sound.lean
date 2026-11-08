import GolDensity.ThinCoupled.Defs

/-!
# Soundness of coupled thin-window certificates

`thinCoupled_sound`: if `ThinCoupledOK k allowed hH hV zq D cn cd` holds (a finite statement about
thin words, `GolDensity/ThinCoupled/Defs.lean`), `k ≥ 3`, `D, cd > 0`, and the allowed set is closed
under the rotation `rho` of 3×3 pair-window codes, then every configuration whose 3×3 pair windows
(`winCode`, read off `x` and `life x`) are all allowed has phase-averaged density at most `cn / cd`
over the generations `x, life x`, up to any `ε` for large boxes.  No period assumption is needed.

Proof.  Sum the certificate inequality over the word positions of an `n × n` box.
* The horizontal transfer telescopes along rows, because the right key of the word at `(i, j)` is
  the left key of the word at `(i + 1, j)` (`keyR_wordAt`); the vertical transfer telescopes along
  columns (`keyT_wordAt`).  Both leave `O(n)` boundary terms (`teleX`, `teleY`), the potentials
  being bounded on the finitely many keys (`bnd`).
* The objective counts every cell three times per row, so its box sum is half the live cell-phases
  of a box, up to `O(n)` (`midSum_bound`).
* The rotation term `∑ (zq s - zq (rho s))` sums, over the box, to the `zq`-sum of the windows of
  `x` minus that of the rotated configuration `rotC x` on the rotated box, since rotating the
  configuration rotates its windows (`winCode_rotC`, a symbolic 18-bit identity `rot_r6`;
  `S2_rho`).  The window offsets inside a word shift the boxes by at most `k`, an `O(n)` change.
* Summing over `x, rotC x, rotC² x, rotC³ x` with boxes chained by `(X, Y) ↦ (Y, -X - n - 1)`,
  the rotation sums telescope to zero (`rotC⁴ = id`), and the four live counts are those of boxes
  within distance `O(k)` of the target box (`S2_cs_rotC`, `S2_cs_shift`).  Hence
  `2 L ≤ 4 n² · cn/cd + K n` for the live cell-phases `L` of the box, i.e. density ≤ `cn/cd + K/(4n)`.
-/

open Finset

namespace ThinCoupled
def rhoFast (s : ℕ) : ℕ :=
  nb s 0 * 2^6 + nb s 1 * 2^3 + nb s 2 * 2^0 + nb s 3 * 2^7 + nb s 4 * 2^4 + nb s 5 * 2^1 +
  nb s 6 * 2^8 + nb s 7 * 2^5 + nb s 8 * 2^2 +
  nb s 9 * 2^15 + nb s 10 * 2^12 + nb s 11 * 2^9 + nb s 12 * 2^16 + nb s 13 * 2^13 + nb s 14 * 2^10 +
  nb s 15 * 2^17 + nb s 16 * 2^14 + nb s 17 * 2^11

theorem rho_eq_fast (s : ℕ) : rho s = rhoFast s := by
  simp only [rho, rhoFast, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

def r6 (c0 c1 c2 c3 c4 c5 : ℕ) : ℕ := c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5

theorem r6_mod {c0 c1 c2 c3 c4 c5 : ℕ} (h0 : c0 ≤ 1) (h1 : c1 ≤ 1) (h2 : c2 ≤ 1) (h3 : c3 ≤ 1)
    (h4 : c4 ≤ 1) (h5 : c5 ≤ 1) : r6 c0 c1 c2 c3 c4 c5 % 8 = c0 + 2 * c1 + 4 * c2 := by
  unfold r6; omega

theorem r6_div {c0 c1 c2 c3 c4 c5 : ℕ} (h0 : c0 ≤ 1) (h1 : c1 ≤ 1) (h2 : c2 ≤ 1) (h3 : c3 ≤ 1)
    (h4 : c4 ≤ 1) (h5 : c5 ≤ 1) : r6 c0 c1 c2 c3 c4 c5 / 8 % 8 = c3 + 2 * c4 + 4 * c5 := by
  unfold r6; omega

theorem code3_r6 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    code3 (r6 a0 a1 a2 a3 a4 a5) (r6 b0 b1 b2 b3 b4 b5) (r6 d0 d1 d2 d3 d4 d5) =
      1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5 := by
  unfold code3
  rw [r6_mod ha0 ha1 ha2 ha3 ha4 ha5, r6_mod hb0 hb1 hb2 hb3 hb4 hb5, r6_mod hd0 hd1 hd2 hd3 hd4 hd5,
    r6_div ha0 ha1 ha2 ha3 ha4 ha5, r6_div hb0 hb1 hb2 hb3 hb4 hb5, r6_div hd0 hd1 hd2 hd3 hd4 hd5]
  ring

theorem nbS_0 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 0 = a0 := by
  unfold nb
  norm_num
  omega

theorem nbS_1 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 1 = a1 := by
  unfold nb
  norm_num
  omega

theorem nbS_2 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 2 = a2 := by
  unfold nb
  norm_num
  omega

theorem nbS_3 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 3 = b0 := by
  unfold nb
  norm_num
  omega

theorem nbS_4 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 4 = b1 := by
  unfold nb
  norm_num
  omega

theorem nbS_5 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 5 = b2 := by
  unfold nb
  norm_num
  omega

theorem nbS_6 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 6 = d0 := by
  unfold nb
  norm_num
  omega

theorem nbS_7 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 7 = d1 := by
  unfold nb
  norm_num
  omega

theorem nbS_8 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 8 = d2 := by
  unfold nb
  norm_num
  omega

theorem nbS_9 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 9 = a3 := by
  unfold nb
  norm_num
  omega

theorem nbS_10 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 10 = a4 := by
  unfold nb
  norm_num
  omega

theorem nbS_11 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 11 = a5 := by
  unfold nb
  norm_num
  omega

theorem nbS_12 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 12 = b3 := by
  unfold nb
  norm_num
  omega

theorem nbS_13 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 13 = b4 := by
  unfold nb
  norm_num
  omega

theorem nbS_14 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 14 = b5 := by
  unfold nb
  norm_num
  omega

theorem nbS_15 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 15 = d3 := by
  unfold nb
  norm_num
  omega

theorem nbS_16 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 16 = d4 := by
  unfold nb
  norm_num
  omega

theorem nbS_17 {a0 a1 a2 b0 b1 b2 d0 d1 d2 a3 a4 a5 b3 b4 b5 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    nb (1 * a0 + 2 * a1 + 4 * a2 + 8 * b0 + 16 * b1 + 32 * b2 + 64 * d0 + 128 * d1 + 256 * d2 + 512 * a3 + 1024 * a4 + 2048 * a5 + 4096 * b3 + 8192 * b4 + 16384 * b5 + 32768 * d3 + 65536 * d4 + 131072 * d5) 17 = d5 := by
  unfold nb
  norm_num
  omega

theorem rot_r6 {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 d0 d1 d2 d3 d4 d5 : ℕ}
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1)
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (hd0 : d0 ≤ 1) (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (hd3 : d3 ≤ 1) (hd4 : d4 ≤ 1) (hd5 : d5 ≤ 1) :
    code3 (r6 a2 b2 d2 a5 b5 d5) (r6 a1 b1 d1 a4 b4 d4) (r6 a0 b0 d0 a3 b3 d3) =
      rho (code3 (r6 a0 a1 a2 a3 a4 a5) (r6 b0 b1 b2 b3 b4 b5) (r6 d0 d1 d2 d3 d4 d5)) := by
  rw [code3_r6 ha2 hb2 hd2 ha1 hb1 hd1 ha0 hb0 hd0 ha5 hb5 hd5 ha4 hb4 hd4 ha3 hb3 hd3,
    code3_r6 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, rho_eq_fast]
  unfold rhoFast
  rw [nbS_0 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_1 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_2 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_3 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_4 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_5 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_6 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_7 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_8 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_9 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_10 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_11 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_12 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_13 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_14 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_15 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_16 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5, nbS_17 ha0 ha1 ha2 hb0 hb1 hb2 hd0 hd1 hd2 ha3 ha4 ha5 hb3 hb4 hb5 hd3 hd4 hd5]
  ring

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

/-- The rotation of a configuration by 90 degrees: `(rotC y) (a, b) = y (-b, a)`. -/
def rotC (y : Config) : Config := (y ∘ swapXY) ∘ flipY

theorem rotC_apply (y : Config) (a b : ℤ) : rotC y (a, b) = y (-b, a) := rfl

theorem life_rotC (y : Config) : life (rotC y) = rotC (life y) := by
  unfold rotC
  rw [life_comp flipY flipY_add offsetList_flipY, life_comp swapXY swapXY_add offsetList_swapXY]

theorem iterate_life_rotC (y : Config) (t : ℕ) : life^[t] (rotC y) = rotC (life^[t] y) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, life_rotC, Function.iterate_succ_apply']

theorem rotC_rotC_rotC_rotC (y : Config) : rotC (rotC (rotC (rotC y))) = y := by
  funext v; obtain ⟨a, b⟩ := v; simp [rotC_apply]

theorem rowAt_eq_r6 (x : Config) (i j : ℤ) : rowAt x i j =
    r6 (bit (x (i, j))) (bit (x (i + 1, j))) (bit (x (i + 2, j))) (bit (life x (i, j)))
      (bit (life x (i + 1, j))) (bit (life x (i + 2, j))) := rfl

/-- **Rotating the configuration rotates its windows.** -/
theorem winCode_rotC (y : Config) (i j : ℤ) : winCode (rotC y) i j = rho (winCode y (-j - 2) i) := by
  unfold winCode
  simp only [rowAt_eq_r6, life_rotC, rotC_apply]
  have e1 : (-j - 2 + 2 : ℤ) = -j := by ring
  have e2 : (-j - 2 + 1 : ℤ) = -(j + 1) := by ring
  have e3 : (-(j + 2) : ℤ) = -j - 2 := by ring
  rw [e1, e2, e3]
  exact rot_r6 (bit_le_one _) (bit_le_one _) (bit_le_one _) (bit_le_one _) (bit_le_one _)
    (bit_le_one _) (bit_le_one _) (bit_le_one _) (bit_le_one _) (bit_le_one _) (bit_le_one _)
    (bit_le_one _) (bit_le_one _) (bit_le_one _) (bit_le_one _) (bit_le_one _) (bit_le_one _)
    (bit_le_one _)

/-! ## Words of a configuration -/

theorem nb_r6 {c0 c1 c2 c3 c4 c5 : ℕ} (h0 : c0 ≤ 1) (h1 : c1 ≤ 1) (h2 : c2 ≤ 1) (h3 : c3 ≤ 1)
    (h4 : c4 ≤ 1) (h5 : c5 ≤ 1) :
    nb (r6 c0 c1 c2 c3 c4 c5) 0 = c0 ∧ nb (r6 c0 c1 c2 c3 c4 c5) 1 = c1 ∧
    nb (r6 c0 c1 c2 c3 c4 c5) 2 = c2 ∧ nb (r6 c0 c1 c2 c3 c4 c5) 3 = c3 ∧
    nb (r6 c0 c1 c2 c3 c4 c5) 4 = c4 ∧ nb (r6 c0 c1 c2 c3 c4 c5) 5 = c5 := by
  unfold nb r6; norm_num; omega

theorem rowAt_lt (x : Config) (i j : ℤ) : rowAt x i j < 64 := by
  rw [rowAt_eq_r6]; unfold r6
  have := bit_le_one (x (i, j)); have := bit_le_one (x (i + 1, j)); have := bit_le_one (x (i + 2, j))
  have := bit_le_one (life x (i, j)); have := bit_le_one (life x (i + 1, j))
  have := bit_le_one (life x (i + 2, j))
  omega

theorem wordAt_succ (y : Config) (k : ℕ) (i j : ℤ) :
    wordAt y (k + 1) i j = rowAt y i j :: wordAt y k i (j + 1) := by
  unfold wordAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, Nat.cast_succ]
    congr 1; ring

theorem wordAt_length (y : Config) (k : ℕ) (i j : ℤ) : (wordAt y k i j).length = k := by
  simp [wordAt]

theorem wordAt_lt (y : Config) (k : ℕ) (i j : ℤ) : ∀ r ∈ wordAt y k i j, r < 64 := by
  intro r hr
  simp only [wordAt, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact rowAt_lt _ _ _

theorem wordAt_dropLast (y : Config) (k : ℕ) (i j : ℤ) :
    (wordAt y (k + 1) i j).dropLast = wordAt y k i j := by
  unfold wordAt
  rw [List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat]

theorem wins_wordAt (y : Config) (k : ℕ) : ∀ (i j : ℤ),
    wins (wordAt y k i j) = (List.range (k - 2)).map fun jj : ℕ => winCode y i (j + (jj : ℤ)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i j
    match k with
    | 0 => rfl
    | 1 => simp [wordAt, wins]
    | 2 => simp [wordAt, List.range_succ, wins]
    | n + 3 =>
      have h := ih (n + 2) (by omega) i (j + 1)
      rw [wordAt_succ, wordAt_succ, wordAt_succ] at *
      rw [wins, ← wordAt_succ, ← wordAt_succ] at *
      rw [h, show n + 3 - 2 = n + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
      rw [show n + 2 - 2 = n by omega]
      congr 1
      · simp only [winCode, Nat.cast_zero, add_zero]
        rw [show j + 1 + 1 = j + 2 by ring]
      · refine List.map_congr_left fun r _ => ?_
        simp only [Function.comp_apply, Nat.cast_succ]
        congr 1; ring

theorem two_rowAt (y : Config) (i j : ℤ) : two (rowAt y i j) 1 = two (rowAt y (i + 1) j) 0 := by
  rw [rowAt_eq_r6, rowAt_eq_r6]
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := nb_r6 (bit_le_one (y (i, j))) (bit_le_one (y (i + 1, j)))
    (bit_le_one (y (i + 2, j))) (bit_le_one (life y (i, j))) (bit_le_one (life y (i + 1, j)))
    (bit_le_one (life y (i + 2, j)))
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := nb_r6 (bit_le_one (y (i + 1, j))) (bit_le_one (y (i + 1 + 1, j)))
    (bit_le_one (y (i + 1 + 2, j))) (bit_le_one (life y (i + 1, j)))
    (bit_le_one (life y (i + 1 + 1, j))) (bit_le_one (life y (i + 1 + 2, j)))
  unfold two
  rw [a1, a2, a4, a5, b0, b1, b3, b4]
  have e : (i + 1 + 1 : ℤ) = i + 2 := by ring
  rw [e]

theorem keyR_wordAt (y : Config) (k : ℕ) (i j : ℤ) :
    keyR (wordAt y k i j) = keyL (wordAt y k (i + 1) j) := by
  unfold keyR keyL wordAt
  rw [List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => two_rowAt y i _

theorem keyT_wordAt (y : Config) (k : ℕ) (i j : ℤ) :
    keyT (wordAt y k i j) = keyB (wordAt y k i (j + 1)) := by
  unfold keyT keyB
  cases k with
  | zero => rfl
  | succ n => rw [wordAt_succ, List.tail_cons, wordAt_dropLast]

theorem list_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

theorem Fz_wordAt (zq : ℕ → ℤ) (y : Config) (k : ℕ) (i j : ℤ) :
    Fz zq (wordAt y k i j) = ∑ jj ∈ range (k - 2),
      (zq (winCode y i (j + jj)) - zq (rho (winCode y i (j + jj)))) := by
  unfold Fz
  rw [wins_wordAt, List.map_map]
  exact list_sum_range _ _

theorem wins_all (allowed : ℕ → Bool) (y : Config) (hy : ∀ i j, allowed (winCode y i j) = true)
    (k : ℕ) (i j : ℤ) : (wins (wordAt y k i j)).all allowed = true := by
  rw [wins_wordAt, List.all_eq_true]
  intro s hs
  simp only [List.mem_map] at hs
  obtain ⟨jj, _, rfl⟩ := hs
  exact hy _ _

theorem wordAt_getD (y : Config) (k : ℕ) (i j : ℤ) {m : ℕ} (hm : m < k) :
    (wordAt y k i j).getD m 0 = rowAt y i (j + m) := by
  simp [wordAt, List.getD_eq_getElem?_getD, hm]

/-- Live cell-phases at a cell, over both generations. -/
def cs (y : Config) (i j : ℤ) : ℝ := ((bit (y (i, j)) + bit (life y (i, j)) : ℕ) : ℝ)

theorem cs_nonneg (y : Config) (i j : ℤ) : 0 ≤ cs y i j := Nat.cast_nonneg _

theorem cs_le (y : Config) (i j : ℤ) : cs y i j ≤ 2 := by
  unfold cs
  have := bit_le_one (y (i, j)); have := bit_le_one (life y (i, j))
  exact_mod_cast (by omega : bit (y (i, j)) + bit (life y (i, j)) ≤ 2)

theorem abs_cs_le (y : Config) (i j : ℤ) : |cs y i j| ≤ 2 := by
  rw [abs_of_nonneg (cs_nonneg y i j)]; exact cs_le y i j

theorem pc_rowAt (y : Config) (i j : ℤ) :
    (pc (rowAt y i j) : ℝ) = cs y i j + cs y (i + 1) j + cs y (i + 2) j := by
  rw [rowAt_eq_r6]
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := nb_r6 (bit_le_one (y (i, j))) (bit_le_one (y (i + 1, j)))
    (bit_le_one (y (i + 2, j))) (bit_le_one (life y (i, j))) (bit_le_one (life y (i + 1, j)))
    (bit_le_one (life y (i + 2, j)))
  unfold pc cs
  rw [a0, a1, a2, a3, a4, a5]
  push_cast; ring

/-! ## Bounds on keys and codes -/

theorem nb_lt (n b : ℕ) : nb n b < 2 := Nat.mod_lt _ (by norm_num)

theorem pack_lt (m : ℕ) : ∀ l : List ℕ, (∀ r ∈ l, r < 2 ^ m) → pack m l < 2 ^ (m * l.length)
  | [], _ => by simp [pack]
  | r :: rs, h => by
    have hr := h r (by simp)
    have ih := pack_lt m rs fun q hq => h q (by simp [hq])
    simp only [pack, List.length_cons]
    rw [show m * (rs.length + 1) = m + m * rs.length by ring, pow_add]
    have : pack m rs + 1 ≤ 2 ^ (m * rs.length) := ih
    nlinarith

theorem two_lt (r o : ℕ) : two r o < 2 ^ 4 := by
  unfold two
  have := nb_lt r o; have := nb_lt r (o + 1); have := nb_lt r (3 + o); have := nb_lt r (4 + o)
  norm_num; omega

theorem keyL_lt (w : List ℕ) : keyL w < 2 ^ (4 * w.length) := by
  unfold keyL
  have := pack_lt 4 (w.map fun r => two r 0) (by
    intro q hq; simp only [List.mem_map] at hq; obtain ⟨r, _, rfl⟩ := hq; exact two_lt r 0)
  simpa using this

theorem keyB_lt (w : List ℕ) (hw : ∀ r ∈ w, r < 64) : keyB w < 2 ^ (6 * w.length) := by
  unfold keyB
  have h := pack_lt 6 w.dropLast (fun r hr => by
    have := hw r (List.mem_of_mem_dropLast hr); norm_num; exact this)
  calc pack 6 w.dropLast < 2 ^ (6 * w.dropLast.length) := h
    _ ≤ 2 ^ (6 * w.length) := Nat.pow_le_pow_right (by norm_num) (by simp)

theorem code3_lt (a b c : ℕ) : code3 a b c < 2 ^ 18 := by unfold code3; norm_num; omega

theorem rho_lt (s : ℕ) : rho s < 2 ^ 18 := by
  rw [rho_eq_fast]; unfold rhoFast
  have := nb_lt s 0; have := nb_lt s 1; have := nb_lt s 2; have := nb_lt s 3; have := nb_lt s 4
  have := nb_lt s 5; have := nb_lt s 6; have := nb_lt s 7; have := nb_lt s 8; have := nb_lt s 9
  have := nb_lt s 10; have := nb_lt s 11; have := nb_lt s 12; have := nb_lt s 13; have := nb_lt s 14
  have := nb_lt s 15; have := nb_lt s 16; have := nb_lt s 17
  norm_num; omega

/-- A bound for the values of an integer function below `2 ^ m`. -/
def bnd (h : ℕ → ℤ) (m : ℕ) : ℝ := ∑ q ∈ range (2 ^ m), |(h q : ℝ)|

theorem abs_le_bnd (h : ℕ → ℤ) {m q : ℕ} (hq : q < 2 ^ m) : |(h q : ℝ)| ≤ bnd h m :=
  single_le_sum (f := fun q => |(h q : ℝ)|) (fun _ _ => abs_nonneg _) (mem_range.mpr hq)

theorem bnd_nonneg (h : ℕ → ℤ) (m : ℕ) : 0 ≤ bnd h m := sum_nonneg fun _ _ => abs_nonneg _

/-! ## Sums over boxes -/

/-- The sum of `f` over the `n × n` positions with lower-left corner `(X, Y)`. -/
def S2 (f : ℤ → ℤ → ℝ) (X Y : ℤ) (n : ℕ) : ℝ := ∑ a ∈ range n, ∑ b ∈ range n, f (X + a) (Y + b)

theorem shift_nat (f : ℤ → ℝ) (M : ℝ) (hf : ∀ z, |f z| ≤ M) (X : ℤ) (n : ℕ) : ∀ t : ℕ,
    |∑ a ∈ range n, f (X + t + a) - ∑ a ∈ range n, f (X + a)| ≤ 2 * t * M
  | 0 => by simp
  | t + 1 => by
    have ih := shift_nat f M hf X n t
    have hs : ∑ a ∈ range n, f (X + ↑(t + 1) + a) - ∑ a ∈ range n, f (X + t + a) =
        f (X + t + n) - f (X + t) := by
      have := sum_range_sub (fun a : ℕ => f (X + t + a)) n
      simp only [Nat.cast_succ, Nat.cast_zero, add_zero] at this ⊢
      rw [← this, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      congr 2; ring
    have h1 := hf (X + t + n); have h2 := hf (X + t)
    calc |∑ a ∈ range n, f (X + ↑(t + 1) + a) - ∑ a ∈ range n, f (X + a)|
        = |(f (X + t + n) - f (X + t)) + (∑ a ∈ range n, f (X + t + a) - ∑ a ∈ range n, f (X + a))| := by
          rw [← hs]; ring_nf
      _ ≤ |f (X + t + n) - f (X + t)| + |∑ a ∈ range n, f (X + t + a) - ∑ a ∈ range n, f (X + a)| :=
          abs_add_le _ _
      _ ≤ (|f (X + t + n)| + |f (X + t)|) + 2 * t * M := by gcongr; exact abs_sub _ _
      _ ≤ 2 * ↑(t + 1) * M := by push_cast; linarith

theorem shift_int (f : ℤ → ℝ) (M : ℝ) (hf : ∀ z, |f z| ≤ M) (X s : ℤ) (n : ℕ) :
    |∑ a ∈ range n, f (X + s + a) - ∑ a ∈ range n, f (X + a)| ≤ 2 * |s| * M := by
  rcases le_or_gt 0 s with hs | hs
  · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    simpa using shift_nat f M hf X n t
  · obtain ⟨t, ht⟩ := Int.exists_eq_neg_ofNat hs.le
    have := shift_nat f M hf (X + s) n t
    rw [abs_sub_comm] at this
    rw [ht] at this ⊢
    have e : X + -↑t + ↑t = X := by ring
    rw [e] at this
    simpa [abs_neg] using this

theorem S2_shiftX (f : ℤ → ℤ → ℝ) (M : ℝ) (hf : ∀ i j, |f i j| ≤ M) (X Y s : ℤ) (n : ℕ) :
    |S2 f (X + s) Y n - S2 f X Y n| ≤ n * (2 * |s| * M) := by
  unfold S2
  have e1 : ∑ a ∈ range n, ∑ b ∈ range n, f (X + s + a) (Y + b) =
      ∑ b ∈ range n, ∑ a ∈ range n, f (X + s + a) (Y + b) := sum_comm
  have e2 : ∑ a ∈ range n, ∑ b ∈ range n, f (X + a) (Y + b) =
      ∑ b ∈ range n, ∑ a ∈ range n, f (X + a) (Y + b) := sum_comm
  rw [e1, e2, ← sum_sub_distrib]
  calc |∑ b ∈ range n, (∑ a ∈ range n, f (X + s + a) (Y + b) - ∑ a ∈ range n, f (X + a) (Y + b))|
      ≤ ∑ b ∈ range n, |∑ a ∈ range n, f (X + s + a) (Y + b) - ∑ a ∈ range n, f (X + a) (Y + b)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ range n, 2 * |s| * M :=
        sum_le_sum fun b _ => shift_int (fun i => f i (Y + b)) M (fun i => hf i _) X s n
    _ = n * (2 * |s| * M) := by simp

theorem S2_shiftY (f : ℤ → ℤ → ℝ) (M : ℝ) (hf : ∀ i j, |f i j| ≤ M) (X Y s : ℤ) (n : ℕ) :
    |S2 f X (Y + s) n - S2 f X Y n| ≤ n * (2 * |s| * M) := by
  unfold S2
  rw [← sum_sub_distrib]
  calc |∑ a ∈ range n, (∑ b ∈ range n, f (X + a) (Y + s + b) - ∑ b ∈ range n, f (X + a) (Y + b))|
      ≤ ∑ a ∈ range n, |∑ b ∈ range n, f (X + a) (Y + s + b) - ∑ b ∈ range n, f (X + a) (Y + b)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ range n, 2 * |s| * M :=
        sum_le_sum fun a _ => shift_int (fun j => f (X + a) j) M (fun j => hf _ j) Y s n
    _ = n * (2 * |s| * M) := by simp

theorem teleX (g : ℤ → ℤ → ℝ) (M : ℝ) (hg : ∀ i j, |g i j| ≤ M) (X Y : ℤ) (n : ℕ) :
    -(n * (2 * M)) ≤ S2 (fun i j => g (i + 1) j - g i j) X Y n := by
  have h : S2 (fun i j => g (i + 1) j - g i j) X Y n =
      ∑ b ∈ range n, (g (X + n) (Y + b) - g X (Y + b)) := by
    unfold S2
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have := sum_range_sub (fun a : ℕ => g (X + a) (Y + b)) n
    simp only [Nat.cast_succ, Nat.cast_zero, add_zero] at this
    rw [← this]
    refine sum_congr rfl fun a _ => ?_
    congr 2; ring
  rw [h]
  have : ∀ b ∈ range n, -(2 * M) ≤ g (X + n) (Y + b) - g X (Y + b) := fun b _ => by
    have h1 := hg (X + n) (Y + b); have h2 := hg X (Y + b)
    rw [abs_le] at h1 h2; linarith
  calc -(n * (2 * M)) = ∑ _b ∈ range n, -(2 * M) := by simp
    _ ≤ _ := sum_le_sum this

theorem teleY (g : ℤ → ℤ → ℝ) (M : ℝ) (hg : ∀ i j, |g i j| ≤ M) (X Y : ℤ) (n : ℕ) :
    -(n * (2 * M)) ≤ S2 (fun i j => g i (j + 1) - g i j) X Y n := by
  have h : S2 (fun i j => g i (j + 1) - g i j) X Y n =
      ∑ a ∈ range n, (g (X + a) (Y + n) - g (X + a) Y) := by
    unfold S2
    refine sum_congr rfl fun a _ => ?_
    have := sum_range_sub (fun b : ℕ => g (X + a) (Y + b)) n
    simp only [Nat.cast_succ, Nat.cast_zero, add_zero] at this
    rw [← this]
    refine sum_congr rfl fun b _ => ?_
    congr 2; ring
  rw [h]
  have : ∀ a ∈ range n, -(2 * M) ≤ g (X + a) (Y + n) - g (X + a) Y := fun a _ => by
    have h1 := hg (X + a) (Y + n); have h2 := hg (X + a) Y
    rw [abs_le] at h1 h2; linarith
  calc -(n * (2 * M)) = ∑ _a ∈ range n, -(2 * M) := by simp
    _ ≤ _ := sum_le_sum this

theorem S2_add (f g : ℤ → ℤ → ℝ) (X Y : ℤ) (n : ℕ) :
    S2 (fun i j => f i j + g i j) X Y n = S2 f X Y n + S2 g X Y n := by
  unfold S2; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => sum_add_distrib

theorem S2_div (f : ℤ → ℤ → ℝ) (d : ℝ) (X Y : ℤ) (n : ℕ) :
    S2 (fun i j => f i j / d) X Y n = S2 f X Y n / d := by
  unfold S2; rw [sum_div]; exact sum_congr rfl fun _ _ => (sum_div _ _ _).symm

theorem S2_le (f g : ℤ → ℤ → ℝ) (h : ∀ i j, f i j ≤ g i j) (X Y : ℤ) (n : ℕ) :
    S2 f X Y n ≤ S2 g X Y n := sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _

theorem S2_const (c : ℝ) (X Y : ℤ) (n : ℕ) : S2 (fun _ _ => c) X Y n = n ^ 2 * c := by
  simp [S2]; ring

theorem S2_sum (s : Finset ℕ) (F : ℕ → ℤ → ℤ → ℝ) (X Y : ℤ) (n : ℕ) :
    S2 (fun i j => ∑ jj ∈ s, F jj i j) X Y n = ∑ jj ∈ s, S2 (F jj) X Y n := by
  unfold S2
  calc _ = ∑ a ∈ range n, ∑ jj ∈ s, ∑ b ∈ range n, F jj (X + a) (Y + b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm

theorem S2_sub (f g : ℤ → ℤ → ℝ) (X Y : ℤ) (n : ℕ) :
    S2 (fun i j => f i j - g i j) X Y n = S2 f X Y n - S2 g X Y n := by
  unfold S2; simp only [sum_sub_distrib]

theorem S2_reindex (f : ℤ → ℤ → ℝ) (X Y dX dY : ℤ) (n : ℕ) :
    S2 (fun i j => f (i + dX) (j + dY)) X Y n = S2 f (X + dX) (Y + dY) n := by
  unfold S2; refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_; congr 1 <;> ring

/-- Cell sums of the rotated configuration. -/
theorem S2_cs_rotC (z : Config) (A B : ℤ) (n : ℕ) :
    S2 (cs (rotC z)) A B n = S2 (cs z) (-B - n + 1) A n := by
  have hc : ∀ i j, cs (rotC z) i j = cs z (-j) i := fun i j => by
    simp only [cs, life_rotC, rotC_apply]
  unfold S2
  simp only [hc]
  rw [sum_comm, ← sum_range_reflect]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
  have ha' := mem_range.mp ha
  congr 1
  push_cast [Nat.sub_sub, Nat.cast_sub (by omega : 1 + a ≤ n)]
  ring

/-- The rotation term reads the windows of the rotated configuration. -/
theorem S2_rho (zq : ℕ → ℤ) (y : Config) (X Y : ℤ) (n : ℕ) :
    S2 (fun i j => (zq (rho (winCode y i j)) : ℝ)) X Y n =
      S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) Y (-X - n - 1) n := by
  have hw : ∀ i j, rho (winCode y i j) = winCode (rotC y) j (-i - 2) := fun i j => by
    rw [winCode_rotC]; congr 2; ring
  unfold S2
  simp only [hw]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_range_reflect]
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_range.mp ha
  congr 3
  push_cast [Nat.sub_sub, Nat.cast_sub (by omega : 1 + a ≤ n)]
  ring

theorem S2_cs_live (z : Config) (v : ℤ × ℤ) (n : ℕ) :
    S2 (cs z) v.1 v.2 n = (liveCount z (_root_.box v n) : ℝ) + liveCount (life z) (_root_.box v n) := by
  rw [liveCount_box, liveCount_box, ← sum_add_distrib]
  unfold S2
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold cs bit
  split_ifs <;> norm_num

theorem S2_cs_shift (z : Config) (X Y dX dY : ℤ) (n : ℕ) :
    S2 (cs z) X Y n - n * (4 * (|dX| + |dY|)) ≤ S2 (cs z) (X + dX) (Y + dY) n := by
  have h1 := S2_shiftX (cs z) 2 (abs_cs_le z) X (Y + dY) dX n
  have h2 := S2_shiftY (cs z) 2 (abs_cs_le z) X Y dY n
  rw [abs_le] at h1 h2
  nlinarith

section Certificate

variable {k : ℕ} {allowed : ℕ → Bool} {hH hV zq : ℕ → ℤ} {D cn cd : ℕ}

theorem word_ineq (hok : ThinCoupledOK k allowed hH hV zq D cn cd) (hD : 0 < D) (hcd : 0 < cd)
    (w : List ℕ) (hl : w.length = k) (hw : ∀ r ∈ w, r < 64) (ha : (wins w).all allowed = true) :
    (midSum k w : ℝ) / 12 + (((hH (keyR w) : ℝ) - hH (keyL w)) + ((hV (keyT w) : ℝ) - hV (keyB w))
      + (Fz zq w : ℝ)) / D ≤ (cn : ℝ) / cd := by
  have h := hok w hl hw ha
  have h' : (midSum k w : ℝ) * D * cd + 12 * cd * (((hH (keyR w) : ℝ) - hH (keyL w)) +
      ((hV (keyT w) : ℝ) - hV (keyB w)) + (Fz zq w : ℝ)) ≤ 12 * D * cn := by
    have := (Int.cast_le (R := ℝ)).mpr h
    push_cast at this; linarith
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hcd' : (0 : ℝ) < cd := by exact_mod_cast hcd
  rw [div_add_div _ _ (by norm_num) hD'.ne', div_le_div_iff₀ (by positivity) hcd']
  nlinarith

/-- The certificate summed over an `n × n` box of word positions. -/
theorem config_ineq (hok : ThinCoupledOK k allowed hH hV zq D cn cd) (hD : 0 < D) (hcd : 0 < cd)
    (y : Config) (hy : ∀ i j, allowed (winCode y i j) = true) (X Y : ℤ) (n : ℕ) :
    S2 (fun i j => (midSum k (wordAt y k i j) : ℝ) / 12) X Y n +
      (S2 (fun i j => (hH (keyL (wordAt y k (i + 1) j)) : ℝ) - hH (keyL (wordAt y k i j))) X Y n +
        S2 (fun i j => (hV (keyB (wordAt y k i (j + 1))) : ℝ) - hV (keyB (wordAt y k i j))) X Y n +
        S2 (fun i j => (Fz zq (wordAt y k i j) : ℝ)) X Y n) / D ≤ n ^ 2 * ((cn : ℝ) / cd) := by
  rw [← S2_add, ← S2_add, ← S2_div, ← S2_add, ← S2_const]
  refine S2_le _ _ (fun i j => ?_) X Y n
  have := word_ineq hok hD hcd (wordAt y k i j) (wordAt_length y k i j) (wordAt_lt y k i j)
    (wins_all allowed y hy k i j)
  rw [keyR_wordAt, keyT_wordAt] at this
  exact this

theorem midSum_bound (hk : 3 ≤ k) (y : Config) (X Y : ℤ) (n : ℕ) :
    S2 (cs y) X (Y + (k / 2 : ℕ)) n / 2 - 4 * n ≤
      S2 (fun i j => (midSum k (wordAt y k i j) : ℝ) / 12) X Y n := by
  have hhk : k / 2 < k := by omega
  have hh1 : k / 2 - 1 < k := by omega
  have row3 : ∀ e : ℤ, 3 * S2 (cs y) X (Y + e) n - n * 12 ≤
      S2 (fun i j => (pc (rowAt y i (j + e)) : ℝ)) X Y n := by
    intro e
    have hp : (fun i j => (pc (rowAt y i (j + e)) : ℝ)) =
        fun i j => cs y (i + 0) (j + e) + cs y (i + 1) (j + e) + cs y (i + 2) (j + e) := by
      funext i j; rw [pc_rowAt]; simp
    rw [hp, S2_add, S2_add, S2_reindex, S2_reindex, S2_reindex]
    have h1 := S2_shiftX (cs y) 2 (abs_cs_le y) X (Y + e) 1 n
    have h2 := S2_shiftX (cs y) 2 (abs_cs_le y) X (Y + e) 2 n
    rw [abs_le] at h1 h2
    simp only [add_zero] at *
    norm_num at h1 h2
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.even_or_odd k with he | ho
  · -- even height: the two middle rows k/2 - 1 and k/2
    have hk2 : k % 2 ≠ 1 := by rcases he with ⟨m, hm⟩; omega
    have hs : (fun i j => (midSum k (wordAt y k i j) : ℝ) / 12) =
        fun i j => ((pc (rowAt y i (j + (k / 2 - 1 : ℕ))) : ℝ) +
          (pc (rowAt y i (j + (k / 2 : ℕ))) : ℝ)) / 12 := by
      funext i j
      simp only [midSum, hk2, ite_false, wordAt_getD y k i j hhk, wordAt_getD y k i j hh1]
      push_cast; ring
    rw [hs, S2_div, S2_add]
    have r1 := row3 ((k / 2 - 1 : ℕ) : ℤ)
    have r2 := row3 ((k / 2 : ℕ) : ℤ)
    have hsh := S2_shiftY (cs y) 2 (abs_cs_le y) X (Y + ((k / 2 : ℕ) : ℤ)) (-1) n
    rw [abs_le] at hsh
    have e1 : Y + ((k / 2 - 1 : ℕ) : ℤ) = Y + ((k / 2 : ℕ) : ℤ) + -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k / 2)]; ring
    rw [e1] at r1
    simp only [show (|(-1 : ℤ)| : ℤ) = 1 by norm_num, Int.cast_one] at hsh
    linarith
  · -- odd height: the middle row k/2
    have hk2 : k % 2 = 1 := Nat.odd_iff.mp ho
    have hs : (fun i j => (midSum k (wordAt y k i j) : ℝ) / 12) =
        fun i j => (pc (rowAt y i (j + (k / 2 : ℕ))) : ℝ) / 6 := by
      funext i j
      simp only [midSum, hk2, ite_true, wordAt_getD y k i j hhk]
      push_cast; ring
    rw [hs, S2_div]
    have r2 := row3 ((k / 2 : ℕ) : ℤ)
    linarith

/-- The rotation term summed over a box: windows of `y` against windows of `rotC y`. -/
theorem Fz_S2 (y : Config) (X Y : ℤ) (n : ℕ) :
    S2 (fun i j => (Fz zq (wordAt y k i j) : ℝ)) X Y n = ∑ jj ∈ range (k - 2),
      (S2 (fun i j => (zq (winCode y i j) : ℝ)) X (Y + jj) n -
        S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) (Y + jj) (-X - n - 1) n) := by
  have hF : ∀ i j, (Fz zq (wordAt y k i j) : ℝ) = ∑ jj ∈ range (k - 2),
      ((zq (winCode y i (j + jj)) : ℝ) - zq (rho (winCode y i (j + jj)))) := fun i j => by
    rw [Fz_wordAt]; push_cast; rfl
  have hR : ∀ jj : ℕ, S2 (fun i j => (zq (rho (winCode y i (j + jj))) : ℝ)) X Y n =
      S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) (Y + jj) (-X - n - 1) n := fun jj => by
    rw [← S2_rho]
    have := S2_reindex (fun i j => (zq (rho (winCode y i j)) : ℝ)) X Y 0 jj n
    simp only [add_zero] at this
    exact this
  have hW : ∀ jj : ℕ, S2 (fun i j => (zq (winCode y i (j + jj)) : ℝ)) X Y n =
      S2 (fun i j => (zq (winCode y i j) : ℝ)) X (Y + jj) n := fun jj => by
    have := S2_reindex (fun i j => (zq (winCode y i j) : ℝ)) X Y 0 jj n
    simp only [add_zero] at this
    exact this
  have hfun : (fun i j => (Fz zq (wordAt y k i j) : ℝ)) = fun i j => ∑ jj ∈ range (k - 2),
      ((fun (jj : ℕ) i j => ((zq (winCode y i (j + jj)) : ℤ) : ℝ)) jj i j -
        (fun (jj : ℕ) i j => ((zq (rho (winCode y i (j + jj))) : ℤ) : ℝ)) jj i j) := by
    funext i j; exact hF i j
  rw [hfun, S2_sum]
  refine sum_congr rfl fun jj _ => ?_
  rw [S2_sub, hW, hR]

theorem Fz_lower (y : Config) (X Y : ℤ) (n : ℕ) :
    (k - 2 : ℕ) * (S2 (fun i j => (zq (winCode y i j) : ℝ)) X Y n -
        S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) Y (-X - n - 1) n) - n * (4 * k ^ 2 * bnd zq 18)
      ≤ ∑ jj ∈ range (k - 2),
        (S2 (fun i j => (zq (winCode y i j) : ℝ)) X (Y + jj) n -
          S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) (Y + jj) (-X - n - 1) n) := by
  set M := bnd zq 18
  have hM : ∀ (z : Config) i j, |(zq (winCode z i j) : ℝ)| ≤ M := fun z i j =>
    abs_le_bnd zq (code3_lt _ _ _)
  have hM0 : 0 ≤ M := bnd_nonneg zq 18
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have term : ∀ jj ∈ range (k - 2),
      (S2 (fun i j => (zq (winCode y i j) : ℝ)) X Y n -
        S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) Y (-X - n - 1) n) - n * (4 * k * M) ≤
      S2 (fun i j => (zq (winCode y i j) : ℝ)) X (Y + jj) n -
        S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) (Y + jj) (-X - n - 1) n := by
    intro jj hjj
    have hj : (jj : ℝ) ≤ k := by have := mem_range.mp hjj; exact_mod_cast (by omega : jj ≤ k)
    have h1 := S2_shiftY (fun i j => (zq (winCode y i j) : ℝ)) M (hM y) X Y jj n
    have h2 := S2_shiftX (fun i j => (zq (winCode (rotC y) i j) : ℝ)) M (hM (rotC y)) Y
      (-X - n - 1) jj n
    rw [abs_le] at h1 h2
    have e : ((|(jj : ℤ)| : ℤ) : ℝ) = jj := by simp
    rw [e] at h1 h2
    have hjm : (n : ℝ) * (2 * jj * M) ≤ n * (2 * k * M) := by gcongr
    nlinarith
  calc (k - 2 : ℕ) * (S2 (fun i j => (zq (winCode y i j) : ℝ)) X Y n -
        S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) Y (-X - n - 1) n) - n * (4 * k ^ 2 * M)
      ≤ ∑ _jj ∈ range (k - 2), ((S2 (fun i j => (zq (winCode y i j) : ℝ)) X Y n -
        S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) Y (-X - n - 1) n) - n * (4 * k * M)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have hk2 : ((k - 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 2
        have : ((k - 2 : ℕ) : ℝ) * (n * (4 * k * M)) ≤ n * (4 * k ^ 2 * M) := by
          have : 0 ≤ (n : ℝ) * (4 * k * M) := by positivity
          nlinarith
        nlinarith
    _ ≤ _ := sum_le_sum term

theorem allowed_rotC (hrot : ∀ s, allowed (rho s) = allowed s) (y : Config)
    (hy : ∀ i j, allowed (winCode y i j) = true) : ∀ i j, allowed (winCode (rotC y) i j) = true :=
  fun i j => by rw [winCode_rotC, hrot]; exact hy _ _

/-- One configuration: the certificate over an `n × n` box, with every term bounded except the
rotation sums. -/
theorem one_config (hk : 3 ≤ k) (hD : 0 < D) (hcd : 0 < cd)
    (hok : ThinCoupledOK k allowed hH hV zq D cn cd)
    (y : Config) (hy : ∀ i j, allowed (winCode y i j) = true) (X Y : ℤ) (n : ℕ) :
    S2 (cs y) X (Y + (k / 2 : ℕ)) n / 2 - 4 * n -
      (n * (2 * bnd hH (4 * k)) + n * (2 * bnd hV (6 * k)) + n * (4 * k ^ 2 * bnd zq 18)) / D +
      (k - 2 : ℕ) * (S2 (fun i j => (zq (winCode y i j) : ℝ)) X Y n -
        S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) Y (-X - n - 1) n) / D
      ≤ n ^ 2 * ((cn : ℝ) / cd) := by
  have hci := config_ineq hok hD hcd y hy X Y n
  have hmid := midSum_bound hk y X Y n
  have hHb := teleX (fun i j => (hH (keyL (wordAt y k i j)) : ℝ)) (bnd hH (4 * k))
    (fun i j => abs_le_bnd hH (by have := keyL_lt (wordAt y k i j); rwa [wordAt_length] at this)) X Y n
  have hVb := teleY (fun i j => (hV (keyB (wordAt y k i j)) : ℝ)) (bnd hV (6 * k))
    (fun i j => abs_le_bnd hV (by
      have := keyB_lt (wordAt y k i j) (wordAt_lt y k i j); rwa [wordAt_length] at this)) X Y n
  have hFz := Fz_lower (zq := zq) (k := k) y X Y n
  rw [← Fz_S2] at hFz
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have key : (-(n * (2 * bnd hH (4 * k))) + -(n * (2 * bnd hV (6 * k))) +
      ((k - 2 : ℕ) * (S2 (fun i j => (zq (winCode y i j) : ℝ)) X Y n -
        S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) Y (-X - n - 1) n) -
        n * (4 * k ^ 2 * bnd zq 18))) / D ≤
      (S2 (fun i j => (hH (keyL (wordAt y k (i + 1) j)) : ℝ) - hH (keyL (wordAt y k i j))) X Y n +
        S2 (fun i j => (hV (keyB (wordAt y k i (j + 1))) : ℝ) - hV (keyB (wordAt y k i j))) X Y n +
        S2 (fun i j => (Fz zq (wordAt y k i j) : ℝ)) X Y n) / D := by
    apply div_le_div_of_nonneg_right _ hD'.le
    linarith
  have expand : (-(n * (2 * bnd hH (4 * k))) + -(n * (2 * bnd hV (6 * k))) +
      ((k - 2 : ℕ) * (S2 (fun i j => (zq (winCode y i j) : ℝ)) X Y n -
        S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) Y (-X - n - 1) n) -
        n * (4 * k ^ 2 * bnd zq 18))) / D =
      -((n * (2 * bnd hH (4 * k)) + n * (2 * bnd hV (6 * k)) + n * (4 * k ^ 2 * bnd zq 18)) / D) +
      (k - 2 : ℕ) * (S2 (fun i j => (zq (winCode y i j) : ℝ)) X Y n -
        S2 (fun i j => (zq (winCode (rotC y) i j) : ℝ)) Y (-X - n - 1) n) / D := by
    field_simp; ring
  rw [expand] at key
  linarith

/-- The rotation sums: `zq` over the windows of `z` in an `n × n` box. -/
def Zf (zq : ℕ → ℤ) (n : ℕ) (z : Config) (X Y : ℤ) : ℝ := S2 (fun i j => (zq (winCode z i j) : ℝ)) X Y n

/-- The error constant of one configuration. -/
noncomputable def errC (k : ℕ) (hH hV zq : ℕ → ℤ) (D : ℕ) : ℝ :=
  (2 * bnd hH (4 * k) + 2 * bnd hV (6 * k) + 4 * k ^ 2 * bnd zq 18) / D

theorem errC_nonneg (k : ℕ) (hH hV zq : ℕ → ℤ) (D : ℕ) : 0 ≤ errC k hH hV zq D := by
  unfold errC
  have := bnd_nonneg hH (4 * k); have := bnd_nonneg hV (6 * k); have := bnd_nonneg zq 18
  positivity

theorem one_config' (hk : 3 ≤ k) (hD : 0 < D) (hcd : 0 < cd)
    (hok : ThinCoupledOK k allowed hH hV zq D cn cd)
    (y : Config) (hy : ∀ i j, allowed (winCode y i j) = true) (X Y : ℤ) (n : ℕ) :
    S2 (cs y) X (Y + (k / 2 : ℕ)) n / 2 - 4 * n - n * errC k hH hV zq D +
      (k - 2 : ℕ) * (Zf zq n y X Y - Zf zq n (rotC y) Y (-X - n - 1)) / D
      ≤ n ^ 2 * ((cn : ℝ) / cd) := by
  have h := one_config hk hD hcd hok y hy X Y n
  have e : (n * (2 * bnd hH (4 * k)) + n * (2 * bnd hV (6 * k)) + n * (4 * k ^ 2 * bnd zq 18)) / D =
      n * errC k hH hV zq D := by unfold errC; ring
  rw [e] at h
  exact h

/-- **Soundness of coupled thin-window certificates.**  If the finite condition
`ThinCoupledOK k allowed hH hV zq D cn cd` holds (height `k ≥ 3`, `D, cd > 0`) and `allowed` is
closed under the rotation `rho`, then every configuration whose 3×3 pair windows (read off `x` and
`life x`) are all allowed has phase-averaged density at most `cn / cd` over its two generations.
The rotation terms cancel after summing the certificate over the four rotations of `x`. -/
theorem thinCoupled_sound (hk : 3 ≤ k) (hD : 0 < D) (hcd : 0 < cd)
    (hrot : ∀ s, allowed (rho s) = allowed s)
    (hok : ThinCoupledOK k allowed hH hV zq D cn cd)
    (x : Config) (hx : ∀ i j, allowed (winCode x i j) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ (cn : ℝ) / cd + ε := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hE0n := errC_nonneg k hH hV zq D
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (2 * k + 4) + 16 + 4 * errC k hH hV zq D := ⟨_, rfl⟩
  have hKn : 0 ≤ K := by rw [hK]; positivity
  intro ε hε
  refine ⟨⌈K / (4 * ε)⌉₊ + 1, fun n hn v => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnK : K / (4 * ε) < n := by
    have := Nat.le_ceil (K / (4 * ε))
    have : ((⌈K / (4 * ε)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  have a1 := allowed_rotC hrot x hx
  have a2 := allowed_rotC hrot (rotC x) a1
  have a3 := allowed_rotC hrot (rotC (rotC x)) a2
  obtain ⟨hz, hhz⟩ : ∃ hz : ℤ, hz = ((k / 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hz1 : 1 ≤ hz := by rw [hhz]; exact_mod_cast (by omega : 1 ≤ k / 2)
  have hzk : 2 * hz ≤ k := by rw [hhz]; exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
  obtain ⟨X0, hX0⟩ : ∃ X0 : ℤ, X0 = v.1 := ⟨_, rfl⟩
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : ℤ, Y0 = v.2 - hz := ⟨_, rfl⟩
  -- the four configurations, with boxes chained by (X, Y) ↦ (Y, -X - n - 1)
  have P0 := one_config' hk hD hcd hok x hx X0 Y0 n
  have P1 := one_config' hk hD hcd hok (rotC x) a1 Y0 (-X0 - n - 1) n
  have P2 := one_config' hk hD hcd hok (rotC (rotC x)) a2 (-X0 - n - 1) (-Y0 - n - 1) n
  have P3 := one_config' hk hD hcd hok (rotC (rotC (rotC x))) a3 (-Y0 - n - 1)
    (-(-X0 - n - 1) - n - 1) n
  have hZ4 : Zf zq n (rotC (rotC (rotC (rotC x)))) (-(-X0 - n - 1) - n - 1)
      (-(-Y0 - n - 1) - n - 1) = Zf zq n x X0 Y0 := by
    rw [rotC_rotC_rotC_rotC]; congr 1 <;> ring
  rw [hZ4] at P3
  -- live cell-phases of the four boxes against the box at `v`
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = S2 (cs x) v.1 v.2 n := ⟨_, rfl⟩
  have bnd4 : ∀ dX dY : ℤ, |dX| + |dY| ≤ 2 * k + 4 →
      L - n * (4 * (2 * k + 4)) ≤ S2 (cs x) (v.1 + dX) (v.2 + dY) n := by
    intro dX dY hd
    have h := S2_cs_shift x v.1 v.2 dX dY n
    have hd' : ((|dX| : ℤ) : ℝ) + ((|dY| : ℤ) : ℝ) ≤ 2 * k + 4 := by exact_mod_cast hd
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := mul_le_mul_of_nonneg_left hd' hn0
    rw [hL]; nlinarith
  have ab : |2 - hz| ≤ hz + 2 := abs_le.mpr ⟨by omega, by omega⟩
  have ab2 : |2 - 2 * hz| ≤ 2 * hz + 2 := abs_le.mpr ⟨by omega, by omega⟩
  have abz : |-hz| = hz := by rw [abs_neg]; exact abs_of_pos (by omega)
  have abz' : |hz| = hz := abs_of_pos (by omega)
  have ab22 : |(2 : ℤ)| = 2 := by norm_num
  have hL0 : S2 (cs x) X0 (Y0 + (k / 2 : ℕ)) n = L := by
    rw [hL, hX0, hY0, ← hhz]; congr 1; ring
  have hL1 : L - n * (4 * (2 * k + 4)) ≤ S2 (cs (rotC x)) Y0 (-X0 - n - 1 + (k / 2 : ℕ)) n := by
    rw [S2_cs_rotC]
    have e : S2 (cs x) (-(-X0 - n - 1 + ((k / 2 : ℕ) : ℤ)) - n + 1) Y0 n =
        S2 (cs x) (v.1 + (2 - hz)) (v.2 + -hz) n := by
      rw [hX0, hY0, ← hhz]; congr 1 <;> ring
    rw [e]
    exact bnd4 _ _ (by omega)
  have hL2 : L - n * (4 * (2 * k + 4)) ≤
      S2 (cs (rotC (rotC x))) (-X0 - n - 1) (-Y0 - n - 1 + (k / 2 : ℕ)) n := by
    rw [S2_cs_rotC, S2_cs_rotC]
    have e : S2 (cs x) (-(-X0 - n - 1) - n + 1) (-(-Y0 - n - 1 + ((k / 2 : ℕ) : ℤ)) - n + 1) n =
        S2 (cs x) (v.1 + 2) (v.2 + (2 - 2 * hz)) n := by
      rw [hX0, hY0, ← hhz]; congr 1 <;> ring
    rw [e]
    exact bnd4 _ _ (by omega)
  have hL3 : L - n * (4 * (2 * k + 4)) ≤
      S2 (cs (rotC (rotC (rotC x)))) (-Y0 - n - 1) (-(-X0 - n - 1) - n - 1 + (k / 2 : ℕ)) n := by
    rw [S2_cs_rotC, S2_cs_rotC, S2_cs_rotC]
    have e : S2 (cs x) (-(-(-(-X0 - n - 1) - n - 1 + ((k / 2 : ℕ) : ℤ)) - n + 1) - n + 1)
        (-(-Y0 - n - 1) - n + 1) n = S2 (cs x) (v.1 + hz) (v.2 + (2 - hz)) n := by
      rw [hX0, hY0, ← hhz]; congr 1 <;> ring
    rw [e]
    exact bnd4 _ _ (by omega)
  rw [hL0] at P0
  -- the rotation terms telescope
  have tele : ((k - 2 : ℕ) : ℝ) * (Zf zq n x X0 Y0 - Zf zq n (rotC x) Y0 (-X0 - n - 1)) / D +
      ((k - 2 : ℕ) : ℝ) * (Zf zq n (rotC x) Y0 (-X0 - n - 1) -
        Zf zq n (rotC (rotC x)) (-X0 - n - 1) (-Y0 - n - 1)) / D +
      ((k - 2 : ℕ) : ℝ) * (Zf zq n (rotC (rotC x)) (-X0 - n - 1) (-Y0 - n - 1) -
        Zf zq n (rotC (rotC (rotC x))) (-Y0 - n - 1) (-(-X0 - n - 1) - n - 1)) / D +
      ((k - 2 : ℕ) : ℝ) * (Zf zq n (rotC (rotC (rotC x))) (-Y0 - n - 1) (-(-X0 - n - 1) - n - 1) -
        Zf zq n x X0 Y0) / D = 0 := by
    field_simp; ring
  have hsum : 2 * L - 6 * n * (2 * k + 4) - 16 * n - 4 * (n * errC k hH hV zq D) ≤
      4 * (n ^ 2 * ((cn : ℝ) / cd)) := by
    linarith
  -- the density
  have hdens : phaseAvgDensity x 2 v n = L / (2 * n ^ 2) := by
    unfold phaseAvgDensity
    rw [hL, S2_cs_live]
    simp [Finset.sum_range_succ]
  rw [hdens, div_le_iff₀ (by positivity)]
  have hKe : n * K / 2 ≤ 2 * n ^ 2 * ε := by
    rw [div_lt_iff₀ (by positivity)] at hnK
    nlinarith
  have hmain : L ≤ 2 * n ^ 2 * ((cn : ℝ) / cd) + n * K / 2 := by
    rw [hK]; nlinarith
  nlinarith

end Certificate

end ThinCoupled

/-! ## Sanity instance: the trivial certificate gives density ≤ 1 -/

namespace ThinCoupled

theorem pc_le_six (r : ℕ) : pc r ≤ 6 := by
  unfold pc
  have := nb_lt r 0; have := nb_lt r 1; have := nb_lt r 2
  have := nb_lt r 3; have := nb_lt r 4; have := nb_lt r 5
  omega

theorem trivialOK : ThinCoupledOK 3 (fun _ => true) (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 1 1 := by
  intro w _ _ _
  have hz : Fz (fun _ => 0) w = 0 := by unfold Fz; simp
  have hm : midSum 3 w ≤ 12 := by
    unfold midSum; simp only [show 3 % 2 = 1 by rfl, ite_true]
    have := pc_le_six (w.getD (3 / 2) 0); omega
  simp only [hz, sub_self, add_zero, mul_zero, Nat.cast_one, mul_one]
  exact_mod_cast hm

/-- Plumbing check: every configuration has density at most 1, from the trivial certificate. -/
theorem density_le_one_sanity (x : Config) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 + ε := by
  have h := thinCoupled_sound (k := 3) (allowed := fun _ => true) (hH := fun _ => 0)
    (hV := fun _ => 0) (zq := fun _ => 0) (D := 1) (cn := 1) (cd := 1) (by norm_num) (by norm_num)
    (by norm_num) (fun _ => rfl) trivialOK x (fun _ _ => rfl)
  simpa using h

end ThinCoupled
