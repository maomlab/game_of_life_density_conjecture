import GolDensity.StripValid

/-!
# Strip certificates over integer letter codes (ROADMAP task 0.3 / (L3) groundwork)

A finite check of a concrete certificate (L3) is easiest over the integer codes that
`gol_density.strips` uses: a column letter (rows `i - 1, i, i + 1`, both phases) is a number below
`64` with bit `(r + 1) + 3 t` for row offset `r ∈ {-1, 0, 1}` and phase `t`, and a row-pair letter
(rows `i - 1, i`) a number below `16` with bit `r + 2 t` for `r ∈ {0, 1}`.  This file defines the
codes of a configuration (`colCode`, `pairCode`), the code-level maps `top64`, `bot64`, `chi64`, and
proves that they agree with the configuration (`top64_colCode`, `bot64_colCode`, `chi64_colCode`).
Then `period2_density_of_code_cert` is the strip bound for a certificate over codes: its letter
types are `Fin 64` and `Fin 16`, so its edge conditions are decidable statements about finite types.
-/

namespace StripRegular

/-- `1` for `true`, `0` for `false`. -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> simp [b2n]

/-- The column-letter code of `x` at column `j`, row `i`. -/
def colCode (x : Config) (j i : ℤ) : Fin 64 :=
  ⟨b2n (x (j, i - 1)) + 2 * b2n (x (j, i)) + 4 * b2n (x (j, i + 1)) +
    8 * b2n (life x (j, i - 1)) + 16 * b2n (life x (j, i)) + 32 * b2n (life x (j, i + 1)), by
      have := b2n_le (x (j, i - 1)); have := b2n_le (x (j, i)); have := b2n_le (x (j, i + 1))
      have := b2n_le (life x (j, i - 1)); have := b2n_le (life x (j, i)); have := b2n_le (life x (j, i + 1))
      omega⟩

/-- The row-pair code of `x` at column `j` for the rows `i - 1, i`. -/
def pairCode (x : Config) (j i : ℤ) : Fin 16 :=
  ⟨b2n (x (j, i - 1)) + 2 * b2n (x (j, i)) + 4 * b2n (life x (j, i - 1)) + 8 * b2n (life x (j, i)), by
      have := b2n_le (x (j, i - 1)); have := b2n_le (x (j, i))
      have := b2n_le (life x (j, i - 1)); have := b2n_le (life x (j, i))
      omega⟩

/-- Bit `k` of a natural number. -/
def bitk (n k : ℕ) : ℕ := n / 2 ^ k % 2

/-- Upper row pair of a column-letter code (as `strips.top`). -/
def top64 (d : Fin 64) : Fin 16 :=
  ⟨bitk d 0 + 2 * bitk d 1 + 4 * bitk d 3 + 8 * bitk d 4, by
    have h : ∀ k, bitk d k ≤ 1 := fun k => by unfold bitk; omega
    have := h 0; have := h 1; have := h 3; have := h 4; omega⟩

/-- Lower row pair of a column-letter code (as `strips.bot`). -/
def bot64 (d : Fin 64) : Fin 16 :=
  ⟨bitk d 1 + 2 * bitk d 2 + 4 * bitk d 4 + 8 * bitk d 5, by
    have h : ∀ k, bitk d k ≤ 1 := fun k => by unfold bitk; omega
    have := h 1; have := h 2; have := h 4; have := h 5; omega⟩

/-- Excess of the middle cell of a column-letter code (as `strips.chi_of_letter`). -/
def chi64 (d : Fin 64) : ℤ :=
  if bitk d 1 = 1 ∧ bitk d 4 = 1 then 1 else if bitk d 1 = 0 ∧ bitk d 4 = 0 then -1 else 0

theorem top64_colCode (x : Config) (j i : ℤ) : top64 (colCode x j i) = pairCode x j i := by
  apply Fin.ext
  simp only [top64, colCode, pairCode, bitk]
  cases x (j, i - 1) <;> cases x (j, i) <;> cases x (j, i + 1) <;>
    cases life x (j, i - 1) <;> cases life x (j, i) <;> cases life x (j, i + 1) <;> simp [b2n]

theorem bot64_colCode (x : Config) (j i : ℤ) : bot64 (colCode x j i) = pairCode x j (i + 1) := by
  apply Fin.ext
  simp only [bot64, colCode, pairCode, bitk, add_sub_cancel_right]
  cases x (j, i - 1) <;> cases x (j, i) <;> cases x (j, i + 1) <;>
    cases life x (j, i - 1) <;> cases life x (j, i) <;> cases life x (j, i + 1) <;> simp [b2n]

theorem chi64_bits (a b c d e f : Bool) (h) :
    chi64 ⟨b2n a + 2 * b2n b + 4 * b2n c + 8 * b2n d + 16 * b2n e + 32 * b2n f, h⟩ =
      if b = true ∧ e = true then 1 else if b = false ∧ e = false then -1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [chi64, bitk, b2n]

theorem chi64_colCode (x : Config) (j i : ℤ) : chi64 (colCode x j i) = StripBound.excess x (j, i) := by
  unfold colCode StripBound.excess
  exact chi64_bits _ _ _ _ _ _ _

/-- The code certificate's potential of the strip `{a, …, a + w}` at row pair `(i - 1, i)`. -/
noncomputable def codePot {σ : Type*} (c : Cert (Fin 64) (Fin 16) σ) (x : Config) (w : ℕ) (a i : ℤ) : ℝ :=
  pot c.step c.s0 c.φ c.ψ (fun n => pairCode x (a - 1 + n) i) (w + 3)

end StripRegular

open StripRegular in
/-- **The strip bound for a certificate over letter codes.**  As `period2_density_of_regular_cert`,
with column letters `Fin 64` and row-pair letters `Fin 16` (the codes of `gol_density.strips`), so
that the edge conditions of `c` are statements about finite types. -/
theorem period2_density_of_code_cert {σ : Type*}
    (c : Cert (Fin 64) (Fin 16) σ)
    (hc : Edges c) (htop : c.top = top64) (hbot : c.bot = bot64) (hchi : ∀ d, c.chi d = (chi64 d : ℝ))
    (hC : 0 ≤ c.C) (hη : 0 ≤ c.η) (B : ℝ) (hφ : ∀ k a, |c.φ k a| ≤ B) (hψ : ∀ k, |c.ψ k| ≤ B)
    (x : Config) (hx : ∀ j i : ℤ, c.valid (colCode x (j - 1) i) (colCode x j i) (colCode x (j + 1) i))
    (w : ℕ) (halive : ∀ (a i : ℤ) (n : ℕ), n ≤ w + 3 →
      c.alive (run c.step c.s0 (fun m => pairCode x (a - 1 + m) i) n)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + (c.C + c.η * (w + 1)) / (2 * (w + 1 : ℕ)) + ε := by
  have hrow : ∀ a i : ℤ, ((∑ j ∈ Finset.Ico a (a + ((w + 1 : ℕ) : ℤ)), StripBound.excess x (j, i) : ℤ) : ℝ) ≤
      codePot c x w a (i + 1) - codePot c x w a i + (c.C + c.η * (w + 1)) := by
    intro a i
    have hv : ∀ j, 1 ≤ j → j ≤ w + 1 →
        c.valid (colCode x (a - 1 + ((j - 1 : ℕ) : ℤ)) i) (colCode x (a - 1 + (j : ℤ)) i)
          (colCode x (a - 1 + ((j + 1 : ℕ) : ℤ)) i) := by
      intro j hj _
      have := hx (a - 1 + (j : ℤ)) i
      have e1 : a - 1 + ((j - 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) - 1 := by push_cast [Nat.cast_sub hj]; ring
      have e2 : a - 1 + ((j + 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) + 1 := by push_cast; ring
      rw [e1, e2]; exact this
    have hal : ∀ n, n ≤ w + 3 →
        c.alive (run c.step c.s0 (c.top ∘ fun n : ℕ => colCode x (a - 1 + (n : ℤ)) i) n) ∧
        c.alive (run c.step c.s0 (c.bot ∘ fun n : ℕ => colCode x (a - 1 + (n : ℤ)) i) n) := by
      intro n hn
      have et : (c.top ∘ fun n : ℕ => colCode x (a - 1 + (n : ℤ)) i) =
          fun m : ℕ => pairCode x (a - 1 + (m : ℤ)) i := by
        funext m; simp [htop, top64_colCode]
      have eb : (c.bot ∘ fun n : ℕ => colCode x (a - 1 + (n : ℤ)) i) =
          fun m : ℕ => pairCode x (a - 1 + (m : ℤ)) (i + 1) := by
        funext m; simp [hbot, bot64_colCode]
      rw [et, eb]; exact ⟨halive a i n hn, halive a (i + 1) n hn⟩
    have hb := word_bound c (fun n => colCode x (a - 1 + n) i) hc w hv hal
    have hl : ∑ j ∈ Finset.Ico 1 (w + 2), (c.chi (colCode x (a - 1 + (j : ℤ)) i) - c.η) =
        ((∑ j ∈ Finset.Ico a (a + ((w + 1 : ℕ) : ℤ)), StripBound.excess x (j, i) : ℤ) : ℝ) -
          c.η * (w + 1) := by
      rw [Finset.sum_sub_distrib]
      simp only [hchi, chi64_colCode]
      rw [sum_reindex (fun j => (StripBound.excess x (j, i) : ℝ)) a w]
      push_cast; simp; ring
    have hp1 : pot c.step c.s0 c.φ c.ψ (c.bot ∘ fun n => colCode x (a - 1 + n) i) (w + 3) =
        codePot c x w a (i + 1) := by
      unfold codePot; congr 1; funext n; simp [hbot, bot64_colCode]
    have hp2 : pot c.step c.s0 c.φ c.ψ (c.top ∘ fun n => colCode x (a - 1 + n) i) (w + 3) =
        codePot c x w a i := by
      unfold codePot; congr 1; funext n; simp [htop, top64_colCode]
    rw [hl, hp1, hp2] at hb
    linarith
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hψ c.s0)
  exact period2_density_of_strip_potential x (w + 1) (by omega) (c.C + c.η * (w + 1))
    ((w + 3 + 1) * B) (by positivity) (codePot c x w)
    (fun a i => by
      have := abs_pot_le c.step c.s0 c.φ c.ψ (fun n => pairCode x (a - 1 + n) i) (w + 3) B hφ hψ
      unfold codePot; push_cast at this ⊢; linarith)
    hrow
