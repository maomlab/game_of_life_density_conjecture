import GolDensity.StripRegular

/-!
# Strip bounds with sparse defects: the block lemma (ROADMAP B.13(b))

The strip bound (L1, `period2_density_of_strip_potential`) needs the strip inequality
`∑ excess ≤ P a (i + 1) - P a i + C` for every strip `a` and every row `i`.  For a configuration
that has a few windows outside the certified window set, a regular certificate (L2) gives the
inequality only for the (strip, row) pairs whose windows are valid and whose row pairs keep the
skeleton alive.  This file shows that it is enough to have it off a set of *bad* pairs with at most
`K` strips per row:

* `StripDefects.box_excess_le_defects`: a bad pair costs at most `w + 2M` (its `w` cells have
  excess at most `1`, and the telescoping along its strip skips one step of size at most `2M`);
* `period2_density_of_strip_potential_defects`: hence the same density bound
  `1/2 + C/(2w) + ε`, since `K` bad strips per row are `n K` pairs in an `n × n` box, which is
  `o(n²)`;
* `period2_density_of_regular_cert_defects`: the regular-certificate form.  A pair `(a, i)` is
  good when the windows of the strip `a` in row `i` are valid and the skeleton runs of the two row
  pairs that the strip reads stay alive.  If every row has at most `K` bad strips, the density bound
  of `period2_density_of_regular_cert` holds.
* `period2_density_le_half_of_regular_cert_defects`: with `η = 0` and such a `K` for every width,
  the density is at most `1/2`.

In the plane (docs/RESEARCH_LOG.md, 2026-12-13, block lemma) the bad pairs come from the windows
outside the final iterated core W*: an outside window spoils the strips that contain it or that
read a row pair within the skeleton's depth of it, and the counting rounds bound the outside windows
per row.  That counting is a separate statement; this file is the analytic half.
-/

open Finset

namespace StripDefects

open StripBound

/-- **The excess of an `n × n` box with sparse defects.**  The strip inequality may fail on the pairs
of `Bad`, at most `K` strips per row. -/
theorem box_excess_le_defects (x : Config) (w : ℕ) (hw : 0 < w) (C M : ℝ) (hC : 0 ≤ C)
    (P : ℤ → ℤ → ℝ) (hP : ∀ a i, |P a i| ≤ M) (Bad : ℤ → ℤ → Prop) (K : ℕ)
    (hK : ∀ (i : ℤ) (T : Finset ℤ), (∀ a ∈ T, Bad a i) → T.card ≤ K)
    (hrow : ∀ a i : ℤ, ¬ Bad a i →
      ((∑ j ∈ Ico a (a + (w : ℤ)), excess x (j, i) : ℤ) : ℝ) ≤ P a (i + 1) - P a i + C)
    (v : ℤ × ℤ) (n : ℕ) :
    ((∑ u ∈ _root_.box v n, excess x u : ℤ) : ℝ) ≤
      (n / w : ℕ) * (2 * M + n * C) + w * n + n * (K * (w + 2 * M)) := by
  classical
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hP 0 0)
  -- the row bound with a defect term
  set D : ℤ → ℤ → ℝ := fun a i => if Bad a i then ((w : ℝ) + 2 * M) else 0 with hD
  have hrow' : ∀ a i : ℤ, ((∑ j ∈ Ico a (a + (w : ℤ)), excess x (j, i) : ℤ) : ℝ) ≤
      P a (i + 1) - P a i + C + D a i := by
    intro a i
    by_cases hb : Bad a i
    · have hle : (∑ j ∈ Ico a (a + (w : ℤ)), excess x (j, i)) ≤
          ∑ j ∈ Ico a (a + (w : ℤ)), (1 : ℤ) :=
        Finset.sum_le_sum fun j _ => excess_le_one x (j, i)
      simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one] at hle
      have e : (a + (w : ℤ) - a).toNat = w := by omega
      rw [e] at hle
      have hw1 : ((∑ j ∈ Ico a (a + (w : ℤ)), excess x (j, i) : ℤ) : ℝ) ≤ w := by exact_mod_cast hle
      have h1 := abs_le.mp (hP a (i + 1))
      have h2 := abs_le.mp (hP a i)
      simp only [hD, hb, ite_true]
      linarith
    · simp only [hD, hb, ite_false, add_zero]
      exact hrow a i hb
  set m := n / w
  set r := n % w
  have hn : n = m * w + r := by rw [Nat.div_add_mod' n w]
  have hr : r < w := Nat.mod_lt n hw
  -- defects per row, summed over the full strips of the box
  have hDi : ∀ i, ∑ k ∈ range m, D (v.1 + ((k * w : ℕ) : ℤ)) i ≤ K * ((w : ℝ) + 2 * M) := by
    intro i
    set S := (range m).filter (fun k => Bad (v.1 + ((k * w : ℕ) : ℤ)) i) with hS
    have hsplit : ∑ k ∈ range m, D (v.1 + ((k * w : ℕ) : ℤ)) i = S.card * ((w : ℝ) + 2 * M) := by
      simp only [hD]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hinj : Set.InjOn (fun k : ℕ => v.1 + ((k * w : ℕ) : ℤ)) ↑S := by
      intro k1 _ k2 _ h
      simp only at h
      have h' : ((k1 * w : ℕ) : ℤ) = ((k2 * w : ℕ) : ℤ) := by linarith
      have h'' : k1 * w = k2 * w := by exact_mod_cast h'
      exact Nat.eq_of_mul_eq_mul_right hw h''
    have hcard := Finset.card_image_of_injOn hinj
    have hK' := hK i (S.image fun k : ℕ => v.1 + ((k * w : ℕ) : ℤ)) (by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hk).2)
    rw [hcard] at hK'
    rw [hsplit]
    have : (S.card : ℝ) ≤ K := by exact_mod_cast hK'
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hDsum : ∑ k ∈ range m, ∑ i ∈ Ico v.2 (v.2 + n), D (v.1 + ((k * w : ℕ) : ℤ)) i ≤
      n * (K * ((w : ℝ) + 2 * M)) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _i ∈ Ico v.2 (v.2 + n), (K * ((w : ℝ) + 2 * M)) :=
          Finset.sum_le_sum fun i _ => hDi i
      _ = n * (K * ((w : ℝ) + 2 * M)) := by simp
  rw [sum_box]
  have h1 : v.1 ≤ v.1 + ((m * w : ℕ) : ℤ) := by omega
  have h2 : v.1 + ((m * w : ℕ) : ℤ) ≤ v.1 + (n : ℤ) := by
    have : m * w ≤ n := by omega
    exact_mod_cast (by omega : (v.1 + ((m * w : ℕ) : ℤ)) ≤ v.1 + (n : ℤ))
  rw [sum_Ico_split _ h1 h2, sum_Ico_blocks _ _ w m]
  -- full strips
  have hstrip : ∀ k ∈ range m,
      ((∑ j ∈ Ico (v.1 + ((k * w : ℕ) : ℤ)) (v.1 + ((k * w : ℕ) : ℤ) + w),
          ∑ i ∈ Ico v.2 (v.2 + n), excess x (j, i) : ℤ) : ℝ) ≤
        2 * M + n * C + ∑ i ∈ Ico v.2 (v.2 + n), D (v.1 + ((k * w : ℕ) : ℤ)) i := by
    intro k _
    set a := v.1 + ((k * w : ℕ) : ℤ)
    rw [Finset.sum_comm]
    push_cast
    calc (∑ i ∈ Ico v.2 (v.2 + n), ∑ j ∈ Ico a (a + w), ((excess x (j, i) : ℤ) : ℝ))
        ≤ ∑ i ∈ Ico v.2 (v.2 + n), (P a (i + 1) - P a i + C + D a i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hrow' a i; push_cast at this; exact this
      _ = (P a (v.2 + n) - P a v.2) + n * C + ∑ i ∈ Ico v.2 (v.2 + n), D a i := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_Ico_telescope]; simp
      _ ≤ 2 * M + n * C + ∑ i ∈ Ico v.2 (v.2 + n), D a i := by
          have h3 := abs_le.mp (hP a (v.2 + n)); have h4 := abs_le.mp (hP a v.2); linarith
  have hfull := Finset.sum_le_sum hstrip
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfull
  -- remainder: fewer than w columns, each cell at most 1
  have hrem : ((∑ j ∈ Ico (v.1 + ((m * w : ℕ) : ℤ)) (v.1 + n), ∑ i ∈ Ico v.2 (v.2 + n),
      excess x (j, i) : ℤ) : ℝ) ≤ w * n := by
    have hle : (∑ j ∈ Ico (v.1 + ((m * w : ℕ) : ℤ)) (v.1 + n), ∑ i ∈ Ico v.2 (v.2 + n),
        excess x (j, i)) ≤ ∑ j ∈ Ico (v.1 + ((m * w : ℕ) : ℤ)) (v.1 + n), ∑ i ∈ Ico v.2 (v.2 + n), (1 : ℤ) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => excess_le_one x (j, i)
    simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one] at hle
    have e1 : (v.1 + (n : ℤ) - (v.1 + ((m * w : ℕ) : ℤ))).toNat = r := by omega
    have e2 : (v.2 + (n : ℤ) - v.2).toNat = n := by omega
    rw [e1, e2] at hle
    have : ((r * n : ℕ) : ℝ) ≤ w * n := by
      push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (by positivity)
    calc _ ≤ ((r * n : ℕ) : ℝ) := by exact_mod_cast (by push_cast at hle ⊢; exact_mod_cast hle)
      _ ≤ w * n := this
  push_cast at hfull hrem hDsum ⊢
  linarith

end StripDefects

open StripBound StripDefects in
/-- **Strip bound with sparse defects.**  If the strip inequality of level `C ≥ 0` and width `w`
holds off a set of (strip, row) pairs with at most `K` strips per row, the phase-averaged density
is eventually at most `1/2 + C/(2w) + ε` on every box. -/
theorem period2_density_of_strip_potential_defects (x : Config) (w : ℕ) (hw : 0 < w) (C M : ℝ)
    (hC : 0 ≤ C) (P : ℤ → ℤ → ℝ) (hP : ∀ a i, |P a i| ≤ M) (Bad : ℤ → ℤ → Prop) (K : ℕ)
    (hK : ∀ (i : ℤ) (T : Finset ℤ), (∀ a ∈ T, Bad a i) → T.card ≤ K)
    (hrow : ∀ a i : ℤ, ¬ Bad a i →
      ((∑ j ∈ Finset.Ico a (a + (w : ℤ)), excess x (j, i) : ℤ) : ℝ) ≤ P a (i + 1) - P a i + C) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + C / (2 * w) + ε := by
  intro ε hε
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hP 0 0)
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  set E : ℝ := M / w + w / 2 + K * (w + 2 * M) / 2 with hE
  obtain ⟨N, hN⟩ := exists_nat_gt (E / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnN : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
  have hbox := box_excess_le_defects x w hw C M hC P hP Bad K hK hrow v n
  have hlive := live_box x v n
  have hdiv : ((n / w : ℕ) : ℝ) ≤ n / w := by
    rw [le_div_iff₀ hw']; exact_mod_cast Nat.div_mul_le_self n w
  have hL : ((liveCount x (_root_.box v n) : ℝ) + liveCount (life x) (_root_.box v n)) ≤
      n * n + (n / w) * (2 * M + n * C) + w * n + n * (K * (w + 2 * M)) := by
    have h1 : ((liveCount x (_root_.box v n) : ℝ) + liveCount (life x) (_root_.box v n)) =
        n * n + ((∑ u ∈ _root_.box v n, excess x u : ℤ) : ℝ) := by exact_mod_cast hlive
    have h2 : ((n / w : ℕ) : ℝ) * (2 * M + n * C) ≤ (n / w) * (2 * M + n * C) :=
      mul_le_mul_of_nonneg_right hdiv (by positivity)
    linarith
  have hεn : E < ε * n := by
    have := (div_lt_iff₀ hε).mp (lt_trans hN hnN); linarith
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero, id_eq,
    Function.iterate_one]
  rw [div_le_iff₀ (by positivity)]
  have key : n * n + (n / w) * (2 * M + n * C) + w * n + n * (K * (w + 2 * M)) =
      (2 * n ^ 2) * (1 / 2 + C / (2 * w)) + 2 * n * E := by
    rw [hE]; field_simp; ring
  have : (2 * n ^ 2) * (1 / 2 + C / (2 * w)) + 2 * n * E ≤
      (2 * n ^ 2) * (1 / 2 + C / (2 * w) + ε) := by nlinarith
  push_cast
  nlinarith

namespace StripDefects

open StripRegular

/-- The strip inequality of a regular certificate for one strip `a` (width `w + 1`) and one row `i`,
from the validity of its windows and the liveness of the two skeleton runs it reads. -/
theorem row_bound {σ : Type*}
    (c : Cert ((Fin 3 → Bool) × (Fin 3 → Bool)) ((Fin 2 → Bool) × (Fin 2 → Bool)) σ)
    (hc : Edges c) (htop : c.top = topL) (hbot : c.bot = botL) (hchi : c.chi = chiL)
    (x : Config) (w : ℕ) (a i : ℤ)
    (hx : ∀ j : ℤ, a ≤ j → j ≤ a + w → c.valid (colL x (j - 1) i) (colL x j i) (colL x (j + 1) i))
    (halive : ∀ (i' : ℤ) (n : ℕ), (i' = i ∨ i' = i + 1) → n ≤ w + 3 →
      c.alive (run c.step c.s0 (fun m => pairL x (a - 1 + m) i') n)) :
    ((∑ j ∈ Finset.Ico a (a + ((w + 1 : ℕ) : ℤ)), StripBound.excess x (j, i) : ℤ) : ℝ) ≤
      stripPot c x w a (i + 1) - stripPot c x w a i + (c.C + c.η * (w + 1)) := by
  have hv : ∀ j, 1 ≤ j → j ≤ w + 1 →
      c.valid (colL x (a - 1 + ((j - 1 : ℕ) : ℤ)) i) (colL x (a - 1 + (j : ℤ)) i)
        (colL x (a - 1 + ((j + 1 : ℕ) : ℤ)) i) := by
    intro j hj hj2
    have := hx (a - 1 + (j : ℤ)) (by omega) (by omega)
    have e1 : a - 1 + ((j - 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) - 1 := by push_cast [Nat.cast_sub hj]; ring
    have e2 : a - 1 + ((j + 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) + 1 := by push_cast; ring
    rw [e1, e2]; exact this
  have hal : ∀ n, n ≤ w + 3 →
      c.alive (run c.step c.s0 (c.top ∘ fun n : ℕ => colL x (a - 1 + (n : ℤ)) i) n) ∧
      c.alive (run c.step c.s0 (c.bot ∘ fun n : ℕ => colL x (a - 1 + (n : ℤ)) i) n) := by
    intro n hn
    have et : (c.top ∘ fun n : ℕ => colL x (a - 1 + (n : ℤ)) i) =
        fun m : ℕ => pairL x (a - 1 + (m : ℤ)) i := by
      funext m; simp [htop, topL_colL]
    have eb : (c.bot ∘ fun n : ℕ => colL x (a - 1 + (n : ℤ)) i) =
        fun m : ℕ => pairL x (a - 1 + (m : ℤ)) (i + 1) := by
      funext m; simp [hbot, botL_colL]
    rw [et, eb]; exact ⟨halive i n (Or.inl rfl) hn, halive (i + 1) n (Or.inr rfl) hn⟩
  have hb := word_bound c (fun n => colL x (a - 1 + n) i) hc w hv hal
  have hl : ∑ j ∈ Ico 1 (w + 2), (c.chi (colL x (a - 1 + (j : ℤ)) i) - c.η) =
      ((∑ j ∈ Finset.Ico a (a + ((w + 1 : ℕ) : ℤ)), StripBound.excess x (j, i) : ℤ) : ℝ) -
        c.η * (w + 1) := by
    rw [sum_sub_distrib, hchi]
    simp only [chiL_colL]
    rw [sum_reindex (fun j => (StripBound.excess x (j, i) : ℝ)) a w]
    push_cast; simp; ring
  have hp1 : pot c.step c.s0 c.φ c.ψ (c.bot ∘ fun n => colL x (a - 1 + n) i) (w + 3) =
      stripPot c x w a (i + 1) := by
    unfold stripPot; congr 1; funext n; simp [hbot, botL_colL]
  have hp2 : pot c.step c.s0 c.φ c.ψ (c.top ∘ fun n => colL x (a - 1 + n) i) (w + 3) =
      stripPot c x w a i := by
    unfold stripPot; congr 1; funext n; simp [htop, topL_colL]
  rw [hl, hp1, hp2] at hb
  linarith

/-- A (strip, row) pair is *good* for a regular certificate when the windows of the strip `a`
(width `w + 1`) in row `i` are valid and the skeleton runs of the two row pairs it reads stay
alive. -/
def Good {σ : Type*}
    (c : Cert ((Fin 3 → Bool) × (Fin 3 → Bool)) ((Fin 2 → Bool) × (Fin 2 → Bool)) σ)
    (x : Config) (w : ℕ) (a i : ℤ) : Prop :=
  (∀ j : ℤ, a ≤ j → j ≤ a + w → c.valid (colL x (j - 1) i) (colL x j i) (colL x (j + 1) i)) ∧
  (∀ (i' : ℤ) (n : ℕ), (i' = i ∨ i' = i + 1) → n ≤ w + 3 →
    c.alive (run c.step c.s0 (fun m => pairL x (a - 1 + m) i') n))

end StripDefects

open StripRegular StripDefects in
/-- **Generic soundness with sparse defects (the block lemma, B.13(b)).**  A regular strip
certificate bounds the density of every configuration in which each row has at most `K` strips of
width `w + 1` that are not good (an invalid window, or a skeleton run that dies), by the bound of
`period2_density_of_regular_cert`. -/
theorem period2_density_of_regular_cert_defects {σ : Type*}
    (c : Cert ((Fin 3 → Bool) × (Fin 3 → Bool)) ((Fin 2 → Bool) × (Fin 2 → Bool)) σ)
    (hc : Edges c) (htop : c.top = topL) (hbot : c.bot = botL) (hchi : c.chi = chiL)
    (hC : 0 ≤ c.C) (hη : 0 ≤ c.η) (B : ℝ) (hφ : ∀ k a, |c.φ k a| ≤ B) (hψ : ∀ k, |c.ψ k| ≤ B)
    (x : Config) (w K : ℕ)
    (hK : ∀ (i : ℤ) (T : Finset ℤ), (∀ a ∈ T, ¬ Good c x w a i) → T.card ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + (c.C + c.η * (w + 1)) / (2 * (w + 1 : ℕ)) + ε := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hψ c.s0)
  exact period2_density_of_strip_potential_defects x (w + 1) (by omega) (c.C + c.η * (w + 1))
    ((w + 3 + 1) * B) (by positivity) (stripPot c x w)
    (fun a i => by
      have := abs_pot_le c.step c.s0 c.φ c.ψ (fun n => pairL x (a - 1 + n) i) (w + 3) B hφ hψ
      unfold stripPot; push_cast at this ⊢; linarith)
    (fun a i => ¬ Good c x w a i) K hK
    (fun a i hg => by
      have hg' := not_not.mp hg
      exact row_bound c hc htop hbot hchi x w a i hg'.1 hg'.2)

open StripRegular StripDefects in
/-- **η = 0 and sparse defects give density at most `1/2`.**  If a regular certificate has `η = 0`
and, for every width, each row of the configuration has boundedly many strips that are not good,
the phase-averaged density is eventually at most `1/2 + ε` for every `ε > 0`. -/
theorem period2_density_le_half_of_regular_cert_defects {σ : Type*}
    (c : Cert ((Fin 3 → Bool) × (Fin 3 → Bool)) ((Fin 2 → Bool) × (Fin 2 → Bool)) σ)
    (hc : Edges c) (htop : c.top = topL) (hbot : c.bot = botL) (hchi : c.chi = chiL)
    (hC : 0 ≤ c.C) (hη : c.η = 0) (B : ℝ) (hφ : ∀ k a, |c.φ k a| ≤ B) (hψ : ∀ k, |c.ψ k| ≤ B)
    (x : Config)
    (hK : ∀ w : ℕ, ∃ K : ℕ, ∀ (i : ℤ) (T : Finset ℤ), (∀ a ∈ T, ¬ Good c x w a i) → T.card ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε := by
  intro ε hε
  obtain ⟨w, hw⟩ := exists_nat_gt (c.C / ε)
  obtain ⟨K, hK'⟩ := hK w
  obtain ⟨N, hN⟩ := period2_density_of_regular_cert_defects c hc htop hbot hchi hC hη.ge B hφ hψ
    x w K hK' (ε / 2) (by linarith)
  refine ⟨N, fun n hn v => (hN n hn v).trans ?_⟩
  rw [hη, zero_mul, add_zero]
  have hw1 : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by positivity
  have : c.C / (2 * ((w + 1 : ℕ) : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hε).mp hw
    push_cast
    nlinarith
  linarith
