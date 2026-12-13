import GolDensity.StripAdm
import GolDensity.Symmetry

/-!
# Coupled strip certificates: the averaging lemma (ROADMAP B.10)

A *coupled* strip certificate (`search/strip_coupled_eta.py`, [BS prop:rotation]) adds to the excess of
every window `w` the terms `g_T(T w) - g_T(w)` for the two generators `T` of the symmetry group of the
square lattice: the quarter turn `R` (`pairwin.rot90_table`, the cell `(i, j)` goes to `(-j, i)`) and
the column flip `F` (`(i, j)` goes to `(-i, j)`).  The certificate bounds the coupled excess of every
configuration whose windows lie in a set closed under `R` and `F`.

Soundness, finite form: apply the bound to the eight images `x ∘ σ` of the configuration (`σ` a signed
permutation of the plane, `lmap`) on the boxes that `σ` maps onto a given box `Q`, and sum.  The
excess terms add up to eight times the excess of `x` on `Q`.  The coupling terms of the generator
`T` add up to `∑_σ Φ_T(σ τ_T) - Φ_T(σ)`, which vanishes because `σ ↦ σ τ_T` permutes the group.

Here the window of `y` at the cell `u` is the triple of its column letters (`W3`), and the coupling
term is written geometrically: `T w` is the window of `y ∘ τ_T` at `τ_T⁻¹ u` (`cplAt`).  The checker
side (letter maps for `R` and `F`) is in a separate file.
-/

open Finset

namespace StripRegular

/-! ### Signed permutations of the plane -/

/-- The signed permutation `s = (p, a, b)`: exchange the coordinates if `p`, then negate the first
coordinate if `a` and the second if `b`. -/
def lmap (s : Bool × Bool × Bool) (q : ℤ × ℤ) : ℤ × ℤ :=
  ((if s.2.1 then -1 else 1) * (if s.1 then q.2 else q.1),
    (if s.2.2 then -1 else 1) * (if s.1 then q.1 else q.2))

theorem lmap_add (s : Bool × Bool × Bool) (v w : ℤ × ℤ) : lmap s (v + w) = lmap s v + lmap s w := by
  obtain ⟨p, a, b⟩ := s
  refine Prod.ext ?_ ?_ <;> cases p <;> cases a <;> cases b <;> simp [lmap] <;> ring

theorem lmap_offsetList (s : Bool × Bool × Bool) : (offsetList.map (lmap s)).Perm offsetList := by
  obtain ⟨p, a, b⟩ := s
  cases p <;> cases a <;> cases b <;> decide

/-- The inverse signed permutation. -/
def linv (s : Bool × Bool × Bool) : Bool × Bool × Bool := if s.1 then (true, s.2.2, s.2.1) else s

theorem lmap_linv (s : Bool × Bool × Bool) (q : ℤ × ℤ) : lmap s (lmap (linv s) q) = q := by
  obtain ⟨p, a, b⟩ := s
  obtain ⟨q1, q2⟩ := q
  cases p <;> cases a <;> cases b <;> simp [lmap, linv]

theorem linv_lmap (s : Bool × Bool × Bool) (q : ℤ × ℤ) : lmap (linv s) (lmap s q) = q := by
  obtain ⟨p, a, b⟩ := s
  obtain ⟨q1, q2⟩ := q
  cases p <;> cases a <;> cases b <;> simp [lmap, linv]

/-- The quarter turn `τR (j, i) = (i, -j)` and the column flip `τF (j, i) = (-j, i)`. -/
def sR : Bool × Bool × Bool := (true, false, true)
def sF : Bool × Bool × Bool := (false, true, false)

/-- Right multiplication by `τR` and by `τF`. -/
def mulR (s : Bool × Bool × Bool) : Bool × Bool × Bool :=
  if s.1 then (false, !s.2.1, s.2.2) else (true, s.2.1, !s.2.2)
def mulF (s : Bool × Bool × Bool) : Bool × Bool × Bool :=
  if s.1 then (true, s.2.1, !s.2.2) else (false, !s.2.1, s.2.2)

theorem lmap_mulR (s : Bool × Bool × Bool) (q : ℤ × ℤ) : lmap (mulR s) q = lmap s (lmap sR q) := by
  obtain ⟨p, a, b⟩ := s
  obtain ⟨q1, q2⟩ := q
  cases p <;> cases a <;> cases b <;> simp [lmap, mulR, sR]

theorem lmap_mulF (s : Bool × Bool × Bool) (q : ℤ × ℤ) : lmap (mulF s) q = lmap s (lmap sF q) := by
  obtain ⟨p, a, b⟩ := s
  obtain ⟨q1, q2⟩ := q
  cases p <;> cases a <;> cases b <;> simp [lmap, mulF, sF]

theorem linv_mulR (s : Bool × Bool × Bool) (q : ℤ × ℤ) :
    lmap (linv (mulR s)) q = lmap (linv sR) (lmap (linv s) q) := by
  obtain ⟨p, a, b⟩ := s
  obtain ⟨q1, q2⟩ := q
  cases p <;> cases a <;> cases b <;> simp [lmap, linv, mulR, sR]

theorem linv_mulF (s : Bool × Bool × Bool) (q : ℤ × ℤ) :
    lmap (linv (mulF s)) q = lmap (linv sF) (lmap (linv s) q) := by
  obtain ⟨p, a, b⟩ := s
  obtain ⟨q1, q2⟩ := q
  cases p <;> cases a <;> cases b <;> simp [lmap, linv, mulF, sF]

theorem mulR_bijective : Function.Bijective mulR := by decide
theorem mulF_bijective : Function.Bijective mulF := by decide

theorem life_lmap (x : Config) (s : Bool × Bool × Bool) : life (x ∘ lmap s) = life x ∘ lmap s :=
  life_comp (lmap s) (lmap_add s) (lmap_offsetList s) x

theorem excess_lmap (x : Config) (s : Bool × Bool × Bool) (u : ℤ × ℤ) :
    StripBound.excess (x ∘ lmap s) u = StripBound.excess x (lmap s u) := by
  unfold StripBound.excess
  rw [life_lmap]
  rfl

/-! ### Boxes -/

/-- The corner of the box that `lmap s` maps onto `box v n`. -/
def lcorner (s : Bool × Bool × Bool) (v : ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  let r : ℤ × ℤ :=
    (if s.2.1 then -v.1 - n + 1 else v.1, if s.2.2 then -v.2 - n + 1 else v.2)
  if s.1 then (r.2, r.1) else r

theorem sum_box_lmap (s : Bool × Bool × Bool) (v : ℤ × ℤ) (n : ℕ) (F : ℤ × ℤ → ℝ) :
    ∑ u ∈ _root_.box (lcorner s v n) n, F (lmap s u) = ∑ q ∈ _root_.box v n, F q := by
  refine Finset.sum_nbij' (lmap s) (lmap (linv s)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    obtain ⟨p, a, b⟩ := s
    obtain ⟨u1, u2⟩ := u
    simp only [_root_.box, mem_product, mem_Ico] at hu ⊢
    cases p <;> cases a <;> cases b <;> simp [lmap, lcorner] at hu ⊢ <;> omega
  · intro q hq
    obtain ⟨p, a, b⟩ := s
    obtain ⟨q1, q2⟩ := q
    simp only [_root_.box, mem_product, mem_Ico] at hq ⊢
    cases p <;> cases a <;> cases b <;> simp [lmap, linv, lcorner] at hq ⊢ <;> omega
  · intro u _; exact linv_lmap s u
  · intro q _; exact lmap_linv s q

/-! ### Windows and the coupling term -/

/-- The window of `y` at the cell `u`: its three column letters. -/
def W3 (y : Config) (u : ℤ × ℤ) : ℕ × ℕ × ℕ :=
  ((colCode y (u.1 - 1) u.2 : ℕ), (colCode y u.1 u.2 : ℕ), (colCode y (u.1 + 1) u.2 : ℕ))

/-- The coupling term at the cell `u` of `y`, for coupling functions `G true` (generator `R`) and
`G false` (generator `F`) on windows: `G_T (T w) - G_T w`, where `T w` is the window of `y ∘ τ_T` at
`τ_T⁻¹ u`. -/
noncomputable def cplAt (G : Bool → ℕ × ℕ × ℕ → ℝ) (y : Config) (u : ℤ × ℤ) : ℝ :=
  (G true (W3 (y ∘ lmap sR) (lmap (linv sR) u)) - G true (W3 y u)) +
    (G false (W3 (y ∘ lmap sF) (lmap (linv sF) u)) - G false (W3 y u))

/-- The coupling terms cancel over the eight images: for every box. -/
theorem sum_cpl_images (x : Config) (G : Bool → ℕ × ℕ × ℕ → ℝ) (v : ℤ × ℤ) (n : ℕ) :
    ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, cplAt G (x ∘ lmap s) u = 0 := by
  set Φ : Bool → (Bool × Bool × Bool) → ℝ := fun T s =>
    ∑ q ∈ _root_.box v n, G T (W3 (x ∘ lmap s) (lmap (linv s) q)) with hΦ
  have hs : ∀ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, cplAt G (x ∘ lmap s) u =
      (Φ true (mulR s) - Φ true s) + (Φ false (mulF s) - Φ false s) := by
    intro s
    have h := sum_box_lmap s v n (fun q => cplAt G (x ∘ lmap s) (lmap (linv s) q))
    simp only [linv_lmap] at h
    rw [h]
    simp only [hΦ, cplAt, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    have eR : (x ∘ lmap s) ∘ lmap sR = x ∘ lmap (mulR s) := by
      funext u; simp only [Function.comp, lmap_mulR]
    have eF : (x ∘ lmap s) ∘ lmap sF = x ∘ lmap (mulF s) := by
      funext u; simp only [Function.comp, lmap_mulF]
    rw [eR, eF, linv_mulR, linv_mulF]
  rw [Finset.sum_congr rfl fun s _ => hs s, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    mulR_bijective.sum_comp (Φ true), mulF_bijective.sum_comp (Φ false)]
  ring

/-- The excess of an image on its box is the excess of `x` on `box v n`. -/
theorem sum_excess_image (x : Config) (s : Bool × Bool × Bool) (v : ℤ × ℤ) (n : ℕ) :
    ∑ u ∈ _root_.box (lcorner s v n) n, (StripBound.excess (x ∘ lmap s) u : ℝ) =
      ∑ q ∈ _root_.box v n, (StripBound.excess x q : ℝ) := by
  simp only [excess_lmap]
  exact sum_box_lmap s v n (fun q => (StripBound.excess x q : ℝ))

/-! ### The box bound and the density bound -/

theorem sum_Ico_blocksR (g : ℤ → ℝ) (a : ℤ) (w : ℕ) :
    ∀ m : ℕ, ∑ j ∈ Ico a (a + (m * w : ℕ)), g j =
      ∑ k ∈ range m, ∑ j ∈ Ico (a + (k * w : ℕ)) (a + (k * w : ℕ) + w), g j
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, ← sum_Ico_blocksR g a w m]
    have h1 : a ≤ a + ((m * w : ℕ) : ℤ) := by omega
    have h2 : a + ((m * w : ℕ) : ℤ) ≤ a + (((m + 1) * w : ℕ) : ℤ) := by push_cast; nlinarith
    rw [StripBound.sum_Ico_split _ h1 h2]
    congr 2; push_cast; ring_nf

/-- **Box bound for a real cell function** (as `StripBound.box_excess_le`): strip potentials of level
`C` and width `w`, bounded by `M`, and `f ≤ B` give `∑_{box} f ≤ (n / w) (2M + n C) + B w n`. -/
theorem box_sum_le (f : ℤ × ℤ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ u, f u ≤ B) (w : ℕ) (hw : 0 < w)
    (C M : ℝ) (P : ℤ → ℤ → ℝ) (hP : ∀ a i, |P a i| ≤ M)
    (hrow : ∀ a i : ℤ, ∑ j ∈ Ico a (a + (w : ℤ)), f (j, i) ≤ P a (i + 1) - P a i + C)
    (v : ℤ × ℤ) (n : ℕ) :
    ∑ u ∈ _root_.box v n, f u ≤ (n / w : ℕ) * (2 * M + n * C) + B * w * n := by
  set m := n / w
  set r := n % w
  have hn : n = m * w + r := by rw [Nat.div_add_mod' n w]
  have hr : r < w := Nat.mod_lt n hw
  simp only [_root_.box]
  rw [Finset.sum_product]
  have h1 : v.1 ≤ v.1 + ((m * w : ℕ) : ℤ) := by omega
  have h2 : v.1 + ((m * w : ℕ) : ℤ) ≤ v.1 + (n : ℤ) := by
    have : m * w ≤ n := by omega
    exact_mod_cast (by omega : (v.1 + ((m * w : ℕ) : ℤ)) ≤ v.1 + (n : ℤ))
  rw [StripBound.sum_Ico_split _ h1 h2, sum_Ico_blocksR _ _ w m]
  have hstrip : ∀ k ∈ range m,
      ∑ j ∈ Ico (v.1 + ((k * w : ℕ) : ℤ)) (v.1 + ((k * w : ℕ) : ℤ) + w),
          ∑ i ∈ Ico v.2 (v.2 + n), f (j, i) ≤ 2 * M + n * C := by
    intro k _
    set a := v.1 + ((k * w : ℕ) : ℤ)
    rw [Finset.sum_comm]
    calc ∑ i ∈ Ico v.2 (v.2 + n), ∑ j ∈ Ico a (a + w), f (j, i)
        ≤ ∑ i ∈ Ico v.2 (v.2 + n), (P a (i + 1) - P a i + C) :=
          Finset.sum_le_sum fun i _ => hrow a i
      _ = (P a (v.2 + n) - P a v.2) + n * C := by
          rw [Finset.sum_add_distrib, StripBound.sum_Ico_telescope]; simp
      _ ≤ 2 * M + n * C := by
          have h3 := hP a (v.2 + n); have h4 := hP a v.2
          have := abs_le.mp h3; have := abs_le.mp h4; linarith
  have hfull := Finset.sum_le_sum hstrip
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfull
  have hrem : ∑ j ∈ Ico (v.1 + ((m * w : ℕ) : ℤ)) (v.1 + n), ∑ i ∈ Ico v.2 (v.2 + n), f (j, i) ≤
      B * w * n := by
    have hle : ∑ j ∈ Ico (v.1 + ((m * w : ℕ) : ℤ)) (v.1 + n), ∑ i ∈ Ico v.2 (v.2 + n), f (j, i) ≤
        ∑ j ∈ Ico (v.1 + ((m * w : ℕ) : ℤ)) (v.1 + n), ∑ i ∈ Ico v.2 (v.2 + n), B :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hf (j, i)
    simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul] at hle
    have e1 : (v.1 + (n : ℤ) - (v.1 + ((m * w : ℕ) : ℤ))).toNat = r := by omega
    have e2 : (v.2 + (n : ℤ) - v.2).toNat = n := by omega
    rw [e1, e2] at hle
    have : (r : ℝ) * (n * B) ≤ B * w * n := by
      have : (r : ℝ) ≤ w := by exact_mod_cast hr.le
      nlinarith [mul_nonneg hB (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  linarith

/-- **Density from coupled strip bounds.**  If each of the eight images `x ∘ lmap s` has strip
potentials (width `w`, level `C` of either sign, bounded by `M`) for its excess plus the coupling
term, then the phase-averaged density of `x` is eventually at most `1/2 + C/(2w) + ε`. -/
theorem period2_density_of_coupled_strips (x : Config) (G : Bool → ℕ × ℕ × ℕ → ℝ) (w : ℕ)
    (hw : 0 < w) (C M B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ s u, (StripBound.excess (x ∘ lmap s) u : ℝ) + cplAt G (x ∘ lmap s) u ≤ B)
    (P : (Bool × Bool × Bool) → ℤ → ℤ → ℝ) (hP : ∀ s a i, |P s a i| ≤ M)
    (hrow : ∀ s a i, ∑ j ∈ Ico a (a + (w : ℤ)),
      ((StripBound.excess (x ∘ lmap s) (j, i) : ℝ) + cplAt G (x ∘ lmap s) (j, i)) ≤
        P s a (i + 1) - P s a i + C) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + C / (2 * w) + ε := by
  intro ε hε
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hP (true, true, true) 0 0)
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  set K : ℝ := M / w + B * w / 2 + |C| / 2 + M with hK
  obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
  -- the excess of `x` on the box, through the eight images
  have himg : ∀ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n,
      ((StripBound.excess (x ∘ lmap s) u : ℝ) + cplAt G (x ∘ lmap s) u) ≤
        (n / w : ℕ) * (2 * M + n * C) + B * w * n := fun s =>
    box_sum_le _ B hB (hf s) w hw C M (P s) (hP s) (hrow s) _ n
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Bool × Bool × Bool))) => himg s
  simp only [Finset.sum_add_distrib, sum_excess_image, sum_cpl_images, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, add_zero] at hsum
  have hcard : (Fintype.card (Bool × Bool × Bool) : ℝ) = 8 := by simp
  rw [hcard] at hsum
  have hbox : ∑ q ∈ _root_.box v n, (StripBound.excess x q : ℝ) ≤
      (n / w : ℕ) * (2 * M + n * C) + B * w * n := by linarith
  have hlive := StripBound.live_box x v n
  -- the floor of n / w, against a factor of either sign
  have hq1 : ((n / w : ℕ) : ℝ) ≤ n / w := by
    rw [le_div_iff₀ hw']; exact_mod_cast Nat.div_mul_le_self n w
  have hq2 : (n : ℝ) / w - 1 ≤ ((n / w : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (a := n) hw
    have h' : (n : ℝ) < ((n / w : ℕ) : ℝ) * w + w := by exact_mod_cast h
    rw [sub_le_iff_le_add, div_le_iff₀ hw']; linarith
  have hZ : ((n / w : ℕ) : ℝ) * (2 * M + n * C) ≤ (n / w) * (2 * M + n * C) + (2 * M + n * |C|) := by
    have habs : |2 * M + n * C| ≤ 2 * M + n * |C| := by
      calc |2 * M + n * C| ≤ |2 * M| + |n * C| := abs_add_le _ _
        _ = 2 * M + n * |C| := by
            rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * M), abs_mul, abs_of_nonneg hn0.le]
    have hd : |((n / w : ℕ) : ℝ) - n / w| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have := abs_mul (((n / w : ℕ) : ℝ) - n / w) (2 * M + n * C)
    have h2 : (((n / w : ℕ) : ℝ) - n / w) * (2 * M + n * C) ≤ |2 * M + n * C| := by
      calc (((n / w : ℕ) : ℝ) - n / w) * (2 * M + n * C) ≤
          |(((n / w : ℕ) : ℝ) - n / w) * (2 * M + n * C)| := le_abs_self _
        _ = |((n / w : ℕ) : ℝ) - n / w| * |2 * M + n * C| := abs_mul _ _
        _ ≤ 1 * |2 * M + n * C| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        _ = |2 * M + n * C| := one_mul _
    nlinarith
  have hL : ((liveCount x (_root_.box v n) : ℝ) + liveCount (life x) (_root_.box v n)) ≤
      n * n + (n / w) * (2 * M + n * C) + (2 * M + n * |C|) + B * w * n := by
    have h1 : ((liveCount x (_root_.box v n) : ℝ) + liveCount (life x) (_root_.box v n)) =
        n * n + ∑ q ∈ _root_.box v n, (StripBound.excess x q : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hlive
      push_cast at this
      linarith
    linarith
  have hεn : K < ε * n := by
    have := (div_lt_iff₀ hε).mp (lt_trans hN hnN); linarith
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero, id_eq,
    Function.iterate_one]
  rw [div_le_iff₀ (by positivity)]
  have key : n * n + (n / w) * (2 * M + n * C) + (2 * M + n * |C|) + B * w * n ≤
      (2 * n ^ 2) * (1 / 2 + C / (2 * w)) + 2 * n * K := by
    have e : n * n + (n / w) * (2 * M + n * C) + (2 * M + n * |C|) + B * w * n =
        (2 * n ^ 2) * (1 / 2 + C / (2 * w)) + 2 * n * (M / w + B * w / 2 + |C| / 2) + 2 * M := by
      field_simp; ring
    rw [e, hK]
    nlinarith
  have : (2 * n ^ 2) * (1 / 2 + C / (2 * w)) + 2 * n * K ≤
      (2 * n ^ 2) * (1 / 2 + C / (2 * w) + ε) := by nlinarith
  push_cast
  nlinarith

end StripRegular
