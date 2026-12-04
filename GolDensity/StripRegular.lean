import GolDensity.StripBound

/-!
# Generic soundness of regular strip certificates (ROADMAP Programme I, task 0.3 / (L2))

A *regular strip certificate* (open-strip guidance note `paper/period2_open_strips`, prop:LP; code
`gol_density.strips`) consists of a deterministic automaton (the *skeleton*) over row-pair letters,
weights `φ` on its transitions and `ψ` on its final states, a slack `η` and a level `C`.  The
potential of a row pair `u = u₀ … u_{w+1}` is `P(u) = ∑ φ(kⱼ, uⱼ) + ψ(k_{w+2})` along the run `k` of
the skeleton.  The certificate asserts that for every width and every valid row transition
`u → u'` (a three-row band whose interior windows are valid),

  `∑_{interior j} (χⱼ - η) ≤ P(u') - P(u) + C`.

For a fixed skeleton this is one finite linear program on a product graph: vertices record the last
two column letters and the two skeleton states (top and bottom pair), and a potential `h` on them
satisfies one inequality per edge.  This file proves that such an edge certificate implies the
inequality for every width (`word_bound`), and then the strip bound of `StripBound` for every
configuration whose windows are valid (`period2_density_of_regular_cert`).

The edge inequalities are required only on an inductive invariant `R` of the product graph (its
reachable vertices), which is what a finite check (L3) can verify: an LP solution is defined on the
reachable part only.  Coupled certificates (symmetry terms) are not covered here.

Everything is abstract in the letter types: `Λ` (column letters: three rows, two generations),
`Γ` (row-pair letters) and `σ` (skeleton states).  `colL` and `pairL` instantiate them for a
configuration.
-/

open Finset

namespace StripRegular

variable {Λ Γ σ : Type*}

/-- The run of the skeleton `step` from `s0` on the letters `g 0, g 1, …`. -/
def run (step : σ → Γ → σ) (s0 : σ) (g : ℕ → Γ) : ℕ → σ
  | 0 => s0
  | n + 1 => step (run step s0 g n) (g n)

/-- The regular potential of the first `n` letters: transition weights plus the final weight. -/
noncomputable def pot (step : σ → Γ → σ) (s0 : σ) (φ : σ → Γ → ℝ) (ψ : σ → ℝ) (g : ℕ → Γ)
    (n : ℕ) : ℝ :=
  ∑ j ∈ range n, φ (run step s0 g j) (g j) + ψ (run step s0 g n)

/-- The data of a regular strip certificate with its product-graph potential.  `R1`, `h1`: the
vertices after one column (letter `d₀`); `R2 f`, `h2 f`: after at least two columns (last two
letters), `f = true` once an interior window has been checked. -/
structure Cert (Λ Γ σ : Type*) where
  top : Λ → Γ
  bot : Λ → Γ
  chi : Λ → ℝ
  valid : Λ → Λ → Λ → Prop
  step : σ → Γ → σ
  s0 : σ
  φ : σ → Γ → ℝ
  ψ : σ → ℝ
  η : ℝ
  C : ℝ
  R1 : Λ → σ → σ → Prop
  h1 : Λ → σ → σ → ℝ
  R2 : Bool → Λ → Λ → σ → σ → Prop
  h2 : Bool → Λ → Λ → σ → σ → ℝ
  /-- Skeleton states that are not rejecting.  Transitions into rejecting states carry no
  inequality (extension skeletons: row pairs that do not extend never occur in a configuration). -/
  alive : σ → Prop

/-- The edge inequalities of the product graph (`gol_density.strips.solve`, one row per edge), on
the invariant `R`.  The start vertex has potential `0`. -/
structure Edges (c : Cert Λ Γ σ) : Prop where
  start : ∀ d0, c.alive (c.step c.s0 (c.top d0)) → c.alive (c.step c.s0 (c.bot d0)) →
    c.R1 d0 (c.step c.s0 (c.top d0)) (c.step c.s0 (c.bot d0)) ∧
    c.h1 d0 (c.step c.s0 (c.top d0)) (c.step c.s0 (c.bot d0)) ≤
      c.φ c.s0 (c.bot d0) - c.φ c.s0 (c.top d0)
  first : ∀ d0 d1 r k kk, c.R1 d0 k kk → c.valid d0 d1 r →
    c.alive (c.step k (c.top d1)) → c.alive (c.step kk (c.bot d1)) →
    c.R2 false d0 d1 (c.step k (c.top d1)) (c.step kk (c.bot d1)) ∧
    c.h2 false d0 d1 (c.step k (c.top d1)) (c.step kk (c.bot d1)) ≤
      c.h1 d0 k kk + c.φ kk (c.bot d1) - c.φ k (c.top d1)
  next : ∀ f a b d k kk, c.R2 f a b k kk → c.valid a b d →
    c.alive (c.step k (c.top d)) → c.alive (c.step kk (c.bot d)) →
    c.R2 true b d (c.step k (c.top d)) (c.step kk (c.bot d)) ∧
    c.h2 true b d (c.step k (c.top d)) (c.step kk (c.bot d)) ≤
      c.h2 f a b k kk + c.φ kk (c.bot d) - c.φ k (c.top d) + c.η - c.chi b
  term : ∀ a b k kk, c.R2 true a b k kk → -c.C ≤ c.h2 true a b k kk + c.ψ kk - c.ψ k

section abstract

variable (c : Cert Λ Γ σ) (col : ℕ → Λ)

/-- Difference of the transition weights of the bottom and the top run over the first `n`
columns. -/
noncomputable def D (n : ℕ) : ℝ :=
  ∑ j ∈ range n, (c.φ (run c.step c.s0 (c.bot ∘ col) j) (c.bot (col j)) -
    c.φ (run c.step c.s0 (c.top ∘ col) j) (c.top (col j)))

theorem D_succ (n : ℕ) : D c col (n + 1) = D c col n +
    (c.φ (run c.step c.s0 (c.bot ∘ col) n) (c.bot (col n)) -
      c.φ (run c.step c.s0 (c.top ∘ col) n) (c.top (col n))) := by
  unfold D; rw [sum_range_succ]

/-- The invariant after `m + 2` columns. -/
theorem invariant (hc : Edges c) (w : ℕ)
    (hv : ∀ j, 1 ≤ j → j ≤ w + 1 → c.valid (col (j - 1)) (col j) (col (j + 1)))
    (hal : ∀ n, n ≤ w + 3 → c.alive (run c.step c.s0 (c.top ∘ col) n) ∧
      c.alive (run c.step c.s0 (c.bot ∘ col) n)) :
    ∀ m, m ≤ w → ∃ f, c.R2 f (col m) (col (m + 1)) (run c.step c.s0 (c.top ∘ col) (m + 2))
        (run c.step c.s0 (c.bot ∘ col) (m + 2)) ∧
      c.h2 f (col m) (col (m + 1)) (run c.step c.s0 (c.top ∘ col) (m + 2))
          (run c.step c.s0 (c.bot ∘ col) (m + 2)) ≤
        D c col (m + 2) + ∑ j ∈ Ico 1 (m + 1), (c.η - c.chi (col j)) := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨hR1, hh1⟩ := hc.start (col 0) (hal 1 (by omega)).1 (hal 1 (by omega)).2
    have hv1 := hv 1 le_rfl (by omega)
    simp only [Nat.sub_self, Nat.reduceAdd] at hv1
    obtain ⟨hR2, hh2⟩ := hc.first (col 0) (col 1) (col 2) _ _ hR1 hv1 (hal 2 (by omega)).1
      (hal 2 (by omega)).2
    refine ⟨false, ?_, ?_⟩
    · simpa [run] using hR2
    · have : D c col 2 = (c.φ c.s0 (c.bot (col 0)) - c.φ c.s0 (c.top (col 0))) +
          (c.φ (c.step c.s0 (c.bot (col 0))) (c.bot (col 1)) -
            c.φ (c.step c.s0 (c.top (col 0))) (c.top (col 1))) := by
        simp [D, sum_range_succ, run]; ring
      simp only [Ico_self, sum_empty, add_zero, zero_add, this]
      simp only [run, Function.comp]
      linarith
  | succ m ih =>
    intro hm
    obtain ⟨f, hR, hh⟩ := ih (by omega)
    have hvm := hv (m + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hvm
    obtain ⟨hR', hh'⟩ := hc.next f _ _ _ _ _ hR hvm (hal (m + 3) (by omega)).1 (hal (m + 3) (by omega)).2
    refine ⟨true, ?_, ?_⟩
    · simpa [run] using hR'
    · have e1 : run c.step c.s0 (c.top ∘ col) (m + 1 + 2) =
          c.step (run c.step c.s0 (c.top ∘ col) (m + 2)) (c.top (col (m + 2))) := rfl
      have e2 : run c.step c.s0 (c.bot ∘ col) (m + 1 + 2) =
          c.step (run c.step c.s0 (c.bot ∘ col) (m + 2)) (c.bot (col (m + 2))) := rfl
      rw [e1, e2, show m + 1 + 2 = (m + 2) + 1 by ring, D_succ,
        sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      linarith

/-- **Soundness for every width.**  An edge certificate bounds the excess of every valid row
transition of width `w + 1` (columns `0 … w + 2`, interior `1 … w + 1`). -/
theorem word_bound (hc : Edges c) (w : ℕ)
    (hv : ∀ j, 1 ≤ j → j ≤ w + 1 → c.valid (col (j - 1)) (col j) (col (j + 1)))
    (hal : ∀ n, n ≤ w + 3 → c.alive (run c.step c.s0 (c.top ∘ col) n) ∧
      c.alive (run c.step c.s0 (c.bot ∘ col) n)) :
    ∑ j ∈ Ico 1 (w + 2), (c.chi (col j) - c.η) ≤
      pot c.step c.s0 c.φ c.ψ (c.bot ∘ col) (w + 3) -
        pot c.step c.s0 c.φ c.ψ (c.top ∘ col) (w + 3) + c.C := by
  obtain ⟨f, hR, hh⟩ := invariant c col hc w hv hal w le_rfl
  have hvw := hv (w + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at hvw
  obtain ⟨hR', hh'⟩ := hc.next f _ _ _ _ _ hR hvw (hal (w + 3) le_rfl).1 (hal (w + 3) le_rfl).2
  have ht := hc.term _ _ _ _ hR'
  have e1 : run c.step c.s0 (c.top ∘ col) (w + 3) =
      c.step (run c.step c.s0 (c.top ∘ col) (w + 2)) (c.top (col (w + 2))) := rfl
  have e2 : run c.step c.s0 (c.bot ∘ col) (w + 3) =
      c.step (run c.step c.s0 (c.bot ∘ col) (w + 2)) (c.bot (col (w + 2))) := rfl
  have hD : D c col (w + 3) = pot c.step c.s0 c.φ c.ψ (c.bot ∘ col) (w + 3) -
      pot c.step c.s0 c.φ c.ψ (c.top ∘ col) (w + 3) -
      (c.ψ (run c.step c.s0 (c.bot ∘ col) (w + 3)) - c.ψ (run c.step c.s0 (c.top ∘ col) (w + 3))) := by
    unfold D pot; rw [sum_sub_distrib]; simp only [Function.comp]; ring
  have h3 : ∑ j ∈ Ico 1 (w + 2), (c.η - c.chi (col j)) =
      ∑ j ∈ Ico 1 (w + 1), (c.η - c.chi (col j)) + (c.η - c.chi (col (w + 1))) :=
    sum_Ico_succ_top (by omega : 1 ≤ w + 1) _
  have h4 : ∑ j ∈ Ico 1 (w + 2), (c.chi (col j) - c.η) =
      -∑ j ∈ Ico 1 (w + 2), (c.η - c.chi (col j)) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  have hD2 : D c col (w + 3) = D c col (w + 2) +
      (c.φ (run c.step c.s0 (c.bot ∘ col) (w + 2)) (c.bot (col (w + 2))) -
        c.φ (run c.step c.s0 (c.top ∘ col) (w + 2)) (c.top (col (w + 2)))) := D_succ c col (w + 2)
  simp only [show w + 1 + 1 = w + 2 from rfl] at hh' ht
  rw [← e1, ← e2] at hh' ht
  rw [h4]
  linarith

end abstract

/-! ## Instantiation for a configuration -/

/-- Column letter at column `j`, row `i`: rows `i - 1, i, i + 1` of the phases `x` and `life x`. -/
def colL (x : Config) (j i : ℤ) : (Fin 3 → Bool) × (Fin 3 → Bool) :=
  (fun r => x (j, i + r - 1), fun r => life x (j, i + r - 1))

/-- Row-pair letter at column `j`: rows `i - 1, i` of both phases. -/
def pairL (x : Config) (j i : ℤ) : (Fin 2 → Bool) × (Fin 2 → Bool) :=
  (fun r => x (j, i + r - 1), fun r => life x (j, i + r - 1))

/-- Upper row pair of a column letter. -/
def topL (d : (Fin 3 → Bool) × (Fin 3 → Bool)) : (Fin 2 → Bool) × (Fin 2 → Bool) :=
  (fun r => d.1 r.castSucc, fun r => d.2 r.castSucc)

/-- Lower row pair of a column letter. -/
def botL (d : (Fin 3 → Bool) × (Fin 3 → Bool)) : (Fin 2 → Bool) × (Fin 2 → Bool) :=
  (fun r => d.1 r.succ, fun r => d.2 r.succ)

/-- Excess of the middle cell of a column letter. -/
def chiL (d : (Fin 3 → Bool) × (Fin 3 → Bool)) : ℝ :=
  if d.1 1 = true ∧ d.2 1 = true then 1 else if d.1 1 = false ∧ d.2 1 = false then -1 else 0

theorem topL_colL (x : Config) (j i : ℤ) : topL (colL x j i) = pairL x j i := by
  simp [topL, colL, pairL]

theorem botL_colL (x : Config) (j i : ℤ) : botL (colL x j i) = pairL x j (i + 1) := by
  simp only [botL, colL, pairL, Fin.val_succ, Nat.cast_add, Nat.cast_one, Prod.mk.injEq]
  constructor <;> funext r <;> congr 2 <;> ring

theorem chiL_colL (x : Config) (j i : ℤ) : chiL (colL x j i) = (StripBound.excess x (j, i) : ℝ) := by
  simp only [chiL, colL, StripBound.excess, Fin.isValue, Fin.val_one, Nat.cast_one, add_sub_cancel_right]
  split_ifs <;> simp

/-- The certificate's potential of the strip `{a, …, a + w}` (width `w + 1`) at row pair `(i - 1, i)`:
the skeleton reads the columns `a - 1, …, a + w + 1`. -/
noncomputable def stripPot {σ : Type*} (c : Cert ((Fin 3 → Bool) × (Fin 3 → Bool))
    ((Fin 2 → Bool) × (Fin 2 → Bool)) σ) (x : Config) (w : ℕ) (a i : ℤ) : ℝ :=
  pot c.step c.s0 c.φ c.ψ (fun n => pairL x (a - 1 + n) i) (w + 3)

theorem sum_reindex (f : ℤ → ℝ) (a : ℤ) (w : ℕ) :
    ∑ n ∈ Ico 1 (w + 2), f (a - 1 + n) = ∑ j ∈ Finset.Ico a (a + ((w + 1 : ℕ) : ℤ)), f j := by
  induction w with
  | zero =>
    have : Finset.Ico a (a + ((0 + 1 : ℕ) : ℤ)) = {a} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; push_cast; omega
    rw [this]; simp
  | succ w ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ w + 2), ih,
      StripBound.sum_Ico_split f (by omega : a ≤ a + ((w + 1 : ℕ) : ℤ))
        (by push_cast; omega : a + ((w + 1 : ℕ) : ℤ) ≤ a + ((w + 1 + 1 : ℕ) : ℤ))]
    congr 1
    have : Finset.Ico (a + ((w + 1 : ℕ) : ℤ)) (a + ((w + 1 + 1 : ℕ) : ℤ)) = {a - 1 + ((w + 2 : ℕ) : ℤ)} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; push_cast; omega
    rw [this, sum_singleton]

theorem abs_pot_le {σ : Type*} (step : σ → Γ → σ) (s0 : σ) (φ : σ → Γ → ℝ) (ψ : σ → ℝ)
    (g : ℕ → Γ) (n : ℕ) (B : ℝ) (hφ : ∀ k a, |φ k a| ≤ B) (hψ : ∀ k, |ψ k| ≤ B) :
    |pot step s0 φ ψ g n| ≤ (n + 1) * B := by
  unfold pot
  calc |∑ j ∈ range n, φ (run step s0 g j) (g j) + ψ (run step s0 g n)|
      ≤ |∑ j ∈ range n, φ (run step s0 g j) (g j)| + |ψ (run step s0 g n)| := abs_add_le _ _
    _ ≤ ∑ j ∈ range n, |φ (run step s0 g j) (g j)| + B := by
        gcongr; exacts [abs_sum_le_sum_abs _ _, hψ _]
    _ ≤ ∑ _j ∈ range n, B + B := by gcongr with j; exact hφ _ _
    _ = (n + 1) * B := by simp; ring

end StripRegular

open StripRegular in
/-- **Generic soundness (L2).**  A regular strip certificate whose edge inequalities hold on an
invariant of its product graph bounds the density of every configuration whose interior windows are
valid and whose row pairs never send the skeleton into a rejecting state: for the width `w + 1`, the
phase-averaged density is eventually at most `1/2 + η/2 + C/(2(w + 1)) + ε`.  (For the full window
set, validity is the period-2 rule; for a sector it is membership in the sector.  `alive` is
`True` for plain skeletons; for extension skeletons it holds because the rows of a configuration
extend.) -/
theorem period2_density_of_regular_cert {σ : Type*}
    (c : Cert ((Fin 3 → Bool) × (Fin 3 → Bool)) ((Fin 2 → Bool) × (Fin 2 → Bool)) σ)
    (hc : Edges c) (htop : c.top = topL) (hbot : c.bot = botL) (hchi : c.chi = chiL)
    (hC : 0 ≤ c.C) (hη : 0 ≤ c.η) (B : ℝ) (hφ : ∀ k a, |c.φ k a| ≤ B) (hψ : ∀ k, |c.ψ k| ≤ B)
    (x : Config) (hx : ∀ j i : ℤ, c.valid (colL x (j - 1) i) (colL x j i) (colL x (j + 1) i))
    (w : ℕ) (halive : ∀ (a i : ℤ) (n : ℕ), n ≤ w + 3 →
      c.alive (run c.step c.s0 (fun m => pairL x (a - 1 + m) i) n)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + (c.C + c.η * (w + 1)) / (2 * (w + 1 : ℕ)) + ε := by
  have hrow : ∀ a i : ℤ, ((∑ j ∈ Finset.Ico a (a + ((w + 1 : ℕ) : ℤ)), StripBound.excess x (j, i) : ℤ) : ℝ) ≤
      stripPot c x w a (i + 1) - stripPot c x w a i + (c.C + c.η * (w + 1)) := by
    intro a i
    have hv : ∀ j, 1 ≤ j → j ≤ w + 1 →
        c.valid (colL x (a - 1 + ((j - 1 : ℕ) : ℤ)) i) (colL x (a - 1 + (j : ℤ)) i)
          (colL x (a - 1 + ((j + 1 : ℕ) : ℤ)) i) := by
      intro j hj _
      have := hx (a - 1 + (j : ℤ)) i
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
      rw [et, eb]; exact ⟨halive a i n hn, halive a (i + 1) n hn⟩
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
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hψ c.s0)
  exact period2_density_of_strip_potential x (w + 1) (by omega) (c.C + c.η * (w + 1))
    ((w + 3 + 1) * B) (by positivity) (stripPot c x w)
    (fun a i => by
      have := abs_pot_le c.step c.s0 c.φ c.ψ (fun n => pairL x (a - 1 + n) i) (w + 3) B hφ hψ
      unfold stripPot; push_cast at this ⊢; linarith)
    hrow
