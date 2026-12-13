import GolDensity.StripS69D0
import GolDensity.StripS69d4Density
import GolDensity.StripCount

/-!
# The core chain on real data: the 69 classes and 1 692 defect classes (B.13, B.8)

`period2_density_half_of_core_chain` with one depth-0 core round (`S69D0T`, a `RankTab` checked
vertex by vertex) from the 69 classes and 1 692 classes outside them (the windows `S69D0V`) down to
the 69 classes, and the exact depth-4 certificate `S69d4T` (η = 0) on them, whose skeleton is
locally sound by the existing simulation certificates (`SimCert.lsound`, `ProdCert.lsound_of_upTo`).
So every configuration whose windows all lie in the 69 classes and the 1 692 further classes has
density at most `1/2`: windows of those classes can occur, but only boundedly often in each row,
and the block lemma absorbs them.
-/

namespace StripRegular

theorem lsound2_const (vl : ℕ → ℕ → List ℕ) (d : ℕ) : LSound2 vl (fun _ _ => some 0) d := by
  intro x a i n _
  have : ∀ n, orun (fun _ _ => some 0) (fun m => (pairCode x (a - 1 + m) i : ℕ)) n = some 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [orun, ih, Option.bind_some]
  rw [this]; rfl

/-- **Local soundness of the depth-4 skeleton of the 69 classes**, from the simulation certificates
of `StripS69aSound`. -/
theorem S69a_lsound2 : LSound2 S69d4T.vlist S69d4T.step 4 := by
  have h1 : LSound S69d4T.vlist S69aU1s 1 :=
    S69aSim1.lsound (lsound_const _ 0) S69aSim1_start S69a_S1_upTo
  have h2 : LSound S69d4T.vlist S69aU2s 2 := S69aSim2.lsound h1 S69aSim2_start S69a_S2_upTo
  have h3 : LSound S69d4T.vlist S69aU3s 3 := S69aSim3.lsound h2 S69aSim3_start S69a_S3_upTo
  have h4 : LSound S69d4T.vlist S69aU4s 4 := S69aSim4.lsound h3 S69aSim4_start S69a_S4_upTo
  exact S69aProd.lsound_of_upTo h4 S69a_flip S69aProd_start S69a_P_upTo

/-- **The 69 classes with 1 692 defect classes: density at most one half.**  Every configuration all
of whose windows lie in the 69 classes or in the 1 692 further classes of `S69D0V` has phase-averaged
density (period 2) eventually at most `1/2 + ε`, for every `ε > 0`, uniformly in the base point. -/
theorem S69D0_density_half (x : Config) (hx : ∀ j i : ℤ, WinIn S69D0V x j i) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε :=
  period2_density_half_of_core_chain (fun t => if t = 0 then S69D0V else S69d4T.vlist)
    (fun _ => fun _ _ => some 0) (fun _ a b k kk => ∃ i, S69D0T.Matches i a b k kk)
    (fun _ => S69D0T.rank) (fun _ => S69D0T.R) (fun _ => 0) 1
    (fun t ht => by
      obtain rfl : t = 0 := by omega
      exact S69D0T.rankOK S69D0_upTo S69D0_init)
    (fun _ _ => lsound2_const _ _)
    S69d4T rfl (by decide) S69d4_edges S69a_lsound2 (2 ^ 36) S69d4_phi_abs
    (fun _ => by show |((0 : ℤ) : ℝ)| ≤ _; norm_num) (by decide) rfl x hx

end StripRegular
