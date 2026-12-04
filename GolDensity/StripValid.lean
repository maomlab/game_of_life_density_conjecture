import GolDensity.StripRegular

/-!
# Valid windows of period-2 configurations (ROADMAP task 0.3, toward (L3))

`period2_density_of_regular_cert` (`StripRegular`) assumes that every interior window of the
configuration is *valid* for the certificate.  For the full window set, validity is the period-2
rule at the middle cell of a window of three column letters: each phase of the middle cell follows
from the other phase and the eight neighbours by B3/S23.  This file defines that predicate on
column letters (`ruleValid`, decidable, so a finite check can compare it with the window table of
`gol_density.pairwin`) and proves that every period-2 configuration satisfies it everywhere
(`ruleValid_of_period2`).
-/

namespace StripRegular

/-- Live neighbours of the middle cell of the window `(l, m, r)` (columns `j - 1, j, j + 1`, rows
`i - 1, i, i + 1`) in one phase, given as a selector `p` of that phase. -/
def nbr (p : (Fin 3 → Bool) × (Fin 3 → Bool) → Fin 3 → Bool)
    (l m r : (Fin 3 → Bool) × (Fin 3 → Bool)) : ℕ :=
  bit (p l 0) + bit (p l 1) + bit (p l 2) + bit (p m 0) + bit (p m 2) +
    bit (p r 0) + bit (p r 1) + bit (p r 2)

/-- The period-2 rule at the middle cell of a window: the second phase follows from the first by
B3/S23, and the first from the second. -/
def ruleValid (l m r : (Fin 3 → Bool) × (Fin 3 → Bool)) : Prop :=
  m.2 1 = lifeRule (m.1 1) (nbr Prod.fst l m r) ∧ m.1 1 = lifeRule (m.2 1) (nbr Prod.snd l m r)

instance (l m r : (Fin 3 → Bool) × (Fin 3 → Bool)) : Decidable (ruleValid l m r) := by
  unfold ruleValid; infer_instance

theorem liveNeighbors_colL (y : Config) (j i : ℤ) :
    liveNeighbors y (j, i) =
      bit (y (j - 1, i - 1)) + bit (y (j - 1, i)) + bit (y (j - 1, i + 1)) + bit (y (j, i - 1)) +
        bit (y (j, i + 1)) + bit (y (j + 1, i - 1)) + bit (y (j + 1, i)) + bit (y (j + 1, i + 1)) := by
  rw [liveNeighbors_eq]
  simp only [offsetList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.mk_add_mk]
  simp only [← sub_eq_add_neg, add_zero]
  ring

theorem nbr_fst_colL (x : Config) (j i : ℤ) :
    nbr Prod.fst (colL x (j - 1) i) (colL x j i) (colL x (j + 1) i) = liveNeighbors x (j, i) := by
  rw [liveNeighbors_colL]
  simp only [nbr, colL, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, add_zero, add_sub_cancel_right]
  have e : i + 2 - 1 = i + 1 := by ring
  rw [e]

theorem nbr_snd_colL (x : Config) (j i : ℤ) :
    nbr Prod.snd (colL x (j - 1) i) (colL x j i) (colL x (j + 1) i) = liveNeighbors (life x) (j, i) := by
  rw [liveNeighbors_colL]
  simp only [nbr, colL, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, add_zero, add_sub_cancel_right]
  have e : i + 2 - 1 = i + 1 := by ring
  rw [e]

/-- **Every window of a period-2 configuration is valid.** -/
theorem ruleValid_of_period2 (x : Config) (hx : life (life x) = x) (j i : ℤ) :
    ruleValid (colL x (j - 1) i) (colL x j i) (colL x (j + 1) i) := by
  refine ⟨?_, ?_⟩
  · rw [nbr_fst_colL]
    simp only [colL, Fin.isValue, Fin.val_one, Nat.cast_one, add_sub_cancel_right]
    exact life_apply x (j, i)
  · rw [nbr_snd_colL]
    simp only [colL, Fin.isValue, Fin.val_one, Nat.cast_one, add_sub_cancel_right]
    have := life_apply (life x) (j, i)
    rw [hx] at this
    exact this

end StripRegular

open StripRegular in
/-- **(L2) for period-2 configurations.**  A regular strip certificate whose validity predicate
contains every window satisfying the period-2 rule bounds every period-2 configuration: for the
width `w + 1`, the phase-averaged density is eventually at most `1/2 + (C + η(w + 1))/(2(w + 1)) + ε`
(provided the configuration's rows keep the skeleton alive; `True` for skeletons without rejecting
states). -/
theorem period2_density_of_regular_cert_p2 {σ : Type*}
    (c : Cert ((Fin 3 → Bool) × (Fin 3 → Bool)) ((Fin 2 → Bool) × (Fin 2 → Bool)) σ)
    (hc : Edges c) (htop : c.top = topL) (hbot : c.bot = botL) (hchi : c.chi = chiL)
    (hval : ∀ l m r, ruleValid l m r → c.valid l m r)
    (hC : 0 ≤ c.C) (hη : 0 ≤ c.η) (B : ℝ) (hφ : ∀ k a, |c.φ k a| ≤ B) (hψ : ∀ k, |c.ψ k| ≤ B)
    (x : Config) (hx : life (life x) = x) (w : ℕ)
    (halive : ∀ (a i : ℤ) (n : ℕ), n ≤ w + 3 →
      c.alive (run c.step c.s0 (fun m => pairL x (a - 1 + m) i) n)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + (c.C + c.η * (w + 1)) / (2 * (w + 1 : ℕ)) + ε :=
  period2_density_of_regular_cert c hc htop hbot hchi hC hη B hφ hψ x
    (fun j i => hval _ _ _ (ruleValid_of_period2 x hx j i)) w halive

