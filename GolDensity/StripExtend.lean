import GolDensity.StripRegular

/-!
# Rows that extend keep an extension skeleton alive (ROADMAP task 0.3, toward (L3))

`period2_density_of_regular_cert` allows skeletons with rejecting states (extension skeletons,
`gol_density.strips.extension_skeleton`): transitions into rejecting states carry no inequality,
and the theorem assumes that the rows of the configuration never send the skeleton into one
(`halive`).  For an extension skeleton this holds because the rows of a configuration extend: the
rows above (or below) a row pair are a witness.

This file proves the abstract form of that argument.  A *witness automaton* reads each row-pair
letter together with a letter of the added rows (`Δ`) and steps nondeterministically (`wstep`); a
*simulation* `Sim` relates skeleton states to witness states, holds at the start, and is preserved
by every witness step into a non-rejecting skeleton state.  Then every letter sequence that admits a
witness run keeps the skeleton alive (`alive_of_simulation`).  For Life, the witness letters are the
configuration's own rows above the pair and the witness steps are the period-2 rule
(`StripValid.ruleValid`), so a witness run always exists; the closure of `Sim` is a finite check on
the minimized automaton and its semantic sets, part of (L3).
-/

namespace StripRegular

variable {Γ σ Ω Δ : Type*}

/-- **Simulation keeps the skeleton alive.** -/
theorem alive_of_simulation (step : σ → Γ → σ) (s0 : σ) (alive : σ → Prop)
    (wstep : Ω → Γ → Δ → Ω → Prop) (ω0 : Ω) (Sim : σ → Ω → Prop)
    (halive0 : alive s0) (hsim0 : Sim s0 ω0)
    (hstep : ∀ s ω a d ω', Sim s ω → wstep ω a d ω' → Sim (step s a) ω' ∧ alive (step s a))
    (g : ℕ → Γ) (δ : ℕ → Δ) (ω : ℕ → Ω) (hω0 : ω 0 = ω0)
    (hrun : ∀ n, wstep (ω n) (g n) (δ n) (ω (n + 1))) :
    ∀ n, alive (run step s0 g n) := by
  have hsim : ∀ n, Sim (run step s0 g n) (ω n) := by
    intro n
    induction n with
    | zero => simpa [run, hω0] using hsim0
    | succ n ih => exact (hstep _ _ _ _ _ ih (hrun n)).1
  intro n
  cases n with
  | zero => simpa [run] using halive0
  | succ n => exact (hstep _ _ _ _ _ (hsim n) (hrun n)).2

/-- The same for a run that only has to be followed for the first `N` letters. -/
theorem alive_of_simulation_le (step : σ → Γ → σ) (s0 : σ) (alive : σ → Prop)
    (wstep : Ω → Γ → Δ → Ω → Prop) (ω0 : Ω) (Sim : σ → Ω → Prop)
    (halive0 : alive s0) (hsim0 : Sim s0 ω0)
    (hstep : ∀ s ω a d ω', Sim s ω → wstep ω a d ω' → Sim (step s a) ω' ∧ alive (step s a))
    (g : ℕ → Γ) (δ : ℕ → Δ) (ω : ℕ → Ω) (hω0 : ω 0 = ω0) (N : ℕ)
    (hrun : ∀ n, n < N → wstep (ω n) (g n) (δ n) (ω (n + 1))) :
    ∀ n, n ≤ N → alive (run step s0 g n) := by
  have hsim : ∀ n, n ≤ N → Sim (run step s0 g n) (ω n) := by
    intro n
    induction n with
    | zero => intro _; simpa [run, hω0] using hsim0
    | succ n ih => intro hn; exact (hstep _ _ _ _ _ (ih (by omega)) (hrun n (by omega))).1
  intro n hn
  cases n with
  | zero => simpa [run] using halive0
  | succ n => exact (hstep _ _ _ _ _ (hsim n (by omega)) (hrun n (by omega))).2

end StripRegular
