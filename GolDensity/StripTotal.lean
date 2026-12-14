import GolDensity.StripAlive

/-!
# Total skeletons never reject (the cascade, 2026-12-14)

The cascade skeleton (`search/strip_cascade_skel.py`) carries the extension skeleton of a sector at
every depth `1..d` and restarts a component instead of rejecting.  It is a total automaton, so the
`halive` hypothesis `Sound` of the strip certificates holds for it with no simulation certificate
(`SimCert`, `ProdCert`): the run of a total automaton is defined on every word.  The causality argument
behind the cascade only explains why its strip LP has a small value; soundness needs nothing of it.

`tableStep` turns an exported transition table (an array of `16`-entry rows, `-1` or any entry out of
range meaning "restart") into a total step function.
-/

namespace StripRegular

/-- A total automaton is sound for every window set. -/
theorem sound_total (vl : ℕ → ℕ → List ℕ) (step : ℕ → ℕ → Option ℕ)
    (htot : ∀ k g, (step k g).isSome = true) : Sound vl step := by
  intro x _ a i n
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ih
    simp only [orun, hk, Option.bind_some]
    exact htot k _

/-- The step of a transition table: a row per state, `16` entries per row; a missing row or entry
restarts at state `0`. -/
def tableStep (tab : Array (Array ℤ)) (k g : ℕ) : Option ℕ :=
  match (tab[k]?).bind (·[g]?) with
  | some (Int.ofNat n) => some n
  | _ => some 0

theorem tableStep_total (tab : Array (Array ℤ)) (k g : ℕ) : (tableStep tab k g).isSome = true := by
  unfold tableStep
  split <;> rfl

/-- Every table skeleton is sound. -/
theorem sound_table (vl : ℕ → ℕ → List ℕ) (tab : Array (Array ℤ)) : Sound vl (tableStep tab) :=
  sound_total vl _ (tableStep_total tab)

end StripRegular
