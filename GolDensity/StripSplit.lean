import GolDensity.StripAdm
import GolDensity.StripAlive

/-!
# Splitting the admissible windows (ROADMAP B.2, B.10)

Every window of a period-2 configuration is admissible (`winIn_admList`). If every admissible window
lies in one of two window lists `Y` and `V` (`splitRow`, one kernel computation per first letter),
then a period-2 configuration with no window in `Y` has all its windows in `V` (`winOK_of_split`).
With `Y` the sector's windows and `V` the windows of a certificate for the classes outside it, this
turns the certificate into a statement about period-2 configurations with no window in the sector.
-/

namespace StripRegular

/-- Every admissible window with first letter `a` lies in `Y` or in `V`. -/
def splitRow (Y V : ℕ → ℕ → List ℕ) (a : ℕ) : Bool :=
  (List.range 64).all fun b => (admList a b).all fun c => (Y a b).contains c || (V a b).contains c

theorem winOK_of_split (Y V : ℕ → ℕ → List ℕ) (h : ∀ a < 64, splitRow Y V a = true)
    (x : Config) (hx : life (life x) = x)
    (hY : ∀ j i : ℤ, (Y (colCode x (j - 1) i) (colCode x j i)).contains (colCode x (j + 1) i) = false) :
    WinOK V x := by
  intro j i
  have ha := winIn_admList x hx j i
  unfold WinIn at ha
  have hr := h _ (colCode x (j - 1) i).isLt
  unfold splitRow at hr
  have h1 := List.all_eq_true.mp hr _ (List.mem_range.mpr (colCode x j i).isLt)
  have h2 := List.all_eq_true.mp h1 _ (List.contains_iff_mem.mp ha)
  rw [hY j i, Bool.false_or] at h2
  exact h2

end StripRegular
