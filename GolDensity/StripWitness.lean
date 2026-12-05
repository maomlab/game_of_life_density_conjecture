import GolDensity.StripExtend
import GolDensity.StripValid

/-!
# The witness automaton of an extension skeleton (ROADMAP task 0.3, toward (L3))

An extension skeleton of depth `d` (`gol_density.strips.extension_skeleton`, direction "up")
accepts a row pair `(i - 1, i)` read along the columns iff the pair extends by `d` rows above it
with the period-2 rule holding on the interior columns of the pair's upper row and of the added
rows except the outermost.  Its natural witness is a *tall column*: the `d` added rows and the
pair, `d + 2` rows from top to bottom.  A step of the witness reads the next tall column and checks
the rule at the middle of every window of three tall columns, at the rows `1, …, d` (the upper pair
row is row `d`).

This file defines tall columns (`tallCol`), the window check (`tallValid`) and proves that the tall
columns of a period-2 configuration pass every check (`tallValid_of_period2`).  Combined with
`alive_of_simulation_le` and a finite simulation check between the minimized skeleton and this
witness, it discharges the `halive` hypothesis of `period2_density_of_regular_cert` for extension
skeletons.
-/

namespace StripRegular

/-- A tall column: rows `0, …, d + 1` from top to bottom, each with both phases. -/
abbrev Tall (d : ℕ) := Fin (d + 2) → Bool × Bool

/-- The tall column of `x` at column `j` for the row pair `(i - 1, i)` and `d` added rows above:
row `r` is the plane row `i - 1 - d + r`. -/
def tallCol (x : Config) (d : ℕ) (j i : ℤ) : Tall d :=
  fun r => (x (j, i - 1 - d + r), life x (j, i - 1 - d + r))

/-- The three-row column letter of a tall column centred at row `c` (`1 ≤ c ≤ d`). -/
def sub3 {d : ℕ} (T : Tall d) (c : Fin d) : (Fin 3 → Bool) × (Fin 3 → Bool) :=
  (fun k => (T ⟨c.1 + k.1, by omega⟩).1, fun k => (T ⟨c.1 + k.1, by omega⟩).2)

/-- The witness check on three consecutive tall columns: the period-2 rule at rows `1, …, d`
(window centre `c + 1` for `c : Fin d`). -/
def tallValid {d : ℕ} (P C N : Tall d) : Prop :=
  ∀ c : Fin d, ruleValid (sub3 P c) (sub3 C c) (sub3 N c)

theorem sub3_tallCol (x : Config) (d : ℕ) (j i : ℤ) (c : Fin d) :
    sub3 (tallCol x d j i) c = colL x j (i - 1 - d + (c.1 + 1)) := by
  simp only [sub3, tallCol, colL, Prod.mk.injEq]
  constructor <;> funext k <;> congr 2 <;> push_cast <;> ring

/-- **The tall columns of a period-2 configuration are a witness**: every window of three
consecutive tall columns passes the check. -/
theorem tallValid_of_period2 (x : Config) (hx : life (life x) = x) (d : ℕ) (j i : ℤ) :
    tallValid (tallCol x d (j - 1) i) (tallCol x d j i) (tallCol x d (j + 1) i) := by
  intro c
  rw [sub3_tallCol, sub3_tallCol, sub3_tallCol]
  exact ruleValid_of_period2 x hx j (i - 1 - d + (c.1 + 1))

/-- The row-pair letter carried by a tall column (its last two rows) is the pair letter of the
configuration. -/
theorem pair_of_tallCol (x : Config) (d : ℕ) (j i : ℤ) :
    ((fun r : Fin 2 => (tallCol x d j i ⟨d + r.1, by omega⟩).1),
      (fun r : Fin 2 => (tallCol x d j i ⟨d + r.1, by omega⟩).2)) = pairL x j i := by
  simp only [tallCol, pairL, Prod.mk.injEq]
  constructor <;> funext r <;> congr 2 <;> push_cast <;> ring

end StripRegular
