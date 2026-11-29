import GolDensity.HalfBoundaryFlow

/-!
# HB as an orientation problem

Since `edgeBoundary Q = 4 |Q| - 2 E(Q)` (with `E(Q)` the orthogonal edges inside `Q`), HB for a
period-2 configuration says `E(Q) ≤ #stators(Q) + 2 #rotors(Q) + 3 #dead(Q)` for every finite `Q`.
By Hakimi's theorem (and compactness) this holds for every finite `Q` exactly when the orthogonal
edges of the grid can be oriented so that every stator receives at most one edge, every rotor at
most two and every dead cell at most three.  Here we prove the direction needed for the density
bound: such an orientation is an HB flow with every edge carrying one half-unit (the net outflow
at `v` is `4 - 2 · indegree ≥ 4 - 2 · cap v`, which is `2`, `0`, `-2` at stators, rotors and dead
cells), so it bounds the density by `1/2` (`period2_density_of_orientation`).
-/

namespace HalfBoundary

/-- In-degree capacity: 1 at stators, 2 at rotors, 3 at cells dead in both generations. -/
def cap (x : Config) (v : ℤ × ℤ) : ℕ :=
  if x v = true ∧ life x v = true then 1 else if x v = false ∧ life x v = false then 3 else 2

/-- The number of edges at `v` pointing into `v`, for an orientation given by `oH v` (the edge from
`v` to `v + (0, 1)` points away from `v`) and `oV v` (the same for the edge to `v + (1, 0)`). -/
def indeg (oH oV : ℤ × ℤ → Bool) (v : ℤ × ℤ) : ℕ :=
  (if oH v then 0 else 1) + (if oV v then 0 else 1) +
    (if oH (v - (0, 1)) then 1 else 0) + (if oV (v - (1, 0)) then 1 else 0)

/-- An HB orientation: every cell receives at most `cap` edges. -/
structure HBOrientation (x : Config) where
  oH : ℤ × ℤ → Bool
  oV : ℤ × ℤ → Bool
  le_cap : ∀ v, indeg oH oV v ≤ cap x v

/-- One half-unit along the orientation. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

theorem sgn_bound (b : Bool) : -1 ≤ sgn b ∧ sgn b ≤ 1 := by
  cases b <;> simp [sgn]

/-- **An HB orientation is an HB flow** (every edge saturated). -/
def HBOrientation.toFlow {x : Config} (O : HBOrientation x) : HBFlow x where
  fH v := sgn (O.oH v)
  fV v := sgn (O.oV v)
  boundH v := sgn_bound _
  boundV v := sgn_bound _
  net v := by
    have h := O.le_cap v
    unfold indeg cap at h
    unfold need sgn
    generalize O.oH v = a at h ⊢
    generalize O.oV v = b at h ⊢
    generalize O.oH (v - (0, 1)) = c at h ⊢
    generalize O.oV (v - (1, 0)) = d at h ⊢
    generalize x v = p at h ⊢
    generalize life x v = q at h ⊢
    cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;> simp at h ⊢

end HalfBoundary

open HalfBoundary in
/-- **An orientation bounds the period-2 density.**  If the orthogonal edges can be oriented so that
every stator receives at most one edge, every rotor at most two and every dead cell at most three,
the density is at most `1/2`. -/
theorem period2_density_of_orientation (x : Config) (O : HBOrientation x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε :=
  period2_density_of_flow x O.toFlow
