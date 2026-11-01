import Mathlib

/-!
# Fixed definitions (verbatim from `OBJECTIVES.md`; do not modify)
-/

/-- A Game of Life configuration on ℤ²; `true` = live. -/
abbrev Config := ℤ × ℤ → Bool

/-- The eight Moore-neighbourhood offsets. -/
def offsets : Finset (ℤ × ℤ) :=
  (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).erase (0, 0)

/-- Number of live neighbours of `v`. -/
def liveNeighbors (x : Config) (v : ℤ × ℤ) : ℕ :=
  (offsets.filter (fun d => x (v + d) = true)).card

/-- One step of Conway's Game of Life, rule B3/S23. -/
def life (x : Config) : Config := fun v =>
  let k := liveNeighbors x v
  if x v then (k == 2 || k == 3) else k == 3

/-- The n × n box with lower-left corner `v`. -/
def box (v : ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico v.1 (v.1 + (n : ℤ)) ×ˢ Finset.Ico v.2 (v.2 + (n : ℤ))

/-- Number of live cells of `x` in `S`. -/
def liveCount (x : Config) (S : Finset (ℤ × ℤ)) : ℕ :=
  (S.filter (fun v => x v = true)).card

/-- Density of live cells in `box v n`, averaged over the phases
    `x, life x, …, life^[p-1] x`. -/
noncomputable def phaseAvgDensity (x : Config) (p : ℕ) (v : ℤ × ℤ) (n : ℕ) : ℝ :=
  (∑ t ∈ Finset.range p, (liveCount (life^[t] x) (box v n) : ℝ)) / ((p : ℝ) * (n : ℝ) ^ 2)
