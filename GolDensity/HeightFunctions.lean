import GolDensity.HalfBoundaryOrientation

/-!
# Height functions for HB orientations

Two results of `paper/height_functions_period2/height_functions_period2.tex`.

**Monotone path form of HB** (`prop:monotone`).  Compare an orientation with the reference
orientation in which every edge points in the positive coordinate direction (every cell then has
in-degree 2).  The edges where they differ form a `0/1` flow along the reference orientation, and the
capacity condition says that this flow has net inflow at least `2 - cap`: at least `1` at stators,
`0` at rotors and `-1` at dead cells.  So an HB orientation is the same thing as a set of edges,
read as unit flows in the positive directions, that brings one unit to every stator, takes at most
one unit from every dead cell, and takes nothing from a rotor (`MonotoneFlow`,
`MonotoneFlow.toOrientation`, `HBOrientation.toMonotoneFlow`, `period2_density_of_monotoneFlow`).
Decomposed into paths, it is a family of edge-disjoint monotone lattice paths from distinct dead
cells to the stators.

**Rounding of height functions** (the integrality step of `thm:polygon`, the flux polygon).  Let
`ω₀` be an orientation and `θ` a fractional orientation (edge values in `[0, 1]`) with the same
in-degree at every cell.  The difference `θ - ω₀` is a circulation, so it is the discrete curl of
a real potential `G` on the faces (`exists_potential`); `G` is unique up to a constant
(`potential_unique`).  The flux of `θ` relative to `ω₀` across a dual path from face `f` to face
`f + l` is `G (f + l) - G f`.  Rounding `G` down gives an integer potential `⌊G⌋`, which is the
potential of an honest orientation `ω` with the same in-degrees as `ω₀` (so an HB orientation if
`ω₀` is one) and with the same relative flux as `θ` across every dual path whose relative flux
under `θ` is an integer (`round_orientation`).  On a torus (an `l`-periodic configuration), if `θ` and
`ω₀` are `l`-periodic and the flux of `θ` relative to `ω₀` across the period `l` is an integer, then
`ω` is `l`-periodic too (`round_orientation_periodic`).  This is the step that turns a point of the
fractional flux polygon, of the right parity, into a realizable flux.

Conventions are those of `HalfBoundaryOrientation`: `oH v` says that the edge from `v` to
`v + (0, 1)` points away from `v`, `oV v` the same for the edge to `v + (1, 0)`.  The face `f` is the
unit square with lower corner `f`; the edge `oH v` separates the faces `v - (1, 0)` and `v`, the
edge `oV v` the faces `v - (0, 1)` and `v`.
-/

namespace HalfBoundary

/-- `1` for `true`, `0` for `false`. -/
def bi (b : Bool) : ℤ := if b then 1 else 0

theorem bi_nonneg (b : Bool) : 0 ≤ bi b := by cases b <;> simp [bi]

theorem bi_le_one (b : Bool) : bi b ≤ 1 := by cases b <;> simp [bi]

/-- The in-degree as an integer. -/
theorem indeg_eq (oH oV : ℤ × ℤ → Bool) (v : ℤ × ℤ) :
    (indeg oH oV v : ℤ) =
      (1 - bi (oH v)) + (1 - bi (oV v)) + bi (oH (v - (0, 1))) + bi (oV (v - (1, 0))) := by
  unfold indeg bi
  cases oH v <;> cases oV v <;> cases oH (v - (0, 1)) <;> cases oV (v - (1, 0)) <;> simp

/-! ## The monotone path form -/

/-- A monotone flow: a set of edges (`pH v`: the edge from `v` to `v + (0, 1)`; `pV v`: the edge to
`v + (1, 0)`), each carrying one unit in the positive direction, with net inflow at least
`2 - cap`. -/
structure MonotoneFlow (x : Config) where
  pH : ℤ × ℤ → Bool
  pV : ℤ × ℤ → Bool
  inflow : ∀ v, (2 : ℤ) + bi (pH v) + bi (pV v) ≤
    (cap x v : ℤ) + bi (pH (v - (0, 1))) + bi (pV (v - (1, 0)))

/-- A monotone flow gives an HB orientation: reverse the reference orientation on its edges. -/
def MonotoneFlow.toOrientation {x : Config} (M : MonotoneFlow x) : HBOrientation x where
  oH v := !M.pH v
  oV v := !M.pV v
  le_cap v := by
    have h := M.inflow v
    have e := indeg_eq (fun v => !M.pH v) (fun v => !M.pV v) v
    have : (indeg (fun v => !M.pH v) (fun v => !M.pV v) v : ℤ) ≤ cap x v := by
      rw [e]
      have h1 : ∀ b : Bool, bi (!b) = 1 - bi b := by intro b; cases b <;> simp [bi]
      simp only [h1]
      linarith
    exact_mod_cast this

/-- Conversely, an HB orientation gives a monotone flow: its edges that point in the negative
direction. -/
def HBOrientation.toMonotoneFlow {x : Config} (O : HBOrientation x) : MonotoneFlow x where
  pH v := !O.oH v
  pV v := !O.oV v
  inflow v := by
    have h : (indeg O.oH O.oV v : ℤ) ≤ cap x v := by exact_mod_cast O.le_cap v
    rw [indeg_eq] at h
    have h1 : ∀ b : Bool, bi (!b) = 1 - bi b := by intro b; cases b <;> simp [bi]
    simp only [h1]
    linarith

open HalfBoundary in
/-- **The monotone path form bounds the density.**  If the stators can be supplied by unit flows
along edges in the positive directions, from dead cells (at most one unit each), with rotors
neither emitting nor absorbing net flow beyond what they receive, the period-2 density is at most
`1/2`. -/
theorem period2_density_of_monotoneFlow (x : Config) (M : MonotoneFlow x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε :=
  period2_density_of_orientation x M.toOrientation

/-! ## Rounding of height functions -/

/-- `1` for `true`, `0` for `false`, as a real number. -/
def br (b : Bool) : ℝ := if b then 1 else 0

theorem br_eq (b : Bool) : br b = (bi b : ℝ) := by cases b <;> simp [br, bi]

/-- `G` is a potential of the fractional orientation `θ` relative to the orientation `ω₀`: its
differences across the edges are the edge values of `θ - ω₀` (with the orientation of the dual edge
fixed by the conventions of the module docstring). -/
def IsPotential (oH0 oV0 : ℤ × ℤ → Bool) (θH θV : ℤ × ℤ → ℝ) (G : ℤ × ℤ → ℝ) : Prop :=
  (∀ v, G v - G (v - (1, 0)) = θH v - br (oH0 v)) ∧
    (∀ v, G v - G (v - (0, 1)) = br (oV0 v) - θV v)

/-- The fractional in-degree. -/
def fracIndeg (θH θV : ℤ × ℤ → ℝ) (v : ℤ × ℤ) : ℝ :=
  (1 - θH v) + (1 - θV v) + θH (v - (0, 1)) + θV (v - (1, 0))

/-- Partial sums over `ℤ`: `psum f 0 = 0` and `psum f n - psum f (n - 1) = f n`. -/
noncomputable def psum (f : ℤ → ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then ∑ k ∈ Finset.Ioc 0 n, f k else -∑ k ∈ Finset.Ioc n 0, f k

theorem psum_sub (f : ℤ → ℝ) (n : ℤ) : psum f n - psum f (n - 1) = f n := by
  unfold psum
  rcases lt_trichotomy n 0 with h | h | h
  · have h1 : ¬ 0 ≤ n := by omega
    have h2 : ¬ 0 ≤ n - 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    have : Finset.Ioc (n - 1) 0 = insert n (Finset.Ioc n 0) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
    ring
  · subst h
    simp [show Finset.Ioc (-1 : ℤ) 0 = {0} from by ext k; simp; omega]
  · have h1 : 0 ≤ n := by omega
    have h2 : 0 ≤ n - 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    have : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
    ring

/-- Induction over `ℤ` in both directions. -/
theorem int_induction {P : ℤ → Prop} (h0 : P 0) (hs : ∀ n, P (n - 1) ↔ P n) : ∀ n, P n := by
  intro n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ k ih => exact (hs (k + 1)).1 (by simpa using ih)
  | pred k ih => exact (hs (-k)).2 (by simpa using ih)

/-- **A circulation has a potential.**  If `θ` and `ω₀` give every cell the same in-degree, then
`θ - ω₀` has a real potential on the faces. -/
theorem exists_potential (oH0 oV0 : ℤ × ℤ → Bool) (θH θV : ℤ × ℤ → ℝ)
    (hsat : ∀ v, fracIndeg θH θV v = (indeg oH0 oV0 v : ℝ)) :
    ∃ G, IsPotential oH0 oV0 θH θV G := by
  set dH : ℤ × ℤ → ℝ := fun v => θH v - br (oH0 v) with hdH
  set dV : ℤ × ℤ → ℝ := fun v => br (oV0 v) - θV v with hdV
  -- conservation at the cell (a, b)
  have cons : ∀ a b : ℤ, dH (a, b) - dH (a, b - 1) = dV (a, b) - dV (a - 1, b) := by
    intro a b
    have h := hsat (a, b)
    have e := indeg_eq oH0 oV0 (a, b)
    unfold fracIndeg at h
    have e' : (indeg oH0 oV0 (a, b) : ℝ) =
        (1 - br (oH0 (a, b))) + (1 - br (oV0 (a, b))) +
          br (oH0 ((a, b) - (0, 1))) + br (oV0 ((a, b) - (1, 0))) := by
      rw [br_eq, br_eq, br_eq, br_eq]; exact_mod_cast e
    rw [e'] at h
    simp only [Prod.mk_sub_mk, sub_zero] at h
    simp only [hdH, hdV]
    linarith
  refine ⟨fun v => psum (fun a => dH (a, 0)) v.1 + psum (fun b => dV (v.1, b)) v.2, ?_, ?_⟩
  · rintro ⟨a, b⟩
    simp only [Prod.mk_sub_mk, sub_zero]
    have key : ∀ b : ℤ, psum (fun b => dV (a, b)) b - psum (fun b => dV (a - 1, b)) b =
        dH (a, b) - dH (a, 0) := by
      refine int_induction (by simp [psum]) fun n => ?_
      have h1 := psum_sub (fun b => dV (a, b)) n
      have h2 := psum_sub (fun b => dV (a - 1, b)) n
      have h3 := cons a n
      beta_reduce at h1 h2
      constructor <;> intro h <;> linarith
    have h0 := psum_sub (fun a => dH (a, 0)) a
    have hk := key b
    beta_reduce at h0
    show _ = dH (a, b)
    linarith
  · rintro ⟨a, b⟩
    simp only [Prod.mk_sub_mk, sub_zero]
    have h := psum_sub (fun b => dV (a, b)) b
    beta_reduce at h
    show _ = dV (a, b)
    linarith

/-- Potentials are unique up to an additive constant. -/
theorem potential_unique {oH0 oV0 : ℤ × ℤ → Bool} {θH θV : ℤ × ℤ → ℝ} {G G' : ℤ × ℤ → ℝ}
    (h : IsPotential oH0 oV0 θH θV G) (h' : IsPotential oH0 oV0 θH θV G') :
    ∀ v, G v - G' v = G (0, 0) - G' (0, 0) := by
  have row : ∀ a b : ℤ, G (a, b) - G' (a, b) = G (a, 0) - G' (a, 0) := by
    intro a
    refine int_induction (by simp) fun n => ?_
    have h1 := h.2 (a, n); have h2 := h'.2 (a, n)
    simp only [Prod.mk_sub_mk, sub_zero] at h1 h2
    constructor <;> intro e <;> linarith
  have col : ∀ a : ℤ, G (a, 0) - G' (a, 0) = G (0, 0) - G' (0, 0) := by
    refine int_induction (by simp) fun n => ?_
    have h1 := h.1 (n, 0); have h2 := h'.1 (n, 0)
    simp only [Prod.mk_sub_mk, sub_zero] at h1 h2
    constructor <;> intro e <;> linarith
  rintro ⟨a, b⟩
  rw [row, col]

/-- Rounding down keeps unit difference bounds: if `lo ≤ a - a' ≤ lo + 1` with `lo` an integer,
then `lo ≤ ⌊a⌋ - ⌊a'⌋ ≤ lo + 1`. -/
theorem floor_sub_bounds {a a' : ℝ} {lo : ℤ} (h1 : (lo : ℝ) ≤ a - a') (h2 : a - a' ≤ lo + 1) :
    lo ≤ ⌊a⌋ - ⌊a'⌋ ∧ ⌊a⌋ - ⌊a'⌋ ≤ lo + 1 := by
  constructor
  · have : ⌊a' + lo⌋ ≤ ⌊a⌋ := Int.floor_mono (by linarith)
    rw [Int.floor_add_intCast] at this
    linarith
  · have : ⌊a⌋ ≤ ⌊a' + ((lo + 1 : ℤ) : ℝ)⌋ := Int.floor_mono (by push_cast; linarith)
    rw [Int.floor_add_intCast] at this
    linarith

/-- The value of `bi` determined by an integer in `{0, 1}`. -/
theorem bi_decide {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ 1) : bi (decide (k = 1)) = k := by
  unfold bi
  by_cases hk : k = 1
  · simp [hk]
  · simp [hk]; omega

/-- **Rounding a height function.**  Let `ω₀` be an orientation, `θ` a fractional orientation and
`G` a potential of `θ - ω₀`.  Then `⌊G⌋` is the potential of an orientation `ω` with the same
in-degree as `ω₀` at every cell, and `⌊G⌋` has the same increment as `G` along every translation
`l` and from every face `f` for which that increment is an integer: across every dual path whose
flux under `θ` relative to `ω₀` is an integer, `ω` and `θ` have the same flux. -/
theorem round_orientation (oH0 oV0 : ℤ × ℤ → Bool) (θH θV : ℤ × ℤ → ℝ)
    (hθH : ∀ v, 0 ≤ θH v ∧ θH v ≤ 1) (hθV : ∀ v, 0 ≤ θV v ∧ θV v ≤ 1)
    (G : ℤ × ℤ → ℝ) (hG : IsPotential oH0 oV0 θH θV G) :
    ∃ oH oV : ℤ × ℤ → Bool,
      (∀ v, indeg oH oV v = indeg oH0 oV0 v) ∧
      (∀ v, ⌊G v⌋ - ⌊G (v - (1, 0))⌋ = bi (oH v) - bi (oH0 v)) ∧
      (∀ v, ⌊G v⌋ - ⌊G (v - (0, 1))⌋ = bi (oV0 v) - bi (oV v)) ∧
      (∀ f l : ℤ × ℤ, ∀ c : ℤ, G (f + l) = G f + c → ⌊G (f + l)⌋ = ⌊G f⌋ + c) := by
  set g : ℤ × ℤ → ℤ := fun v => ⌊G v⌋ with hg
  -- the rounded differences across each edge are in the right range
  have bH : ∀ v, 0 ≤ g v - g (v - (1, 0)) + bi (oH0 v) ∧ g v - g (v - (1, 0)) + bi (oH0 v) ≤ 1 := by
    intro v
    have e := hG.1 v
    have hb := br_eq (oH0 v)
    obtain ⟨l1, l2⟩ := floor_sub_bounds (a := G v) (a' := G (v - (1, 0))) (lo := -bi (oH0 v))
      (by push_cast; linarith [(hθH v).1]) (by push_cast; linarith [(hθH v).2])
    simp only [hg]
    constructor <;> linarith
  have bV : ∀ v, 0 ≤ bi (oV0 v) - (g v - g (v - (0, 1))) ∧ bi (oV0 v) - (g v - g (v - (0, 1))) ≤ 1 := by
    intro v
    have e := hG.2 v
    have hb := br_eq (oV0 v)
    obtain ⟨l1, l2⟩ := floor_sub_bounds (a := G v) (a' := G (v - (0, 1))) (lo := bi (oV0 v) - 1)
      (by push_cast; linarith [(hθV v).2]) (by push_cast; linarith [(hθV v).1])
    simp only [hg]
    constructor <;> linarith
  refine ⟨fun v => decide (g v - g (v - (1, 0)) + bi (oH0 v) = 1),
    fun v => decide (bi (oV0 v) - (g v - g (v - (0, 1))) = 1), ?_, ?_, ?_, ?_⟩
  · intro v
    have eH : ∀ w, bi (decide (g w - g (w - (1, 0)) + bi (oH0 w) = 1)) =
        g w - g (w - (1, 0)) + bi (oH0 w) := fun w => bi_decide (bH w).1 (bH w).2
    have eV : ∀ w, bi (decide (bi (oV0 w) - (g w - g (w - (0, 1))) = 1)) =
        bi (oV0 w) - (g w - g (w - (0, 1))) := fun w => bi_decide (bV w).1 (bV w).2
    have : (indeg (fun v => decide (g v - g (v - (1, 0)) + bi (oH0 v) = 1))
        (fun v => decide (bi (oV0 v) - (g v - g (v - (0, 1))) = 1)) v : ℤ) = indeg oH0 oV0 v := by
      rw [indeg_eq, indeg_eq, eH, eV, eH, eV]
      have c1 : v - (0, 1) - (1, 0) = v - (1, 0) - (0, 1) := by abel
      rw [c1]
      ring
    exact_mod_cast this
  · intro v
    rw [bi_decide (bH v).1 (bH v).2]
    ring
  · intro v
    rw [bi_decide (bV v).1 (bV v).2]
    ring
  · intro f l c h
    rw [h, Int.floor_add_intCast]

/-- **On a torus the rounded orientation is periodic.**  If `ω₀` is `l`-periodic and the potential
`G` of `θ - ω₀` increases by the same integer `c` along `l` from every face (the flux of `θ`
relative to `ω₀` across the period `l` is the integer `c`), then the rounded orientation of
`round_orientation` is `l`-periodic as well. -/
theorem round_orientation_periodic (oH0 oV0 : ℤ × ℤ → Bool) (G : ℤ × ℤ → ℝ) (l : ℤ × ℤ) (c : ℤ)
    (hH : ∀ v, oH0 (v + l) = oH0 v) (hV : ∀ v, oV0 (v + l) = oV0 v)
    (hc : ∀ f, G (f + l) = G f + c) (v : ℤ × ℤ) :
    decide (⌊G (v + l)⌋ - ⌊G (v + l - (1, 0))⌋ + bi (oH0 (v + l)) = 1) =
        decide (⌊G v⌋ - ⌊G (v - (1, 0))⌋ + bi (oH0 v) = 1) ∧
      decide (bi (oV0 (v + l)) - (⌊G (v + l)⌋ - ⌊G (v + l - (0, 1))⌋) = 1) =
        decide (bi (oV0 v) - (⌊G v⌋ - ⌊G (v - (0, 1))⌋) = 1) := by
  have s1 : v + l - (1, 0) = v - (1, 0) + l := by abel
  have s2 : v + l - (0, 1) = v - (0, 1) + l := by abel
  rw [s1, s2, hc, hc, hc, Int.floor_add_intCast, Int.floor_add_intCast, Int.floor_add_intCast, hH, hV]
  constructor <;> congr 1 <;> ring_nf

/-- **The flux polygon, integrality.**  An HB orientation `O₀` and a fractional orientation `θ`
with the same in-degrees (on a density-1/2 torus: a fractional saturated orientation) give, for
every potential `G` of `θ - O₀`, an HB orientation whose potential `⌊G⌋` has the same integer
increments as `G`; that is, an HB orientation with the same flux as `θ` across every dual path on
which the flux of `θ` relative to `O₀` is an integer. -/
theorem flux_polygon_integral (x : Config) (O0 : HBOrientation x) (θH θV : ℤ × ℤ → ℝ)
    (hθH : ∀ v, 0 ≤ θH v ∧ θH v ≤ 1) (hθV : ∀ v, 0 ≤ θV v ∧ θV v ≤ 1)
    (hsat : ∀ v, fracIndeg θH θV v = (indeg O0.oH O0.oV v : ℝ)) :
    (∃ G, IsPotential O0.oH O0.oV θH θV G) ∧
    ∀ G, IsPotential O0.oH O0.oV θH θV G →
      ∃ O : HBOrientation x,
        (∀ v, ⌊G v⌋ - ⌊G (v - (1, 0))⌋ = bi (O.oH v) - bi (O0.oH v)) ∧
        (∀ v, ⌊G v⌋ - ⌊G (v - (0, 1))⌋ = bi (O0.oV v) - bi (O.oV v)) ∧
        (∀ f l : ℤ × ℤ, ∀ c : ℤ, G (f + l) = G f + c → ⌊G (f + l)⌋ = ⌊G f⌋ + c) := by
  refine ⟨exists_potential _ _ _ _ hsat, fun G hG => ?_⟩
  obtain ⟨oH, oV, hdeg, h1, h2, h3⟩ := round_orientation _ _ θH θV hθH hθV G hG
  exact ⟨⟨oH, oV, fun v => (hdeg v).le.trans (O0.le_cap v)⟩, h1, h2, h3⟩

end HalfBoundary
