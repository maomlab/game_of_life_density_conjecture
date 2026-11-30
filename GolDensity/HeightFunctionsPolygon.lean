import GolDensity.HeightFunctions

/-!
# The flux polygon: explicit description

`paper/height_functions_period2`, `thm:polygon`.  Fix an orientation `ω₀ = (oH0, oV0)` that is
periodic under a lattice `L`.  Fractional orientations `θ` with the same in-degrees as `ω₀` are
described by their potentials `G` on the faces (`HeightFunctions`): `G` is a potential of `θ - ω₀`
with `θ` in `[0, 1]` exactly when every step of a dual walk satisfies `G (u + d) - G u ≤ b(u, d)`,
where the bound `b(u, d) ∈ {0, 1}` is `1` exactly when the step crosses an arc of `ω₀` from the
walker's left to the walker's right (`feasible_iff`).  A periodic `θ` has periods
`G (f + l) = G f + p l` (`l ∈ L`), and `p l` is the flux of `θ` relative to `ω₀` across a dual walk
of class `l`, so the flux vector of `θ` is determined by `p`.

**Theorem** (`polygon_walks`).  A period map `p` is realized by a periodic fractional orientation
exactly when `p (end - start) ≤ wBound w` for every dual walk `w` whose displacement lies in `L`
(a closed dual walk on the torus); `wBound w` counts the arcs of `ω₀` that `w` crosses from left to
right.  In flux form (`polygon_flux`): exactly when `|Φ_w(ω₀) - 2 p(class w)| ≤ length w` for every
closed dual walk, where `Φ_w(θ) = Φ_w(ω₀) - 2 p(class w)` is the flux of `θ` across `w`
(`flux_walk_shift`): no closed curve carries more flux than its length.  With integer periods the
realizing orientation can be taken integral and periodic (`polygon_integral`): the realizable
fluxes are the lattice points of the polygon.

The paper states the condition for simple non-contractible closed curves; every closed walk
decomposes into simple closed curves with additive bounds and classes, and contractible walks give
no condition once `ω₀` exists, so the two forms are equivalent.  Here the condition is stated for
all closed walks.

The construction (`polygon_walks`, `←`) is the periodic Bellman–Ford potential
`G φ = inf { wBound w + p l : l ∈ L, w a walk from l to φ }`.
-/

namespace HalfBoundary

/-- The four steps of a dual walk between faces. -/
inductive Dir
  | px | nx | py | ny
  deriving DecidableEq

/-- The displacement of a step. -/
def Dir.vec : Dir → ℤ × ℤ
  | .px => (1, 0)
  | .nx => (-1, 0)
  | .py => (0, 1)
  | .ny => (0, -1)

/-- The reversed step. -/
def Dir.rev : Dir → Dir
  | .px => .nx
  | .nx => .px
  | .py => .ny
  | .ny => .py

theorem Dir.vec_rev (d : Dir) : d.rev.vec = -d.vec := by cases d <;> rfl

/-- The bound of a step from the face `u` in direction `d`: `1` if the step crosses its arc of `ω₀`
from left to right, `0` otherwise. -/
def stepBound (oH0 oV0 : ℤ × ℤ → Bool) (u : ℤ × ℤ) : Dir → ℤ
  | .px => 1 - bi (oH0 (u + (1, 0)))
  | .nx => bi (oH0 u)
  | .py => bi (oV0 (u + (0, 1)))
  | .ny => 1 - bi (oV0 u)

theorem stepBound_nonneg (oH0 oV0 : ℤ × ℤ → Bool) (u : ℤ × ℤ) (d : Dir) :
    0 ≤ stepBound oH0 oV0 u d := by
  cases d <;> simp only [stepBound] <;> linarith [bi_nonneg (oH0 (u + (1, 0))), bi_le_one (oH0 (u + (1, 0))),
    bi_nonneg (oH0 u), bi_nonneg (oV0 (u + (0, 1))), bi_le_one (oV0 u)]

theorem stepBound_le_one (oH0 oV0 : ℤ × ℤ → Bool) (u : ℤ × ℤ) (d : Dir) :
    stepBound oH0 oV0 u d ≤ 1 := by
  cases d <;> simp only [stepBound] <;> linarith [bi_nonneg (oH0 (u + (1, 0))),
    bi_le_one (oH0 u), bi_le_one (oV0 (u + (0, 1))), bi_nonneg (oV0 u)]

/-- A step and its reversal: the bounds add up to `1`. -/
theorem stepBound_rev (oH0 oV0 : ℤ × ℤ → Bool) (u : ℤ × ℤ) (d : Dir) :
    stepBound oH0 oV0 u d + stepBound oH0 oV0 (u + d.vec) d.rev = 1 := by
  cases d <;> simp only [stepBound, Dir.vec, Dir.rev]
  · ring
  · have : u + (-1, 0) + (1, 0) = u := by abel
    rw [this]; ring
  · ring
  · have : u + (0, -1) + (0, 1) = u := by abel
    rw [this]; ring

/-- The end face of a walk. -/
def wEnd : ℤ × ℤ → List Dir → ℤ × ℤ
  | f, [] => f
  | f, d :: w => wEnd (f + d.vec) w

/-- The total bound of a walk: the number of arcs of `ω₀` it crosses from left to right. -/
def wBound (oH0 oV0 : ℤ × ℤ → Bool) : ℤ × ℤ → List Dir → ℤ
  | _, [] => 0
  | f, d :: w => stepBound oH0 oV0 f d + wBound oH0 oV0 (f + d.vec) w

theorem wEnd_append (f : ℤ × ℤ) (w w' : List Dir) : wEnd f (w ++ w') = wEnd (wEnd f w) w' := by
  induction w generalizing f with
  | nil => rfl
  | cons d w ih => exact ih _

theorem wBound_append (oH0 oV0 : ℤ × ℤ → Bool) (f : ℤ × ℤ) (w w' : List Dir) :
    wBound oH0 oV0 f (w ++ w') = wBound oH0 oV0 f w + wBound oH0 oV0 (wEnd f w) w' := by
  induction w generalizing f with
  | nil => simp [wBound, wEnd]
  | cons d w ih => simp only [List.cons_append, wBound, wEnd]; rw [ih]; ring

theorem wEnd_add (f l : ℤ × ℤ) (w : List Dir) : wEnd (f + l) w = wEnd f w + l := by
  induction w generalizing f with
  | nil => rfl
  | cons d w ih =>
    simp only [wEnd]
    rw [show f + l + d.vec = f + d.vec + l by abel, ih]

theorem wBound_nonneg (oH0 oV0 : ℤ × ℤ → Bool) (f : ℤ × ℤ) (w : List Dir) :
    0 ≤ wBound oH0 oV0 f w := by
  induction w generalizing f with
  | nil => simp [wBound]
  | cons d w ih => simp only [wBound]; linarith [stepBound_nonneg oH0 oV0 f d, ih (f + d.vec)]

/-- The reversed walk. -/
def wRev (w : List Dir) : List Dir := (w.map Dir.rev).reverse

theorem wEnd_rev (f : ℤ × ℤ) (w : List Dir) : wEnd (wEnd f w) (wRev w) = f := by
  induction w generalizing f with
  | nil => rfl
  | cons d w ih =>
    simp only [wEnd, wRev, List.map_cons, List.reverse_cons, wEnd_append] at ih ⊢
    rw [ih]
    simp only [Dir.vec_rev]
    abel

/-- **Reversal swaps the two crossing directions.** -/
theorem wBound_rev (oH0 oV0 : ℤ × ℤ → Bool) (f : ℤ × ℤ) (w : List Dir) :
    wBound oH0 oV0 (wEnd f w) (wRev w) = w.length - wBound oH0 oV0 f w := by
  induction w generalizing f with
  | nil => simp [wBound, wRev]
  | cons d w ih =>
    have h1 := ih (f + d.vec)
    have h2 := wEnd_rev (f + d.vec) w
    simp only [wEnd, wRev, List.map_cons, List.reverse_cons, wBound_append, List.length_cons,
      wBound] at h1 h2 ⊢
    rw [h1, h2]
    have := stepBound_rev oH0 oV0 f d
    push_cast
    linarith

/-- The step constraints on a potential. -/
def Feasible (oH0 oV0 : ℤ × ℤ → Bool) (G : ℤ × ℤ → ℝ) : Prop :=
  ∀ u d, G (u + d.vec) - G u ≤ stepBound oH0 oV0 u d

/-- **Potentials of fractional orientations are the feasible potentials.** -/
theorem feasible_iff (oH0 oV0 : ℤ × ℤ → Bool) (G : ℤ × ℤ → ℝ) :
    Feasible oH0 oV0 G ↔ ∃ θH θV : ℤ × ℤ → ℝ, (∀ v, 0 ≤ θH v ∧ θH v ≤ 1) ∧
      (∀ v, 0 ≤ θV v ∧ θV v ≤ 1) ∧ IsPotential oH0 oV0 θH θV G := by
  constructor
  · intro h
    refine ⟨fun v => G v - G (v - (1, 0)) + br (oH0 v), fun v => br (oV0 v) - (G v - G (v - (0, 1))),
      fun v => ?_, fun v => ?_, fun v => by ring, fun v => by ring⟩
    · have a := h (v - (1, 0)) .px
      have b := h v .nx
      simp only [stepBound, Dir.vec, sub_add_cancel] at a b
      show 0 ≤ G v - G (v - (1, 0)) + br (oH0 v) ∧ G v - G (v - (1, 0)) + br (oH0 v) ≤ 1
      rw [br_eq]
      have e : v + (-1, 0) = v - (1, 0) := by
        rw [sub_eq_add_neg]; rfl
      rw [e] at b
      push_cast at a b
      constructor <;> linarith
    · have a := h (v - (0, 1)) .py
      have b := h v .ny
      simp only [stepBound, Dir.vec, sub_add_cancel] at a b
      show 0 ≤ br (oV0 v) - (G v - G (v - (0, 1))) ∧ br (oV0 v) - (G v - G (v - (0, 1))) ≤ 1
      rw [br_eq]
      have e : v + (0, -1) = v - (0, 1) := by
        rw [sub_eq_add_neg]; rfl
      rw [e] at b
      push_cast at a b
      constructor <;> linarith
  · rintro ⟨θH, θV, hH, hV, hG1, hG2⟩ u d
    cases d <;> simp only [stepBound, Dir.vec]
    · have := hG1 (u + (1, 0)); rw [add_sub_cancel_right, br_eq] at this
      push_cast; linarith [(hH (u + (1, 0))).2]
    · have := hG1 u
      have e : u + (-1, 0) = u - (1, 0) := by rw [sub_eq_add_neg]; rfl
      rw [e, br_eq] at *
      linarith [(hH u).1]
    · have := hG2 (u + (0, 1)); rw [add_sub_cancel_right, br_eq] at this
      linarith [(hV (u + (0, 1))).1]
    · have := hG2 u
      have e : u + (0, -1) = u - (0, 1) := by rw [sub_eq_add_neg]; rfl
      rw [e, br_eq] at *
      push_cast; linarith [(hV u).2]

/-- Along a walk, a feasible potential increases by at most the bound of the walk. -/
theorem feasible_walk {oH0 oV0 : ℤ × ℤ → Bool} {G : ℤ × ℤ → ℝ} (h : Feasible oH0 oV0 G)
    (f : ℤ × ℤ) (w : List Dir) : G (wEnd f w) - G f ≤ wBound oH0 oV0 f w := by
  induction w generalizing f with
  | nil => simp [wEnd, wBound]
  | cons d w ih =>
    simp only [wEnd, wBound]
    have := ih (f + d.vec)
    have := h f d
    push_cast
    linarith

/-! ## Walks between faces -/

/-- A walk along `k` steps in one direction. -/
theorem wEnd_replicate (f : ℤ × ℤ) (d : Dir) (k : ℕ) :
    wEnd f (List.replicate k d) = f + (k : ℤ) • d.vec := by
  induction k generalizing f with
  | zero => simp [wEnd]
  | succ k ih =>
    rw [List.replicate_succ, wEnd, ih]
    push_cast
    rw [add_smul, one_smul]
    abel

/-- A walk from `a` to `b`. -/
def walkTo (a b : ℤ × ℤ) : List Dir :=
  (if 0 ≤ b.1 - a.1 then List.replicate (b.1 - a.1).toNat .px
    else List.replicate (a.1 - b.1).toNat .nx) ++
  (if 0 ≤ b.2 - a.2 then List.replicate (b.2 - a.2).toNat .py
    else List.replicate (a.2 - b.2).toNat .ny)

theorem wEnd_walkTo (a b : ℤ × ℤ) : wEnd a (walkTo a b) = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold walkTo
  rw [wEnd_append]
  have hx : wEnd (a1, a2) (if 0 ≤ b1 - a1 then List.replicate (b1 - a1).toNat .px
      else List.replicate (a1 - b1).toNat .nx) = (b1, a2) := by
    split_ifs with h
    · rw [wEnd_replicate]; simp only [Dir.vec, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
        Prod.mk_add_mk, add_zero]
      rw [Int.toNat_of_nonneg h]; congr 1; ring
    · rw [wEnd_replicate]; simp only [Dir.vec, Prod.smul_mk, smul_eq_mul, mul_neg, mul_one,
        mul_zero, Prod.mk_add_mk, add_zero]
      rw [Int.toNat_of_nonneg (by omega)]; congr 1; ring
  simp only at hx ⊢
  rw [hx]
  split_ifs with h
  · rw [wEnd_replicate]; simp only [Dir.vec, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      Prod.mk_add_mk, add_zero]
    rw [Int.toNat_of_nonneg h]; congr 1; ring
  · rw [wEnd_replicate]; simp only [Dir.vec, Prod.smul_mk, smul_eq_mul, mul_neg, mul_one,
      mul_zero, Prod.mk_add_mk, add_zero]
    rw [Int.toNat_of_nonneg (by omega)]; congr 1; ring

/-! ## The polygon -/

variable (L : AddSubgroup (ℤ × ℤ)) (oH0 oV0 : ℤ × ℤ → Bool)

/-- `ω₀` is `L`-periodic. -/
def Periodic : Prop := ∀ l ∈ L, ∀ v, oH0 (v + l) = oH0 v ∧ oV0 (v + l) = oV0 v

theorem stepBound_add {L oH0 oV0} (hp : Periodic L oH0 oV0) {l : ℤ × ℤ} (hl : l ∈ L)
    (u : ℤ × ℤ) (d : Dir) : stepBound oH0 oV0 (u + l) d = stepBound oH0 oV0 u d := by
  cases d <;> simp only [stepBound]
  · rw [show u + l + (1, 0) = u + (1, 0) + l by abel, (hp l hl _).1]
  · rw [(hp l hl _).1]
  · rw [show u + l + (0, 1) = u + (0, 1) + l by abel, (hp l hl _).2]
  · rw [(hp l hl _).2]

theorem wBound_add {L oH0 oV0} (hp : Periodic L oH0 oV0) {l : ℤ × ℤ} (hl : l ∈ L)
    (f : ℤ × ℤ) (w : List Dir) : wBound oH0 oV0 (f + l) w = wBound oH0 oV0 f w := by
  induction w generalizing f with
  | nil => rfl
  | cons d w ih =>
    simp only [wBound]
    rw [stepBound_add hp hl, show f + l + d.vec = f + d.vec + l by abel, ih]

/-- `p` is realized: some fractional orientation with the in-degrees of `ω₀` has a potential with
periods `p` on `L`. -/
def Realized (p : ℤ × ℤ →+ ℝ) : Prop :=
  ∃ G, Feasible oH0 oV0 G ∧ ∀ l ∈ L, ∀ f, G (f + l) = G f + p l

/-- The walk condition: no closed dual walk is crossed from left to right fewer than `p` times. -/
def WalkCondition (p : ℤ × ℤ →+ ℝ) : Prop :=
  ∀ f (w : List Dir), wEnd f w - f ∈ L → p (wEnd f w - f) ≤ wBound oH0 oV0 f w

/-- Infima of two sets that differ by a translation. -/
theorem sInf_shift {A B : Set ℝ} (c : ℝ) (hA : A.Nonempty) (hB : B.Nonempty) (hAb : BddBelow A)
    (hBb : BddBelow B) (h : ∀ r, r ∈ A ↔ r - c ∈ B) : sInf A = sInf B + c := by
  apply le_antisymm
  · have : sInf A - c ≤ sInf B := le_csInf hB fun b hb => by
      have : b + c ∈ A := (h _).2 (by simpa using hb)
      have := csInf_le hAb this; linarith
    linarith
  · have : sInf B + c ≤ sInf A := le_csInf hA fun a ha => by
      have := csInf_le hBb ((h a).1 ha); linarith
    linarith

/-- **The flux polygon, explicit description.**  A period map `p` is realized by an `L`-periodic
fractional orientation with the in-degrees of `ω₀` if and only if every closed dual walk crosses at
least `p (class)` arcs of `ω₀` from left to right. -/
theorem polygon_walks (hp : Periodic L oH0 oV0) (p : ℤ × ℤ →+ ℝ) :
    Realized L oH0 oV0 p ↔ WalkCondition L oH0 oV0 p := by
  constructor
  · rintro ⟨G, hG, hper⟩ f w hw
    have h1 := feasible_walk hG f w
    have h2 := hper _ hw f
    rw [show f + (wEnd f w - f) = wEnd f w by abel] at h2
    linarith
  · intro hc
    -- the periodic Bellman–Ford potential
    let S : ℤ × ℤ → Set ℝ := fun φ =>
      {r | ∃ l ∈ L, ∃ w : List Dir, wEnd l w = φ ∧ r = wBound oH0 oV0 l w + p l}
    have hne : ∀ φ, (S φ).Nonempty := fun φ =>
      ⟨_, 0, L.zero_mem, walkTo 0 φ, wEnd_walkTo 0 φ, rfl⟩
    have hbdd : ∀ φ, BddBelow (S φ) := by
      intro φ
      refine ⟨-(wBound oH0 oV0 φ (walkTo φ 0) : ℝ), ?_⟩
      rintro r ⟨l, hl, w, hw, rfl⟩
      have h := hc l (w ++ walkTo φ 0) (by
        rw [wEnd_append, hw, wEnd_walkTo, zero_sub]; exact L.neg_mem hl)
      rw [wEnd_append, hw, wEnd_walkTo, zero_sub, map_neg, wBound_append, hw] at h
      push_cast at h
      linarith
    refine ⟨fun φ => sInf (S φ), ?_, ?_⟩
    · intro u d
      have : sInf (S (u + d.vec)) - stepBound oH0 oV0 u d ≤ sInf (S u) :=
        le_csInf (hne u) fun r hr => by
          obtain ⟨l, hl, w, hw, rfl⟩ := hr
          have hm : wBound oH0 oV0 l w + p l + stepBound oH0 oV0 u d ∈ S (u + d.vec) := by
            refine ⟨l, hl, w ++ [d], by rw [wEnd_append, hw]; rfl, ?_⟩
            rw [wBound_append, hw]; simp only [wBound]; push_cast; ring
          have := csInf_le (hbdd _) hm
          linarith
      simp only
      linarith
    · intro l hl f
      apply sInf_shift (p l) (hne _) (hne _) (hbdd _) (hbdd _)
      intro r
      constructor
      · rintro ⟨l', hl', w, hw, rfl⟩
        refine ⟨l' - l, L.sub_mem hl' hl, w, ?_, ?_⟩
        · rw [sub_eq_add_neg, wEnd_add, hw]; abel
        · rw [sub_eq_add_neg l' l, wBound_add hp (L.neg_mem hl), map_add, map_neg]; ring
      · rintro ⟨l', hl', w, hw, hr⟩
        refine ⟨l' + l, L.add_mem hl' hl, w, ?_, ?_⟩
        · rw [wEnd_add, hw]
        · rw [wBound_add hp hl, map_add]; linarith

/-! ## Flux form -/

/-- The flux of a fractional orientation `θ` across one step of a dual walk: the amount crossing
from the walker's left to its right minus the amount crossing from right to left. -/
def fluxStep (θH θV : ℤ × ℤ → ℝ) (u : ℤ × ℤ) : Dir → ℝ
  | .px => 1 - 2 * θH (u + (1, 0))
  | .nx => 2 * θH u - 1
  | .py => 2 * θV (u + (0, 1)) - 1
  | .ny => 1 - 2 * θV u

/-- The flux across a dual walk. -/
def fluxWalk (θH θV : ℤ × ℤ → ℝ) : ℤ × ℤ → List Dir → ℝ
  | _, [] => 0
  | f, d :: w => fluxStep θH θV f d + fluxWalk θH θV (f + d.vec) w

/-- **The flux shift**: across a dual walk, the flux of `θ` is the flux of `ω₀` minus twice the
increase of the potential of `θ - ω₀`. -/
theorem flux_walk_shift {θH θV G : ℤ × ℤ → ℝ} (hG : IsPotential oH0 oV0 θH θV G) (f : ℤ × ℤ)
    (w : List Dir) :
    fluxWalk θH θV f w = fluxWalk (fun v => br (oH0 v)) (fun v => br (oV0 v)) f w -
      2 * (G (wEnd f w) - G f) := by
  induction w generalizing f with
  | nil => simp [fluxWalk, wEnd]
  | cons d w ih =>
    simp only [fluxWalk, wEnd]
    rw [ih]
    cases d <;> simp only [fluxStep, Dir.vec]
    · have := hG.1 (f + (1, 0)); rw [add_sub_cancel_right] at this; linarith
    · have := hG.1 f
      have e : f + (-1, 0) = f - (1, 0) := by rw [sub_eq_add_neg]; rfl
      rw [e]; linarith
    · have := hG.2 (f + (0, 1)); rw [add_sub_cancel_right] at this; linarith
    · have := hG.2 f
      have e : f + (0, -1) = f - (0, 1) := by rw [sub_eq_add_neg]; rfl
      rw [e]; linarith

/-- The flux of `ω₀` across a walk is twice its bound minus its length. -/
theorem flux_walk_ref (f : ℤ × ℤ) (w : List Dir) :
    fluxWalk (fun v => br (oH0 v)) (fun v => br (oV0 v)) f w =
      2 * (wBound oH0 oV0 f w : ℝ) - w.length := by
  induction w generalizing f with
  | nil => simp [fluxWalk, wBound]
  | cons d w ih =>
    simp only [fluxWalk, wBound, List.length_cons]
    rw [ih]
    cases d <;> simp only [fluxStep, stepBound, Dir.vec] <;> rw [br_eq] <;> push_cast <;> ring

/-- **The flux polygon in flux form.**  A period map `p` is realized if and only if, for every
closed dual walk `w` (displacement in `L`), the flux it would carry, `Φ_w(ω₀) - 2 p(class w)`, is at
most its length in absolute value. -/
theorem polygon_flux (hp : Periodic L oH0 oV0) (p : ℤ × ℤ →+ ℝ) :
    Realized L oH0 oV0 p ↔ ∀ f (w : List Dir), wEnd f w - f ∈ L →
      |fluxWalk (fun v => br (oH0 v)) (fun v => br (oV0 v)) f w - 2 * p (wEnd f w - f)| ≤
        w.length := by
  rw [polygon_walks L oH0 oV0 hp p]
  constructor
  · intro hc f w hw
    have h1 := hc f w hw
    have h2 := hc (wEnd f w) (wRev w) (by rw [wEnd_rev, ← neg_sub]; exact L.neg_mem hw)
    rw [wEnd_rev, wBound_rev, ← neg_sub, map_neg] at h2
    rw [flux_walk_ref, abs_le]
    push_cast at h2
    constructor <;> linarith
  · intro hc f w hw
    have h := hc f w hw
    rw [flux_walk_ref, abs_le] at h
    linarith [h.1]

/-- **Integral fluxes are realized by orientations.**  If `p` takes integer values on `L` and
satisfies the walk condition, there is an `L`-periodic orientation with the in-degrees of `ω₀` and
an integer potential of its difference with `ω₀` that has periods `p`. -/
theorem polygon_integral (hp : Periodic L oH0 oV0) (p : ℤ × ℤ →+ ℝ)
    (hint : ∀ l ∈ L, ∃ k : ℤ, p l = k) (hc : WalkCondition L oH0 oV0 p) :
    ∃ (oH oV : ℤ × ℤ → Bool) (g : ℤ × ℤ → ℤ), Periodic L oH oV ∧
      (∀ v, indeg oH oV v = indeg oH0 oV0 v) ∧
      (∀ v, g v - g (v - (1, 0)) = bi (oH v) - bi (oH0 v)) ∧
      (∀ v, g v - g (v - (0, 1)) = bi (oV0 v) - bi (oV v)) ∧
      ∀ l ∈ L, ∀ f, (g (f + l) : ℝ) = g f + p l := by
  obtain ⟨G, hG, hper⟩ := (polygon_walks L oH0 oV0 hp p).2 hc
  obtain ⟨θH, θV, hH, hV, hpot⟩ := (feasible_iff oH0 oV0 G).1 hG
  obtain ⟨oH, oV, hdeg, h1, h2, h3⟩ := round_orientation oH0 oV0 θH θV hH hV G hpot
  have hgp : ∀ l (hl : l ∈ L) f, ⌊G (f + l)⌋ = ⌊G f⌋ + (Classical.choose (hint l hl)) := by
    intro l hl f
    exact h3 f l _ (by rw [hper l hl f, ← Classical.choose_spec (hint l hl)])
  refine ⟨oH, oV, fun v => ⌊G v⌋, ?_, hdeg, h1, h2, ?_⟩
  · intro l hl v
    have eH := h1 (v + l)
    have eH' := h1 v
    have eV := h2 (v + l)
    have eV' := h2 v
    rw [show v + l - (1, 0) = v - (1, 0) + l by abel, hgp l hl, hgp l hl, (hp l hl v).1] at eH
    rw [show v + l - (0, 1) = v - (0, 1) + l by abel, hgp l hl, hgp l hl, (hp l hl v).2] at eV
    have bi_inj : ∀ a b : Bool, bi a = bi b → a = b := by
      intro a b h; cases a <;> cases b <;> simp_all [bi]
    exact ⟨bi_inj _ _ (by linarith), bi_inj _ _ (by linarith)⟩
  · intro l hl f
    simp only
    rw [hgp l hl f]
    push_cast
    rw [← Classical.choose_spec (hint l hl)]

end HalfBoundary
