import GolDensity.Rigidity

/-!
# Complementary period-2 oscillators are double stripes

A period-2 oscillator all of whose cells are rotors, i.e. `life A = !A` and `life (!A) = A`, is a
double stripe: the rows (or the columns) follow the pattern `1100` with period 4
(`complementary_double_stripes`, `all_rotor_double_stripes`).  No spectral argument and no
Herva–Kari: the proof is local.

* An all-rotor 5 × 5 patch has a double-stripe 3 × 3 interior.  With rows of five cells
  (`Fin 32`), `E a b c` says that both equations hold at the three middle cells of row `b`.  The
  rows of a 5 × 5 patch give `E` three times; the middle triple `(b, c, d)` then has a predecessor
  pair and a successor pair, and three kernel checks over `32³` triples (`pred_ok`, `succ_ok`,
  `local_ok`; masks from `search/complementary_masks.py`) show that its 3 × 3 window is
  horizontal (rows constant, the first and last row differ) or vertical.
* So every 3 × 3 window is horizontal or vertical (`window`).  Two neighbouring windows have the
  same orientation (a vertical window next to a horizontal one would make a column, or a row, of
  the horizontal one both constant and not), so all windows have the orientation of the one at
  the origin.  Horizontal everywhere means `A (x + 1, y) = A (x, y)` and `A (x, y + 2) = !A (x, y)`,
  which is a double stripe; the vertical case is the transpose.
-/

namespace Complementary

open Rigidity

/-! ## The finite part -/

/-- Cell `i` of a row of five cells (bit `i` = column `x - 2 + i`). -/
def rb (r : Fin 32) (i : ℕ) : Bool := r.val.testBit i

/-- Both equations (`life A = !A`, `life (!A) = A`) at cell `i` of the middle row `b` of the rows
`a, b, c` (`y - 1, y, y + 1`). -/
def E1 (a b c : Fin 32) (i : ℕ) : Bool :=
  eqn (rb b i) (rb a (i - 1)) (rb b (i - 1)) (rb c (i - 1)) (rb a i) (rb c i) (rb a (i + 1))
      (rb b (i + 1)) (rb c (i + 1)) (!rb b i) &&
    eqn (!rb b i) (!rb a (i - 1)) (!rb b (i - 1)) (!rb c (i - 1)) (!rb a i) (!rb c i)
      (!rb a (i + 1)) (!rb b (i + 1)) (!rb c (i + 1)) (rb b i)

/-- Both equations at the three middle cells of row `b`. -/
def E (a b c : Fin 32) : Bool := E1 a b c 1 && E1 a b c 2 && E1 a b c 3

/-- Pairs `(b, c)` with some `a` such that `E a b c` (bit `32 b + c`). -/
def predM : ℕ := 179769313472333304744174534843692570616921281947942610834035980686482587814306387488896301762094979424476673672224863418021382499276355762420031943860142388611767732444195621759933192708823741076025565879926778240922115092248874713968029920599756761271849941266036534348275749322672580511120205733812087291903

/-- Pairs `(a, b)` with some `c` such that `E a b c` (bit `32 a + b`). -/
def succM : ℕ := 134829042473983557453189419342669412415326845950573534725615001473574583877467890568166740054799164269307572055288290526634962337716430962403423117550085513148900756034143597486045423577114755106196141967605211263185859506671034741013315658809593288858138026624007876618277804214378076447708695190016385810435

def inP (b c : Fin 32) : Bool := predM.testBit (32 * b.val + c.val)
def inS (a b : Fin 32) : Bool := succM.testBit (32 * a.val + b.val)

theorem pred_ok : ∀ a b c : Fin 32, E a b c = true → inP b c = true := by decide +kernel

theorem succ_ok : ∀ a b c : Fin 32, E a b c = true → inS a b = true := by decide +kernel

/-- The 3 × 3 window (columns 1 … 3 of the rows `b, c, d`) is horizontal. -/
def Hc (b c d : Fin 32) : Bool :=
  (rb b 1 == rb b 2) && (rb b 3 == rb b 2) && (rb c 1 == rb c 2) && (rb c 3 == rb c 2) &&
    (rb d 1 == rb d 2) && (rb d 3 == rb d 2) && (rb b 2 != rb d 2)

/-- The 3 × 3 window is vertical. -/
def Vc (b c d : Fin 32) : Bool :=
  (rb b 1 == rb c 1) && (rb d 1 == rb c 1) && (rb b 2 == rb c 2) && (rb d 2 == rb c 2) &&
    (rb b 3 == rb c 3) && (rb d 3 == rb c 3) && (rb c 1 != rb c 3)

/-- An all-rotor 5 × 5 patch has a horizontal or vertical double-stripe 3 × 3 interior. -/
theorem local_ok : ∀ b c d : Fin 32, E b c d = true → inP b c = true → inS c d = true →
    (Hc b c d || Vc b c d) = true := by decide +kernel

/-! ## From configurations to rows -/

/-- The row code of five cells. -/
def enc5 (p0 p1 p2 p3 p4 : Bool) : Fin 32 :=
  ⟨bit p0 + 2 * bit p1 + 4 * bit p2 + 8 * bit p3 + 16 * bit p4, by
    cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> decide⟩

theorem rb_enc5 (p0 p1 p2 p3 p4 : Bool) :
    rb (enc5 p0 p1 p2 p3 p4) 0 = p0 ∧ rb (enc5 p0 p1 p2 p3 p4) 1 = p1 ∧
      rb (enc5 p0 p1 p2 p3 p4) 2 = p2 ∧ rb (enc5 p0 p1 p2 p3 p4) 3 = p3 ∧
      rb (enc5 p0 p1 p2 p3 p4) 4 = p4 := by
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> decide

/-- Row `y` of `A` on the columns `x - 2 … x + 2`. -/
def row (A : Config) (x y : ℤ) : Fin 32 :=
  enc5 (A (x - 2, y)) (A (x - 1, y)) (A (x, y)) (A (x + 1, y)) (A (x + 2, y))

/-- Both equations at one cell, in the form of `eqn`. -/
theorem eqns_at (A : Config) (hA : life A = fun v => !A v) (hB : life (fun v => !A v) = A)
    (x y : ℤ) :
    eqn (A (x, y)) (A (x - 1, y - 1)) (A (x - 1, y)) (A (x - 1, y + 1)) (A (x, y - 1))
        (A (x, y + 1)) (A (x + 1, y - 1)) (A (x + 1, y)) (A (x + 1, y + 1)) (!A (x, y)) = true ∧
      eqn (!A (x, y)) (!A (x - 1, y - 1)) (!A (x - 1, y)) (!A (x - 1, y + 1)) (!A (x, y - 1))
        (!A (x, y + 1)) (!A (x + 1, y - 1)) (!A (x + 1, y)) (!A (x + 1, y + 1)) (A (x, y)) = true :=
  ⟨eqn_of (X := A) (Y := fun v => !A v) (congrFun hA (x, y)),
    eqn_of (X := fun v => !A v) (Y := A) (congrFun hB (x, y))⟩

/-- The rows `y - 1, y, y + 1` around `x` satisfy `E`. -/
theorem E_row (A : Config) (hA : life A = fun v => !A v) (hB : life (fun v => !A v) = A)
    (x y : ℤ) : E (row A x (y - 1)) (row A x y) (row A x (y + 1)) = true := by
  obtain ⟨L1, L2⟩ := eqns_at A hA hB (x - 1) y
  obtain ⟨M1, M2⟩ := eqns_at A hA hB x y
  obtain ⟨R1, R2⟩ := eqns_at A hA hB (x + 1) y
  have e1 : x - 1 - 1 = x - 2 := by ring
  have e2 : x - 1 + 1 = x := by ring
  have e3 : x + 1 - 1 = x := by ring
  have e4 : x + 1 + 1 = x + 2 := by ring
  rw [e1, e2] at L1 L2
  rw [e3, e4] at R1 R2
  obtain ⟨a0, a1, a2, a3, a4⟩ := rb_enc5 (A (x - 2, y - 1)) (A (x - 1, y - 1)) (A (x, y - 1))
    (A (x + 1, y - 1)) (A (x + 2, y - 1))
  obtain ⟨b0, b1, b2, b3, b4⟩ := rb_enc5 (A (x - 2, y)) (A (x - 1, y)) (A (x, y))
    (A (x + 1, y)) (A (x + 2, y))
  obtain ⟨c0, c1, c2, c3, c4⟩ := rb_enc5 (A (x - 2, y + 1)) (A (x - 1, y + 1)) (A (x, y + 1))
    (A (x + 1, y + 1)) (A (x + 2, y + 1))
  simp only [E, E1, row, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, c0, c1, c2, c3, c4,
    Nat.reduceSub, Nat.reduceAdd, L1, L2, M1, M2, R1, R2, Bool.and_self]

/-! ## Every window is a double-stripe window -/

/-- The 3 × 3 window around `(x, y)` is horizontal: constant rows, first and last row different. -/
def Hw (A : Config) (x y : ℤ) : Prop :=
  A (x - 1, y - 1) = A (x, y - 1) ∧ A (x + 1, y - 1) = A (x, y - 1) ∧
    A (x - 1, y) = A (x, y) ∧ A (x + 1, y) = A (x, y) ∧
    A (x - 1, y + 1) = A (x, y + 1) ∧ A (x + 1, y + 1) = A (x, y + 1) ∧
    A (x, y - 1) ≠ A (x, y + 1)

/-- The 3 × 3 window around `(x, y)` is vertical. -/
def Vw (A : Config) (x y : ℤ) : Prop :=
  A (x - 1, y - 1) = A (x - 1, y) ∧ A (x - 1, y + 1) = A (x - 1, y) ∧
    A (x, y - 1) = A (x, y) ∧ A (x, y + 1) = A (x, y) ∧
    A (x + 1, y - 1) = A (x + 1, y) ∧ A (x + 1, y + 1) = A (x + 1, y) ∧
    A (x - 1, y) ≠ A (x + 1, y)

theorem window (A : Config) (hA : life A = fun v => !A v) (hB : life (fun v => !A v) = A)
    (x y : ℤ) : Hw A x y ∨ Vw A x y := by
  have hE := E_row A hA hB x y
  have hP := pred_ok _ _ _ (E_row A hA hB x (y - 1))
  have hS := succ_ok _ _ _ (E_row A hA hB x (y + 1))
  rw [show y - 1 + 1 = y by ring] at hP
  rw [show y + 1 - 1 = y by ring] at hS
  have h := local_ok _ _ _ hE hP hS
  obtain ⟨b0, b1, b2, b3, b4⟩ := rb_enc5 (A (x - 2, y - 1)) (A (x - 1, y - 1)) (A (x, y - 1))
    (A (x + 1, y - 1)) (A (x + 2, y - 1))
  obtain ⟨c0, c1, c2, c3, c4⟩ := rb_enc5 (A (x - 2, y)) (A (x - 1, y)) (A (x, y))
    (A (x + 1, y)) (A (x + 2, y))
  obtain ⟨d0, d1, d2, d3, d4⟩ := rb_enc5 (A (x - 2, y + 1)) (A (x - 1, y + 1)) (A (x, y + 1))
    (A (x + 1, y + 1)) (A (x + 2, y + 1))
  simp only [Hc, Vc, row, b1, b2, b3, c1, c2, c3, d1, d2, d3, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ | ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  · exact Or.inl ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inr ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ## All windows have the orientation of the one at the origin -/

section Orientation

variable {A : Config} (hw : ∀ x y : ℤ, Hw A x y ∨ Vw A x y)
include hw

theorem H_right {x y : ℤ} (h : Hw A x y) : Hw A (x + 1) y := by
  rcases hw (x + 1) y with h' | h'
  · exact h'
  · exfalso
    obtain ⟨-, -, -, -, -, -, h7⟩ := h
    obtain ⟨g1, g2, -, -, -, -, -⟩ := h'
    simp only [add_sub_cancel_right] at g1 g2
    exact h7 (g1.trans g2.symm)

theorem H_left {x y : ℤ} (h : Hw A x y) : Hw A (x - 1) y := by
  rcases hw (x - 1) y with h' | h'
  · exact h'
  · exfalso
    obtain ⟨-, -, -, -, -, -, h7⟩ := h
    obtain ⟨-, -, -, -, g5, g6, -⟩ := h'
    simp only [sub_add_cancel] at g5 g6
    exact h7 (g5.trans g6.symm)

theorem H_up {x y : ℤ} (h : Hw A x y) : Hw A x (y + 1) := by
  rcases hw x (y + 1) with h' | h'
  · exact h'
  · exfalso
    obtain ⟨-, -, -, -, h5, h6, -⟩ := h
    obtain ⟨-, -, -, -, -, -, g7⟩ := h'
    exact g7 (h5.trans h6.symm)

theorem H_down {x y : ℤ} (h : Hw A x y) : Hw A x (y - 1) := by
  rcases hw x (y - 1) with h' | h'
  · exact h'
  · exfalso
    obtain ⟨h1, h2, -, -, -, -, -⟩ := h
    obtain ⟨-, -, -, -, -, -, g7⟩ := h'
    exact g7 (h1.trans h2.symm)

theorem H_all (h0 : Hw A 0 0) : ∀ x y : ℤ, Hw A x y := by
  have hx : ∀ x : ℤ, Hw A x 0 := by
    intro x
    induction x using Int.induction_on with
    | zero => exact h0
    | succ i ih => exact H_right hw ih
    | pred i ih => exact H_left hw ih
  intro x y
  induction y using Int.induction_on with
  | zero => exact hx x
  | succ i ih => exact H_up hw ih
  | pred i ih => exact H_down hw ih

end Orientation

/-! ## Horizontal windows everywhere: a double stripe -/

theorem g_step (e y : ℤ) : decide ((y + 2 + e) % 4 < 2) = !decide ((y + e) % 4 < 2) := by
  rcases (by omega : (y + e) % 4 = 0 ∨ (y + e) % 4 = 1 ∨ (y + e) % 4 = 2 ∨ (y + e) % 4 = 3)
    with h | h | h | h
  · have h' : (y + 2 + e) % 4 = 2 := by omega
    simp [h, h']
  · have h' : (y + 2 + e) % 4 = 3 := by omega
    simp [h, h']
  · have h' : (y + 2 + e) % 4 = 0 := by omega
    simp [h, h']
  · have h' : (y + 2 + e) % 4 = 1 := by omega
    simp [h, h']

/-- A Boolean sequence with `f (y + 2) = !f y` is the pattern `1100`, shifted. -/
theorem alt_pattern (f : ℤ → Bool) (hf : ∀ y, f (y + 2) = !f y) :
    ∃ e : ℤ, ∀ y, f y = decide ((y + e) % 4 < 2) := by
  have key : ∀ e : ℤ, f 0 = decide ((0 + e) % 4 < 2) → f 1 = decide ((1 + e) % 4 < 2) →
      ∀ y, f y = decide ((y + e) % 4 < 2) := by
    intro e h0 h1
    have P : ∀ y : ℤ, f y = decide ((y + e) % 4 < 2) ∧ f (y + 1) = decide ((y + 1 + e) % 4 < 2) := by
      intro y
      induction y using Int.induction_on with
      | zero => exact ⟨h0, by simpa using h1⟩
      | succ i ih =>
        refine ⟨ih.2, ?_⟩
        rw [show (i : ℤ) + 1 + 1 = i + 2 by ring, hf, ih.1, g_step]
      | pred i ih =>
        refine ⟨?_, by rw [show -(i : ℤ) - 1 + 1 = -i by ring]; exact ih.1⟩
        have s1 := hf (-(i : ℤ) - 1)
        rw [show -(i : ℤ) - 1 + 2 = -i + 1 by ring, ih.2] at s1
        have s2 := g_step e (-(i : ℤ) - 1)
        rw [show -(i : ℤ) - 1 + 2 + e = -i + 1 + e by ring] at s2
        rw [s2] at s1
        exact (Bool.not_inj s1).symm
    exact fun y => (P y).1
  cases h0 : f 0 <;> cases h1 : f 1
  · exact ⟨2, key 2 (by rw [h0]; decide) (by rw [h1]; decide)⟩
  · exact ⟨3, key 3 (by rw [h0]; decide) (by rw [h1]; decide)⟩
  · exact ⟨1, key 1 (by rw [h0]; decide) (by rw [h1]; decide)⟩
  · exact ⟨0, key 0 (by rw [h0]; decide) (by rw [h1]; decide)⟩

theorem horizontal_case (A : Config) (hA : life A = fun v => !A v)
    (hB : life (fun v => !A v) = A) (h0 : Hw A 0 0) : ∃ e : ℤ, ∀ v, A v = dsA (v + (0, e)) := by
  have hH := H_all (window A hA hB) h0
  have hrow : ∀ x y : ℤ, A (x, y) = A (0, y) := by
    intro x y
    induction x using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [(hH i y).2.2.2.1, ih]
    | pred i ih =>
      have := (hH (-(i : ℤ) - 1) y).2.2.2.1
      rw [show -(i : ℤ) - 1 + 1 = -i by ring] at this
      rw [← ih, ← this]
  have hcol : ∀ y : ℤ, A (0, y + 2) = !A (0, y) := by
    intro y
    have h7 := (hH 0 (y + 1)).2.2.2.2.2.2
    rw [show y + 1 - 1 = y by ring, show y + 1 + 1 = y + 2 by ring] at h7
    cases ha : A (0, y) <;> cases hb : A (0, y + 2) <;> simp_all
  obtain ⟨e, he⟩ := alt_pattern (fun y => A (0, y)) hcol
  refine ⟨e, fun v => ?_⟩
  obtain ⟨x, y⟩ := v
  rw [hrow x y]
  refine (he y).trans ?_
  simp [dsA]

/-! ## The classification -/

/-- **Complementary period-2 oscillators are double stripes.**  If `life A = !A` and
`life (!A) = A`, then `A` is the double stripes in some position: `A v = dsA (τ v + d)` with `τ`
the identity (horizontal stripes) or the transposition (vertical stripes). -/
theorem complementary_double_stripes (A : Config) (hA : life A = fun v => !A v)
    (hB : life (fun v => !A v) = A) :
    ∃ τ : ℤ × ℤ → ℤ × ℤ, (τ = id ∨ τ = swapXY) ∧ ∃ d : ℤ × ℤ, ∀ v, A v = dsA (τ v + d) := by
  rcases window A hA hB 0 0 with h0 | h0
  · obtain ⟨e, he⟩ := horizontal_case A hA hB h0
    exact ⟨id, Or.inl rfl, (0, e), fun v => he v⟩
  · -- transpose
    set A' : Config := A ∘ swapXY with hA'
    have hlife : ∀ X : Config, life (X ∘ swapXY) = life X ∘ swapXY :=
      life_comp swapXY swapXY_add offsetList_swapXY
    have hA2 : life A' = fun v => !A' v := by
      rw [hA', hlife, hA]; rfl
    have hB2 : life (fun v => !A' v) = A' := by
      show life ((fun v => !A v) ∘ swapXY) = A ∘ swapXY
      rw [hlife, hB]
    have h0' : Hw A' 0 0 := by
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h0
      exact ⟨g1, g2, g3, g4, g5, g6, g7⟩
    obtain ⟨e, he⟩ := horizontal_case A' hA2 hB2 h0'
    refine ⟨swapXY, Or.inr rfl, (0, e), fun v => ?_⟩
    have := he (swapXY v)
    simpa [hA', Function.comp, swapXY_swapXY] using this

/-- **A period-2 oscillator whose cells are all rotors is a double stripe.** -/
theorem all_rotor_double_stripes (x : Config) (h2 : life (life x) = x)
    (hrot : ∀ v, life x v ≠ x v) :
    ∃ τ : ℤ × ℤ → ℤ × ℤ, (τ = id ∨ τ = swapXY) ∧ ∃ d : ℤ × ℤ, ∀ v, x v = dsA (τ v + d) := by
  have hA : life x = fun v => !x v := by
    funext v
    have := hrot v
    cases h : life x v <;> cases h' : x v <;> simp_all
  exact complementary_double_stripes x hA (by rw [← hA, h2])

end Complementary
