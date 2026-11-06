import GolDensity.Symmetry

/-!
# Rigidity of the double stripes

The double stripes (phase 0: the rows `0, 1` mod 4 are live; phase 1: the rows `2, 3`; each phase
is the Life image of the other, `Period2Sharp.lean`) are rigid: a collar of width 2 forces the
interior.  If a pair of phases agrees with them on the annulus `R < ‖v‖ ≤ R + 2` (max norm) and
both Life equations hold on `‖v‖ ≤ R + 1`, the pair agrees with them on the whole square
`‖v‖ ≤ R + 2` (`dstripes_rigid`).  So a period-2 configuration that agrees with the double stripes
outside a square agrees with them everywhere (`dstripes_no_finite_defect`), and the same holds
for the double stripes in every position and orientation and any finite defect set
(`double_stripes_no_finite_defect`): they have no finite defect.

Proof: the rows of the square are forced one at a time from the top.  Take a row `y` whose two
upper neighbour rows are the stripes and whose two end cells on each side lie in the collar.  The
four equations centred on each cell of rows `y + 1` and `y` force row `y`.  Along the row this is a
statement about walks in a graph on pairs of columns (a column holds rows `y` and `y - 1` in both
phases: 4 bits), from the collar at the left end to the collar at the right end.  Every pair on
such a walk is reachable forward from the collar pair and reaches it backward, and every pair with
both properties has the stripes in row `y`.  The two sets (12 or 3 pairs) and the three closure
properties are kernel checks, one per residue of `y` mod 4 (`search/rigidity_sets.py`).
-/

namespace Rigidity

/-- Phase 0 of the horizontal double stripes: the rows `0, 1` mod 4 are live. -/
def dsA (v : ℤ × ℤ) : Bool := decide (v.2 % 4 < 2)

/-- Phase 1 of the horizontal double stripes: the rows `2, 3` mod 4 are live. -/
def dsB (v : ℤ × ℤ) : Bool := decide (2 ≤ v.2 % 4)

/-- The phases of a row with residue `r` mod 4. -/
def bgA (r : ℕ) : Bool := decide (r < 2)
def bgB (r : ℕ) : Bool := decide (2 ≤ r)

theorem dsA_eq (x y : ℤ) (r : ℕ) (h : y % 4 = r) : dsA (x, y) = bgA r := by
  simp only [dsA, bgA, h, Nat.cast_lt_ofNat]

theorem dsB_eq (x y : ℤ) (r : ℕ) (h : y % 4 = r) : dsB (x, y) = bgB r := by
  simp only [dsB, bgB, h, Nat.ofNat_le_cast]

/-! ## The finite part -/

/-- One Life equation `life X c = o` in terms of the centre `c`, its eight neighbours (in the order
of `offsetList`) and the next state `o`. -/
def eqn (c n0 n1 n2 n3 n4 n5 n6 n7 o : Bool) : Bool :=
  lifeRule c (bit n0 + bit n1 + bit n2 + bit n3 + bit n4 + bit n5 + bit n6 + bit n7) == o

/-- Bit `k` of a column code: bit 0 = phase 0 in row `y`, bit 1 = phase 1 in row `y`, bits 2, 3 =
the same in row `y - 1`. -/
def cb (a : Fin 16) (k : ℕ) : Bool := a.val.testBit k

/-- The column code of four cells. -/
def enc (p q r s : Bool) : Fin 16 :=
  ⟨bit p + 2 * bit q + 4 * bit r + 8 * bit s, by cases p <;> cases q <;> cases r <;> cases s <;> decide⟩

theorem cb_enc (p q r s : Bool) :
    cb (enc p q r s) 0 = p ∧ cb (enc p q r s) 1 = q ∧ cb (enc p q r s) 2 = r ∧
      cb (enc p q r s) 3 = s := by
  cases p <;> cases q <;> cases r <;> cases s <;> decide

/-- The rows `y + 1` and `y + 2` above a row of residue `ρ`. -/
def u1 (ρ : ℕ) : Bool := bgA ((ρ + 1) % 4)
def w1 (ρ : ℕ) : Bool := bgB ((ρ + 1) % 4)
def u2 (ρ : ℕ) : Bool := bgA ((ρ + 2) % 4)
def w2 (ρ : ℕ) : Bool := bgB ((ρ + 2) % 4)

/-- The four equations centred on the middle column in rows `y + 1` and `y`, with the rows `y + 1`
and `y + 2` equal to the stripes. -/
def V (ρ : ℕ) (a b c : Fin 16) : Bool :=
  eqn (u1 ρ) (cb a 0) (u1 ρ) (u2 ρ) (cb b 0) (u2 ρ) (cb c 0) (u1 ρ) (u2 ρ) (w1 ρ) &&
  eqn (w1 ρ) (cb a 1) (w1 ρ) (w2 ρ) (cb b 1) (w2 ρ) (cb c 1) (w1 ρ) (w2 ρ) (u1 ρ) &&
  eqn (cb b 0) (cb a 2) (cb a 0) (u1 ρ) (cb b 2) (u1 ρ) (cb c 2) (cb c 0) (u1 ρ) (cb b 1) &&
  eqn (cb b 1) (cb a 3) (cb a 1) (w1 ρ) (cb b 3) (w1 ρ) (cb c 3) (cb c 1) (w1 ρ) (cb b 0)

/-- The collar column (rows `y`, `y - 1` of the stripes). -/
def bgc (ρ : ℕ) : Fin 16 := enc (bgA ρ) (bgB ρ) (bgA ((ρ + 3) % 4)) (bgB ((ρ + 3) % 4))

/-- Pairs `(a, b)` reachable forward from the collar pair (bit `16 a + b`). -/
def maskF : ℕ → ℕ
  | 0 => 5370927088517875525032123923165648728372106108430523446249232793600
  | 1 => 41103477866897391942107136
  | 2 => 554296503483070014762331338014346798178666101424499629642230291241107456
  | _ => 1502423683176168199913388008032338944210696700690432

/-- Pairs `(a, b)` from which the collar pair is reachable. -/
def maskB : ℕ → ℕ
  | 0 => 3580672552624449153592690015981666522048493120745135688430146027520
  | 1 => 41103477866897391942107136
  | 2 => 443437202884539492692332884087574622553860145523466266167842462169563136
  | _ => 1502423683176168199913388008032338944210696700690432

def inF (ρ : ℕ) (a b : Fin 16) : Bool := (maskF ρ).testBit (16 * a.val + b.val)
def inB (ρ : ℕ) (a b : Fin 16) : Bool := (maskB ρ).testBit (16 * a.val + b.val)

theorem F_start : ∀ ρ < 4, inF ρ (bgc ρ) (bgc ρ) = true := by decide +kernel

theorem B_start : ∀ ρ < 4, inB ρ (bgc ρ) (bgc ρ) = true := by decide +kernel

theorem F_step : ∀ ρ < 4, ∀ a b c : Fin 16,
    inF ρ a b = true → V ρ a b c = true → inF ρ b c = true := by decide +kernel

theorem B_step : ∀ ρ < 4, ∀ a b c : Fin 16,
    inB ρ b c = true → V ρ a b c = true → inB ρ a b = true := by decide +kernel

theorem FB_row : ∀ ρ < 4, ∀ a b : Fin 16,
    inF ρ a b = true → inB ρ a b = true → cb b 0 = bgA ρ ∧ cb b 1 = bgB ρ := by decide +kernel

/-- Along a row: a walk of columns from the collar pair to the collar pair whose triples all satisfy
the equations has the stripes in row `y` at every position. -/
theorem chain (ρ : ℕ) (hρ : ρ < 4) (n : ℕ) (col : ℕ → Fin 16)
    (h0 : col 0 = bgc ρ) (h1 : col 1 = bgc ρ) (h2 : col (n + 2) = bgc ρ) (h3 : col (n + 3) = bgc ρ)
    (hv : ∀ i, i ≤ n + 1 → V ρ (col i) (col (i + 1)) (col (i + 2)) = true)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n + 3) : cb (col i) 0 = bgA ρ ∧ cb (col i) 1 = bgB ρ := by
  have hF : ∀ i, i ≤ n + 2 → inF ρ (col i) (col (i + 1)) = true := by
    intro i
    induction i with
    | zero => intro _; rw [h0, h1]; exact F_start ρ hρ
    | succ i ih =>
      intro hi
      exact F_step ρ hρ _ _ _ (ih (by omega)) (hv i (by omega))
  have hB : ∀ j, j ≤ n + 2 → inB ρ (col (n + 2 - j)) (col (n + 2 - j + 1)) = true := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero, h2, show n + 2 + 1 = n + 3 by omega, h3]; exact B_start ρ hρ
    | succ j ih =>
      intro hj
      have e1 : n + 2 - j = n + 2 - (j + 1) + 1 := by omega
      have h := ih (by omega)
      rw [e1] at h
      exact B_step ρ hρ _ _ _ h (hv _ (by omega))
  have hf := hF (i - 1) (by omega)
  have hb := hB (n + 3 - i) (by omega)
  rw [show i - 1 + 1 = i by omega] at hf
  rw [show n + 2 - (n + 3 - i) = i - 1 by omega, show i - 1 + 1 = i by omega] at hb
  exact FB_row ρ hρ _ _ hf hb

/-! ## From configurations to columns -/

theorem life_at (X : Config) (x y : ℤ) :
    life X (x, y) = lifeRule (X (x, y)) (bit (X (x - 1, y - 1)) + bit (X (x - 1, y)) +
      bit (X (x - 1, y + 1)) + bit (X (x, y - 1)) + bit (X (x, y + 1)) + bit (X (x + 1, y - 1)) +
      bit (X (x + 1, y)) + bit (X (x + 1, y + 1))) := by
  rw [life_apply, liveNeighbors_eq]
  simp only [offsetList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.mk_add_mk,
    add_zero, ← sub_eq_add_neg, add_assoc]

theorem eqn_of {X Y : Config} {x y : ℤ} (h : life X (x, y) = Y (x, y)) :
    eqn (X (x, y)) (X (x - 1, y - 1)) (X (x - 1, y)) (X (x - 1, y + 1)) (X (x, y - 1))
      (X (x, y + 1)) (X (x + 1, y - 1)) (X (x + 1, y)) (X (x + 1, y + 1)) (Y (x, y)) = true := by
  rw [← h, life_at]
  simp [eqn]

/-- One row is forced: the rows `y + 1`, `y + 2` are the stripes on `|x| ≤ R + 2`, the cells with
`R < |x| ≤ R + 2` in rows `y`, `y - 1` are the stripes, and the equations hold on rows `y + 1`,
`y` for `|x| ≤ R + 1`.  Then row `y` is the stripes on `|x| ≤ R`. -/
theorem row_forced (A B : Config) (R : ℕ) (y : ℤ)
    (hup : ∀ x : ℤ, |x| ≤ R + 2 → A (x, y + 1) = dsA (x, y + 1) ∧ B (x, y + 1) = dsB (x, y + 1) ∧
      A (x, y + 2) = dsA (x, y + 2) ∧ B (x, y + 2) = dsB (x, y + 2))
    (hend : ∀ x : ℤ, (R : ℤ) < |x| → |x| ≤ R + 2 → A (x, y) = dsA (x, y) ∧ B (x, y) = dsB (x, y) ∧
      A (x, y - 1) = dsA (x, y - 1) ∧ B (x, y - 1) = dsB (x, y - 1))
    (heq : ∀ x : ℤ, |x| ≤ R + 1 → life A (x, y + 1) = B (x, y + 1) ∧
      life B (x, y + 1) = A (x, y + 1) ∧ life A (x, y) = B (x, y) ∧ life B (x, y) = A (x, y))
    (x : ℤ) (hx : |x| ≤ R) : A (x, y) = dsA (x, y) ∧ B (x, y) = dsB (x, y) := by
  set ρ := (y % 4).toNat with hρdef
  have hy : y % 4 = ρ := by omega
  have hρ : ρ < 4 := by omega
  have r1 : (y + 1) % 4 = ((ρ + 1) % 4 : ℕ) := by omega
  have r2 : (y + 2) % 4 = ((ρ + 2) % 4 : ℕ) := by omega
  have r3 : (y - 1) % 4 = ((ρ + 3) % 4 : ℕ) := by omega
  let col : ℕ → Fin 16 := fun i =>
    enc (A ((i : ℤ) - R - 2, y)) (B ((i : ℤ) - R - 2, y)) (A ((i : ℤ) - R - 2, y - 1))
      (B ((i : ℤ) - R - 2, y - 1))
  have hcol : ∀ i : ℕ, ∀ z : ℤ, (i : ℤ) - R - 2 = z →
      col i = enc (A (z, y)) (B (z, y)) (A (z, y - 1)) (B (z, y - 1)) := by
    intro i z hz; simp only [col, hz]
  have hcollar : ∀ i : ℕ, (R : ℤ) < |(i : ℤ) - R - 2| → |(i : ℤ) - R - 2| ≤ R + 2 →
      col i = bgc ρ := by
    intro i h1 h2
    obtain ⟨e1, e2, e3, e4⟩ := hend _ h1 h2
    simp only [col, bgc, e1, e2, e3, e4, dsA_eq _ _ _ hy, dsB_eq _ _ _ hy, dsA_eq _ _ _ r3,
      dsB_eq _ _ _ r3]
  have hv : ∀ i, i ≤ 2 * R + 1 + 1 → V ρ (col i) (col (i + 1)) (col (i + 2)) = true := by
    intro i hi
    set c : ℤ := (i : ℤ) - R - 1 with hc
    have hc1 : |c| ≤ R + 1 := by rw [abs_le]; constructor <;> omega
    rw [hcol i (c - 1) (by omega), hcol (i + 1) c (by push_cast; omega),
      hcol (i + 2) (c + 1) (by push_cast; omega)]
    obtain ⟨q1, q2, q3, q4⟩ := heq c hc1
    have E1 := eqn_of q1
    have E2 := eqn_of q2
    have E3 := eqn_of q3
    have E4 := eqn_of q4
    have k1 : y + 1 - 1 = y := by ring
    have k2 : y + 1 + 1 = y + 2 := by ring
    rw [k1, k2] at E1 E2
    have ab : ∀ z : ℤ, c - 1 ≤ z → z ≤ c + 1 → |z| ≤ R + 2 := by
      intro z h1 h2; rw [abs_le]; rw [abs_le] at hc1; constructor <;> omega
    obtain ⟨a1, b1, a2, b2⟩ := hup (c - 1) (ab _ le_rfl (by omega))
    obtain ⟨a1', b1', a2', b2'⟩ := hup c (ab _ (by omega) (by omega))
    obtain ⟨a1'', b1'', a2'', b2''⟩ := hup (c + 1) (ab _ (by omega) le_rfl)
    simp only [a1, b1, a2, b2, a1', b1', a2', b2', a1'', b1'', a2'', b2'', dsA_eq _ _ _ r1,
      dsB_eq _ _ _ r1, dsA_eq _ _ _ r2, dsB_eq _ _ _ r2] at E1 E2 E3 E4
    obtain ⟨p0, p1, p2, p3⟩ := cb_enc (A (c - 1, y)) (B (c - 1, y)) (A (c - 1, y - 1)) (B (c - 1, y - 1))
    obtain ⟨m0, m1, m2, m3⟩ := cb_enc (A (c, y)) (B (c, y)) (A (c, y - 1)) (B (c, y - 1))
    obtain ⟨s0, s1, s2, s3⟩ := cb_enc (A (c + 1, y)) (B (c + 1, y)) (A (c + 1, y - 1)) (B (c + 1, y - 1))
    simp only [V, u1, w1, u2, w2, p0, p1, p2, p3, m0, m1, m2, m3, s0, s1, s2, s3, E1, E2, E3, E4,
      Bool.and_self]
  have habs : ∀ i : ℕ, (i = 0 ∨ i = 1 ∨ i = 2 * R + 1 + 2 ∨ i = 2 * R + 1 + 3) →
      (R : ℤ) < |(i : ℤ) - R - 2| ∧ |(i : ℤ) - R - 2| ≤ R + 2 := by
    intro i hi
    rcases hi with h | h | h | h <;> subst h <;> push_cast <;>
      (constructor <;> [rw [lt_abs]; rw [abs_le]]) <;> omega
  have hi := chain ρ hρ (2 * R + 1) col
    (hcollar 0 (habs 0 (by omega)).1 (habs 0 (by omega)).2)
    (hcollar 1 (habs 1 (by omega)).1 (habs 1 (by omega)).2)
    (hcollar _ (habs (2 * R + 1 + 2) (by omega)).1 (habs (2 * R + 1 + 2) (by omega)).2)
    (hcollar _ (habs (2 * R + 1 + 3) (by omega)).1 (habs (2 * R + 1 + 3) (by omega)).2)
    hv (x + R + 2).toNat (by rw [abs_le] at hx; omega) (by rw [abs_le] at hx; omega)
  rw [hcol _ x (by rw [abs_le] at hx; omega)] at hi
  obtain ⟨p0, p1, -, -⟩ := cb_enc (A (x, y)) (B (x, y)) (A (x, y - 1)) (B (x, y - 1))
  rw [p0, p1] at hi
  rw [dsA_eq _ _ _ hy, dsB_eq _ _ _ hy]
  exact hi

/-! ## The square -/

/-- **The double stripes are rigid.**  If `(A, B)` agrees with the double stripes on the annulus
`R < ‖v‖ ≤ R + 2` (max norm) and both Life equations hold on `‖v‖ ≤ R + 1`, then `(A, B)` agrees
with the double stripes on the square `‖v‖ ≤ R + 2`. -/
theorem dstripes_rigid (R : ℕ) (A B : Config)
    (hcol : ∀ v : ℤ × ℤ, (R : ℤ) < max |v.1| |v.2| → max |v.1| |v.2| ≤ R + 2 →
      A v = dsA v ∧ B v = dsB v)
    (hAB : ∀ v : ℤ × ℤ, max |v.1| |v.2| ≤ R + 1 → life A v = B v)
    (hBA : ∀ v : ℤ × ℤ, max |v.1| |v.2| ≤ R + 1 → life B v = A v) :
    ∀ v : ℤ × ℤ, max |v.1| |v.2| ≤ R + 2 → A v = dsA v ∧ B v = dsB v := by
  -- rows from the top: row `R + 2 - k`
  have key : ∀ k : ℕ, ∀ x : ℤ, |x| ≤ R + 2 → (k : ℤ) ≤ 2 * R + 4 →
      A (x, R + 2 - k) = dsA (x, R + 2 - k) ∧ B (x, R + 2 - k) = dsB (x, R + 2 - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx hk
      set y : ℤ := R + 2 - k with hy
      by_cases hout : (R : ℤ) < |x| ∨ (R : ℤ) < |y|
      · apply hcol
        · simp only
          rcases hout with h | h
          · exact lt_of_lt_of_le h (le_max_left _ _)
          · exact lt_of_lt_of_le h (le_max_right _ _)
        · simp only
          refine max_le hx ?_
          rw [abs_le]; constructor <;> omega
      · simp only [not_or, not_lt] at hout
        obtain ⟨hxR, hyR⟩ := hout
        have hk2 : 2 ≤ k := by rw [abs_le] at hyR; omega
        have up1 := ih (k - 1) (by omega)
        have up2 := ih (k - 2) (by omega)
        have e1 : (R : ℤ) + 2 - ((k - 1 : ℕ) : ℤ) = y + 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; omega
        have e2 : (R : ℤ) + 2 - ((k - 2 : ℕ) : ℤ) = y + 2 := by push_cast [Nat.cast_sub hk2]; omega
        rw [abs_le] at hyR
        refine row_forced A B R y ?_ ?_ ?_ x hxR
        · intro z hz
          obtain ⟨a1, b1⟩ := up1 z hz (by omega)
          obtain ⟨a2, b2⟩ := up2 z hz (by omega)
          rw [e1] at a1 b1
          rw [e2] at a2 b2
          exact ⟨a1, b1, a2, b2⟩
        · intro z hz1 hz2
          have m1 : (R : ℤ) < max |z| |y| := lt_of_lt_of_le hz1 (le_max_left _ _)
          have m2 : (R : ℤ) < max |z| |y - 1| := lt_of_lt_of_le hz1 (le_max_left _ _)
          have n1 : max |z| |y| ≤ R + 2 := max_le hz2 (by rw [abs_le]; constructor <;> omega)
          have n2 : max |z| |y - 1| ≤ R + 2 := max_le hz2 (by rw [abs_le]; constructor <;> omega)
          obtain ⟨a1, b1⟩ := hcol (z, y) m1 n1
          obtain ⟨a2, b2⟩ := hcol (z, y - 1) m2 n2
          exact ⟨a1, b1, a2, b2⟩
        · intro z hz
          have n1 : max |z| |y + 1| ≤ R + 1 := max_le hz (by rw [abs_le]; constructor <;> omega)
          have n2 : max |z| |y| ≤ R + 1 := max_le hz (by rw [abs_le]; constructor <;> omega)
          exact ⟨hAB (z, y + 1) n1, hBA (z, y + 1) n1, hAB (z, y) n2, hBA (z, y) n2⟩
  intro v hv
  obtain ⟨x, y⟩ := v
  have hx : |x| ≤ R + 2 := le_trans (le_max_left _ _) hv
  have hy : |y| ≤ R + 2 := le_trans (le_max_right _ _) hv
  rw [abs_le] at hy
  have h := key (R + 2 - y).toNat x hx (by omega)
  rwa [show (R : ℤ) + 2 - ((R + 2 - y).toNat : ℤ) = y by omega] at h

/-- **No finite defect.**  A period-2 configuration that agrees with the double stripes outside a
square agrees with them everywhere: if `life A = B`, `life B = A` and `(A, B) = (dsA, dsB)` on
`‖v‖ > R`, then `A = dsA` and `B = dsB`. -/
theorem dstripes_no_finite_defect (A B : Config) (hAB : life A = B) (hBA : life B = A) (R : ℕ)
    (hout : ∀ v : ℤ × ℤ, (R : ℤ) < max |v.1| |v.2| → A v = dsA v ∧ B v = dsB v) :
    A = dsA ∧ B = dsB := by
  have h : ∀ v : ℤ × ℤ, A v = dsA v ∧ B v = dsB v := by
    intro v
    set m : ℕ := (max |v.1| |v.2|).toNat
    have hm : max |v.1| |v.2| = m := by
      have : 0 ≤ max |v.1| |v.2| := le_trans (abs_nonneg _) (le_max_left _ _)
      omega
    refine dstripes_rigid (max R m) A B ?_ (fun w _ => by rw [hAB]) (fun w _ => by rw [hBA]) v ?_
    · intro w hw _
      exact hout w (lt_of_le_of_lt (by exact_mod_cast le_max_left R m) hw)
    · rw [hm]; push_cast; omega
  exact ⟨funext fun v => (h v).1, funext fun v => (h v).2⟩

/-! ## Every double stripes configuration -/

theorem life_bg : ∀ ρ < 4, lifeRule (bgA ρ) (bit (bgA ((ρ + 3) % 4)) + bit (bgA ρ) +
    bit (bgA ((ρ + 1) % 4)) + bit (bgA ((ρ + 3) % 4)) + bit (bgA ((ρ + 1) % 4)) +
    bit (bgA ((ρ + 3) % 4)) + bit (bgA ρ) + bit (bgA ((ρ + 1) % 4))) = bgB ρ := by decide

/-- The next generation of `dsA` is `dsB`. -/
theorem life_dsA : life dsA = dsB := by
  funext v
  obtain ⟨x, y⟩ := v
  set ρ := (y % 4).toNat with hρdef
  have hy : y % 4 = ρ := by omega
  have r1 : (y + 1) % 4 = ((ρ + 1) % 4 : ℕ) := by omega
  have r3 : (y - 1) % 4 = ((ρ + 3) % 4 : ℕ) := by omega
  rw [life_at]
  simp only [dsA_eq _ _ _ hy, dsA_eq _ _ _ r1, dsA_eq _ _ _ r3, dsB_eq _ _ _ hy]
  exact life_bg ρ (by omega)

theorem life_shift (X : Config) (d : ℤ × ℤ) :
    life (fun v => X (v + d)) = fun v => life X (v + d) := by
  funext v
  simp only [life_apply, liveNeighbors_eq]
  congr 2
  exact List.map_congr_left fun o _ => by rw [add_right_comm]

theorem offsetList_small : ∀ o ∈ offsetList, |o.1| ≤ 1 ∧ |o.2| ≤ 1 := by decide

/-- **No double stripes configuration has a finite defect.**  Let `P` be the double
stripes in any position: `P v = dsA (τ v + d)` with a translation `d` and `τ` the identity
(horizontal stripes) or the transposition (vertical stripes); this covers both phases, since
`dsB` is `dsA` moved by two rows.  A period-2 configuration that agrees with `P` outside a finite
set agrees with `P` everywhere. -/
theorem double_stripes_no_finite_defect (x : Config) (h2 : life (life x) = x) (d : ℤ × ℤ)
    (τ : ℤ × ℤ → ℤ × ℤ) (hτ : τ = id ∨ τ = swapXY) (S : Finset (ℤ × ℤ))
    (hout : ∀ v, v ∉ S → x v = dsA (τ v + d)) : ∀ v, x v = dsA (τ v + d) := by
  have hadd : ∀ v w, τ (v + w) = τ v + τ w := by
    rcases hτ with rfl | rfl
    · intro v w; rfl
    · exact swapXY_add
  have hinv : ∀ v, τ (τ v) = v := by
    rcases hτ with rfl | rfl
    · intro v; rfl
    · exact swapXY_swapXY
  have hperm : (offsetList.map τ).Perm offsetList := by
    rcases hτ with rfl | rfl
    · rw [List.map_id]
    · exact offsetList_swapXY
  -- move the stripes to `dsA`
  let A : Config := fun w => x (τ (w + -d))
  have hlifeA : ∀ X : Config, life (fun w => X (τ (w + -d))) = fun w => life X (τ (w + -d)) := by
    intro X
    have := life_shift (X ∘ τ) (-d)
    rw [life_comp τ hadd hperm] at this
    exact this
  have hBA : life (life A) = A := by
    show life (life (fun w => x (τ (w + -d)))) = _
    rw [hlifeA x, hlifeA (life x), h2]
  -- a radius beyond which `A = dsA`
  set R : ℕ := S.sup fun s => (max |(τ s + d).1| |(τ s + d).2|).toNat with hR
  have hfar : ∀ w : ℤ × ℤ, (R : ℤ) < max |w.1| |w.2| → A w = dsA w := by
    intro w hw
    have hnot : τ (w + -d) ∉ S := by
      intro hs
      have hle := Finset.le_sup (f := fun s => (max |(τ s + d).1| |(τ s + d).2|).toNat) hs
      rw [← hR, hinv, neg_add_cancel_right] at hle
      omega
    show x (τ (w + -d)) = dsA w
    rw [hout _ hnot, hinv, neg_add_cancel_right]
  have hfarB : ∀ w : ℤ × ℤ, ((R + 1 : ℕ) : ℤ) < max |w.1| |w.2| → life A w = dsB w := by
    intro w hw
    rw [← life_dsA, life_apply, life_apply, liveNeighbors_eq, liveNeighbors_eq]
    have hc : ∀ o ∈ offsetList, A (w + o) = dsA (w + o) := by
      intro o ho
      obtain ⟨h1, h2⟩ := offsetList_small o ho
      apply hfar
      simp only [Prod.fst_add, Prod.snd_add]
      rw [abs_le] at h1 h2
      by_contra hc
      simp only [not_lt, max_le_iff, abs_le] at hc
      have : max |w.1| |w.2| ≤ R + 1 := by
        rw [max_le_iff, abs_le, abs_le]; omega
      push_cast at hw
      omega
    rw [hfar w (by push_cast at hw; omega), List.map_congr_left fun o ho => by rw [hc o ho]]
  have hglob := dstripes_no_finite_defect A (life A) rfl hBA (R + 1) fun w hw =>
    ⟨hfar w (by push_cast at hw; omega), hfarB w hw⟩
  intro v
  have := congrFun hglob.1 (τ v + d)
  simpa only [A, add_neg_cancel_right, hinv] using this

end Rigidity
