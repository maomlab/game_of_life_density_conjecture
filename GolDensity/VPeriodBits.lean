import GolDensity.Bitslice
import GolDensity.TwistedP2Core

/-!
# Vertical periods by bitsliced checks

A period-2 oscillator `x` invariant under the translation by `(0, p)` is a sequence of columns:
column `i` holds rows `0, …, p - 1` in both generations (`colOf`, `2p` bits).  Three consecutive
columns form a valid edge of the column graph (`Bitslice.edgeOK`), and the checks
`Bitslice.vchk p T M` for all middle columns `M` give
`live(M) + h(L, M) ≤ p + h(M, R)` on every valid edge (`Bitslice.vchk_sound`), for the potential
`h` read from the nested threshold planes `T`.  Summing along `n` columns the potential telescopes,
so `n` columns hold at most `p n + |T|` live cells over the two generations, and with the vertical
period an `n × n` box holds at most `(n / p + 1)(p n + |T|)`: the density is at most `1/2`
(`vperiod_density_le_half`).  No certificate tree is involved: the kernel only evaluates the
bitsliced checks of `GolDensity/Bitslice.lean`.
-/

open Finset Bitslice

namespace VBits

/-- Column `i` of `x`, rows `0 … p - 1`, both generations: bit `2 r + t` is `(life^[t] x) (i, r)`. -/
def colOf (x : Config) (p : ℕ) (i : ℤ) : ℕ :=
  Nat.ofBits fun k : Fin (2 * p) => (life^[k.1 % 2] x) (i, ((k.1 / 2 : ℕ) : ℤ))

theorem colOf_lt (x : Config) (p : ℕ) (i : ℤ) : colOf x p i < 2 ^ (2 * p) :=
  Nat.ofBits_lt_two_pow _

theorem cb_colOf (x : Config) {p r t : ℕ} (i : ℤ) (hr : r < p) (ht : t < 2) :
    cb (colOf x p i) r t = (life^[t] x) (i, (r : ℤ)) := by
  unfold cb colOf
  rw [Nat.testBit_ofBits]
  simp only [show 2 * r + t < 2 * p by omega, ↓reduceDIte]
  have h1 : (2 * r + t) % 2 = t := by omega
  have h2 : (2 * r + t) / 2 = r := by omega
  simp only [h1, h2]

/-- The eight neighbours, written out. -/
theorem liveNeighbors_explicit (y : Config) (a b : ℤ) :
    liveNeighbors y (a, b) =
      bit (y (a - 1, b - 1)) + bit (y (a - 1, b)) + bit (y (a - 1, b + 1)) + bit (y (a, b - 1)) +
        bit (y (a, b + 1)) + bit (y (a + 1, b - 1)) + bit (y (a + 1, b)) + bit (y (a + 1, b + 1)) := by
  rw [liveNeighbors_eq]
  simp only [offsetList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.mk_add_mk,
    ← sub_eq_add_neg, add_zero]
  omega

theorem le_three_of_lifeRule {a : Bool} {k : ℕ} (h : lifeRule a k = true) : k ≤ 3 := by
  unfold lifeRule at h
  cases a <;> simp at h <;> omega

section column
variable (x : Config) (hx : life^[2] x = x) {p : ℕ} (hp : 0 < p)
  (hsx : ∀ w, x (w + (0, (p : ℤ))) = x w)
include hsx

theorem row_period (t : ℕ) (a b : ℤ) : (life^[t] x) (a, b + p) = (life^[t] x) (a, b) := by
  have := iterate_life_shift x (0, (p : ℤ)) hsx t (a, b)
  simpa [Prod.mk_add_mk] using this

include hp in
theorem row_up (t : ℕ) (a : ℤ) {r : ℕ} (hr : r < p) :
    (life^[t] x) (a, (((r + p - 1) % p : ℕ) : ℤ)) = (life^[t] x) (a, (r : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have e : (0 + p - 1) % p = p - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [e, ← row_period x hsx t a ((0 : ℕ) - 1)]
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)]; ring_nf
  · rw [show (r + p - 1) % p = r - 1 by rw [show r + p - 1 = r - 1 + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]]
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; ring_nf

theorem row_dn (t : ℕ) (a : ℤ) {r : ℕ} (hr : r < p) :
    (life^[t] x) (a, (((r + 1) % p : ℕ) : ℤ)) = (life^[t] x) (a, (r : ℤ) + 1) := by
  by_cases h : r + 1 < p
  · rw [Nat.mod_eq_of_lt h]; push_cast; rfl
  · have e : r + 1 = p := by omega
    have h0 := row_period x hsx t a 0
    rw [e, Nat.mod_self, Nat.cast_zero, ← h0]
    rw [← e]; push_cast; ring_nf

include hx hp in
/-- **Real columns form valid edges.** -/
theorem edgeOK_colOf (i : ℤ) :
    edgeOK p (colOf x p (i - 1)) (colOf x p i) (colOf x p (i + 1)) = true := by
  unfold edgeOK
  rw [List.all_eq_true]
  intro r hr
  rw [List.mem_range] at hr
  have hup : (r + p - 1) % p < p := Nat.mod_lt _ hp
  have hdn : (r + 1) % p < p := Nat.mod_lt _ hp
  have key : ∀ t, t < 2 → cellOK p (colOf x p (i - 1)) (colOf x p i) (colOf x p (i + 1)) r t = true := by
    intro t ht
    set y := life^[t] x with hy
    have hnext : life^[1 - t] x = life y := by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · rfl
      · have h2 : life (life x) = x := by simpa [Function.iterate_succ_apply'] using hx
        simp only [hy, Function.iterate_one, Nat.sub_self, Function.iterate_zero, id]
        exact h2.symm
    unfold cellOK
    simp only [cb_colOf x _ hr ht, cb_colOf x _ hup ht, cb_colOf x _ hdn ht,
      cb_colOf x _ hr (show 1 - t < 2 by omega), row_up x hp hsx t _ hr, row_dn x hsx t _ hr, hnext]
    rw [← hy]
    have hA := liveNeighbors_explicit y i r
    have hB := liveNeighbors_explicit y (i - 1) r
    have hC := liveNeighbors_explicit y (i + 1) r
    simp only [sub_add_cancel, add_sub_cancel_right] at hB hC
    rw [life_apply y (i, r), hA, life_apply y (i - 1, r), life_apply y (i + 1, r), Bool.xor_self,
      Bool.false_or]
    have hBL : (lifeRule (y (i - 1, r)) (liveNeighbors y (i - 1, r)) &&
        decide (4 ≤ bit (y (i - 1, ↑r - 1)) + bit (y (i - 1, ↑r + 1)) + bit (y (i, ↑r - 1)) +
          bit (y (i, ↑r)) + bit (y (i, ↑r + 1)))) = false := by
      cases h : lifeRule (y (i - 1, r)) (liveNeighbors y (i - 1, r))
      · rfl
      · have := le_three_of_lifeRule h
        rw [hB] at this
        simp only [Bool.true_and, decide_eq_false_iff_not]; omega
    have hCR : (lifeRule (y (i + 1, r)) (liveNeighbors y (i + 1, r)) &&
        decide (4 ≤ bit (y (i + 1, ↑r - 1)) + bit (y (i + 1, ↑r + 1)) + bit (y (i, ↑r - 1)) +
          bit (y (i, ↑r)) + bit (y (i, ↑r + 1)))) = false := by
      cases h : lifeRule (y (i + 1, r)) (liveNeighbors y (i + 1, r))
      · rfl
      · have := le_three_of_lifeRule h
        rw [hC] at this
        simp only [Bool.true_and, decide_eq_false_iff_not]; omega
    rw [hBL, hCR]; rfl
  simp [key 0 (by norm_num), key 1 (by norm_num)]

end column

/-! ## Counting -/

theorem list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ k ∈ range n, f k
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, Finset.sum_range_succ]
    simp

theorem sum_pairs (G : ℕ → ℕ) : ∀ p, ∑ k ∈ range (2 * p), G k = ∑ r ∈ range p, (G (2 * r) + G (2 * r + 1))
  | 0 => rfl
  | p + 1 => by
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_pairs G p, Finset.sum_range_succ]
    ring

/-- Live cells of column `i`, both generations. -/
theorem liveBits_colOf (x : Config) (p : ℕ) (i : ℤ) :
    liveBits p (colOf x p i) = ∑ r ∈ range p, (bit (x (i, r)) + bit (life x (i, r))) := by
  unfold liveBits
  rw [list_sum_range]
  have e : ∀ k ∈ range (2 * p), bit ((colOf x p i).testBit k) =
      bit ((life^[k % 2] x) (i, ((k / 2 : ℕ) : ℤ))) := by
    intro k hk
    rw [mem_range] at hk
    unfold colOf
    rw [Nat.testBit_ofBits]
    simp only [hk, ↓reduceDIte]
  rw [Finset.sum_congr rfl e, sum_pairs (fun k => bit ((life^[k % 2] x) (i, ((k / 2 : ℕ) : ℤ)))) p]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have h1 : (2 * r) % 2 = 0 := by omega
  have h2 : (2 * r) / 2 = r := by omega
  have h3 : (2 * r + 1) % 2 = 1 := by omega
  have h4 : (2 * r + 1) / 2 = r := by omega
  simp only [h1, h2, h3, h4, Function.iterate_zero, id, Function.iterate_one]

/-- Sums of a periodic function over `p` consecutive integers do not depend on the start. -/
theorem sum_period_shift (f : ℤ → ℝ) {p : ℕ} (hper : ∀ j, f (j + p) = f j) (b : ℤ) :
    ∑ r ∈ range p, f (b + r) = ∑ r ∈ range p, f r := by
  have step : ∀ b : ℤ, ∑ r ∈ range p, f (b + 1 + r) = ∑ r ∈ range p, f (b + r) := by
    intro b
    have e1 := Finset.sum_range_succ' (fun r => f (b + r)) p
    have e2 := Finset.sum_range_succ (fun r => f (b + r)) p
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at e1 e2
    rw [hper b] at e2
    have e3 : ∑ r ∈ range p, f (b + 1 + r) = ∑ r ∈ range p, f (b + (r + 1)) :=
      Finset.sum_congr rfl (fun r _ => by ring_nf)
    linarith
  induction b using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih => rw [← ih, ← step]; ring_nf

/-- **A window of `n` rows** of a `p`-periodic nonnegative function holds at most
`n / p + 1` periods. -/
theorem sum_window_le (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j) {p : ℕ} (hp : 0 < p)
    (hper : ∀ j, f (j + p) = f j) (b : ℤ) (n : ℕ) :
    ∑ j ∈ range n, f (b + j) ≤ (((n / p : ℕ) : ℝ) + 1) * ∑ r ∈ range p, f r := by
  have hnm : n ≤ p * (n / p + 1) := by
    rw [mul_add, mul_one]
    have h1 := Nat.div_add_mod n p
    have h2 := Nat.mod_lt n hp
    omega
  have hblocks : ∀ m' : ℕ, ∑ j ∈ range (p * m'), f (b + j) = m' * ∑ r ∈ range p, f r := by
    intro m'
    induction m' with
    | zero => simp
    | succ m' ih =>
      rw [show p * (m' + 1) = p * m' + p by ring, Finset.sum_range_add, ih]
      have := sum_period_shift f hper (b + (p * m' : ℕ))
      simp only [Nat.cast_add] at this ⊢
      rw [show ∑ x ∈ range p, f (b + ((p * m' : ℕ) + (x : ℤ))) = ∑ x ∈ range p, f (b + (p * m' : ℕ) + x)
        from Finset.sum_congr rfl (fun x _ => by ring_nf), this]
      push_cast; ring
  have hle : ∑ j ∈ range n, f (b + j) ≤ ∑ j ∈ range (p * (n / p + 1)), f (b + j) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; rw [mem_range] at hj ⊢; omega
    · intro j _ _; exact hf _
  calc _ ≤ _ := hle
    _ = _ := by rw [hblocks]; push_cast; ring

/-! ## The density bound -/

/-- The potential between columns `i - 1` and `i`. -/
def phi (p : ℕ) (T : List ℕ) (x : Config) (i : ℤ) : ℕ :=
  hval (2 * p) T (colOf x p (i - 1)) (colOf x p i)

section bound
variable {p : ℕ} (hp : 0 < p) {T : List ℕ} (hT : nestedOK T = true)
  (hchk : ∀ M < 2 ^ (2 * p), vchk p T M = true)
  (x : Config) (hx : life^[2] x = x) (hsx : ∀ w, x (w + (0, (p : ℤ))) = x w)
include hp hT hchk hx hsx

theorem column_step (i : ℤ) :
    liveBits p (colOf x p i) + phi p T x i ≤ p + phi p T x (i + 1) := by
  have h := vchk_sound hp hT (hchk _ (colOf_lt x p i)) (colOf_lt x p (i - 1))
    (colOf_lt x p (i + 1)) (edgeOK_colOf x hx hp hsx i)
  unfold phi
  rw [show i + 1 - 1 = i by ring]
  exact h

/-- **Telescoping** along `n` columns. -/
theorem telescope (a : ℤ) : ∀ n : ℕ,
    ∑ k ∈ range n, liveBits p (colOf x p (a + k)) + phi p T x a ≤ p * n + phi p T x (a + n)
  | 0 => by simp
  | n + 1 => by
    have ih := telescope a n
    have hs := column_step hp hT hchk x hx hsx (a + n)
    rw [Finset.sum_range_succ, show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
    rw [mul_add, mul_one]
    omega

/-- Live cells of an `n × n` box over both generations. -/
theorem box_bound (v : ℤ × ℤ) (n : ℕ) :
    (∑ t ∈ range 2, (liveCount (life^[t] x) (box v n) : ℝ)) ≤
      (((n / p : ℕ) : ℝ) + 1) * (p * n + T.length) := by
  set q : ℝ := ((n / p : ℕ) : ℝ) + 1
  have hq : 0 ≤ q := by positivity
  simp only [liveCount_box]
  rw [Finset.sum_comm]
  have hcol : ∀ i ∈ range n, ∑ t ∈ range 2, ∑ j ∈ range n,
      (if (life^[t] x) (v.1 + i, v.2 + j) then (1 : ℝ) else 0) ≤
        q * (liveBits p (colOf x p (v.1 + i)) : ℝ) := by
    intro i _
    have hw : ∀ t, ∑ j ∈ range n, (if (life^[t] x) (v.1 + i, v.2 + j) then (1 : ℝ) else 0) ≤
        q * ∑ r ∈ range p, (if (life^[t] x) (v.1 + i, (r : ℤ)) then (1 : ℝ) else 0) :=
      fun t => sum_window_le (fun j => if (life^[t] x) (v.1 + i, j) then (1 : ℝ) else 0)
        (fun j => by split_ifs <;> norm_num) hp
        (fun j => by simp only [row_period x hsx t]) v.2 n
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    calc _ ≤ _ := add_le_add (hw 0) (hw 1)
      _ = _ := by
        rw [← mul_add, liveBits_colOf, Nat.cast_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp only [Function.iterate_zero, id, Function.iterate_one, Nat.cast_add, bit]
        split_ifs <;> simp_all
  calc _ ≤ ∑ i ∈ range n, q * (liveBits p (colOf x p (v.1 + i)) : ℝ) := Finset.sum_le_sum hcol
    _ = q * ((∑ i ∈ range n, liveBits p (colOf x p (v.1 + i)) : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, Nat.cast_sum]
    _ ≤ q * (p * n + T.length) := by
      apply mul_le_mul_of_nonneg_left _ hq
      have ht := telescope hp hT hchk x hx hsx v.1 n
      have hle : phi p T x (v.1 + n) ≤ T.length := hcount_le _ _
      have h2 : (∑ i ∈ range n, liveBits p (colOf x p (v.1 + i)) : ℕ) ≤ p * n + T.length := by
        omega
      exact_mod_cast h2

end bound

/-- **Density at most `1/2` for vertical period `p`** from nested threshold planes `T` that pass
the bitsliced check for every middle column. -/
theorem vperiod_density_le_half {p : ℕ} (hp : 0 < p) (T : List ℕ) (hT : nestedOK T = true)
    (hchk : ∀ M < 2 ^ (2 * p), vchk p T M = true) : DensBound2 (0, (p : ℤ)) (1 / 2) := by
  intro x hx hsx ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * T.length + p) / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hb := box_bound hp hT hchk x hx hsx v n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hqp' : ((n / p : ℕ) : ℝ) * p ≤ n := by
    have : n / p * p ≤ n := Nat.div_mul_le_self n p
    exact_mod_cast this
  set q : ℝ := ((n / p : ℕ) : ℝ)
  have hqp : q * p ≤ n := hqp'
  have hq0 : 0 ≤ q := by positivity
  have hqn : q ≤ n := by nlinarith
  set K : ℝ := (T.length : ℝ)
  have hK : 0 ≤ K := by positivity
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hεn : 2 * K + p < ε * n := by
    have := (div_lt_iff₀ hε).mp hN
    nlinarith
  unfold phaseAvgDensity
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have h1 : (q + 1) * (p * n + K) ≤ n * n + n * (2 * K + p) := by nlinarith
  have h2 : n * (2 * K + p) ≤ ε * n * n * 2 := by nlinarith
  nlinarith

/-! ## Combining the checks of the middle columns -/

theorem range_one {P : ℕ → Prop} {a : ℕ} (b : ℕ) (hb : b = a + 1) (h : P a) :
    ∀ M, a ≤ M → M < b → P M := fun M h1 h2 => by
  obtain rfl : M = a := by omega
  exact h

theorem range_join {P : ℕ → Prop} {a b c : ℕ} (h1 : ∀ M, a ≤ M → M < b → P M)
    (h2 : ∀ M, b ≤ M → M < c → P M) : ∀ M, a ≤ M → M < c → P M := fun M ha hc =>
  if hb : M < b then h1 M ha hb else h2 M (by omega) hc

theorem forall_lt_of_range {P : ℕ → Prop} {n : ℕ} (h : ∀ M, 0 ≤ M → M < n → P M) :
    ∀ M < n, P M := fun M hM => h M (Nat.zero_le _) hM

end VBits
