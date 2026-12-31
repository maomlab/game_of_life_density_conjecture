import GolDensity.StripTiesRows

/-!
# Numbers as rows of lanes (2026-12-31, ROADMAP I.3)

A number is read as a row of lanes of 64 bits.  What the kernel does with it, one addition or one mask for all lanes, is shown to act on every lane.
-/

open Finset

namespace StripRegular
namespace MPack

/-- The lane `c`. -/
abbrev lane (N c : ℕ) : ℕ := fd N (Nat.mul 64 c) 64

theorem fd_def (x s w : ℕ) : fd x s w = x / 2 ^ s % 2 ^ w := by
  unfold fd
  rw [show Nat.shiftRight x s = x >>> s from rfl, Nat.shiftRight_eq_div_pow]
  rfl

theorem lane_def (N c : ℕ) : lane N c = N / 2 ^ (64 * c) % 2 ^ 64 := fd_def _ _ _

/-- Sums of lanes: `∑ c < m, f c * 2^(64 c)`. -/
def lsum (f : ℕ → ℕ) (m : ℕ) : ℕ := ∑ c ∈ range m, f c * 2 ^ (64 * c)

theorem lsum_succ (f : ℕ → ℕ) (m : ℕ) : lsum f (m + 1) = lsum f m + f m * 2 ^ (64 * m) := sum_range_succ _ _

theorem lsum_lt {f : ℕ → ℕ} {m : ℕ} (h : ∀ c < m, f c < 2 ^ 64) : lsum f m < 2 ^ (64 * m) := by
  induction m with
  | zero => simp [lsum]
  | succ m ih =>
    rw [lsum_succ]
    have h1 := ih fun c hc => h c (by omega)
    have h2 : f m + 1 ≤ 2 ^ 64 := h m (by omega)
    calc lsum f m + f m * 2 ^ (64 * m) < 2 ^ (64 * m) + f m * 2 ^ (64 * m) := by omega
      _ = (f m + 1) * 2 ^ (64 * m) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * m) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (64 * (m + 1)) := by rw [← pow_add]; congr 1; ring

/-- The lane of a sum of lanes. -/
theorem lane_lsum {f : ℕ → ℕ} {m : ℕ} (h : ∀ c < m, f c < 2 ^ 64) {c : ℕ} (hc : c < m) : lane (lsum f m) c = f c := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hl : ∀ c < m, f c < 2 ^ 64 := fun c hc => h c (by omega)
    rw [lsum_succ, lane_def]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h1 | h1
    · have := ih hl h1
      rw [lane_def] at this
      have e : f m * 2 ^ (64 * m) = 2 ^ (64 * c) * (2 ^ 64 * (f m * 2 ^ (64 * (m - c - 1)))) := by
        have : 64 * m = 64 * c + (64 + 64 * (m - c - 1)) := by omega
        rw [this, pow_add, pow_add]; ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, this]
    · subst h1
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (lsum_lt hl), Nat.zero_add, Nat.mod_eq_of_lt (h c hc)]

theorem lane_lt (N c : ℕ) : lane N c < 2 ^ 64 := by rw [lane_def]; exact Nat.mod_lt _ (by positivity)

/-- Every number is the sum of its lanes. -/
theorem lsum_lane (N m : ℕ) : lsum (lane N) m = N % 2 ^ (64 * m) := by
  induction m with
  | zero => simp [lsum, Nat.mod_one]
  | succ m ih =>
    rw [lsum_succ, ih, lane_def, show 64 * (m + 1) = 64 * m + 64 by ring, pow_add, Nat.mod_mul]
    ring

/-- A row of `m` lanes out of a long number. -/
theorem lane_row (N m r c : ℕ) (hc : c < m) : lane (fd N (Nat.mul (Nat.mul 64 m) r) (Nat.mul 64 m)) c = lane N (r * m + c) := by
  rw [lane_def, lane_def, fd_def]
  show N / 2 ^ (64 * m * r) % 2 ^ (64 * m) / 2 ^ (64 * c) % 2 ^ 64 = _
  have e : 64 * m = 64 * c + (64 + 64 * (m - c - 1)) := by omega
  have e2 : (2 : ℕ) ^ (64 * m) = 2 ^ (64 * c) * (2 ^ 64 * 2 ^ (64 * (m - c - 1))) := by rw [← pow_add, ← pow_add, ← e]
  rw [e2, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3
  ring

theorem row_lt (N s m : ℕ) : fd N s (Nat.mul 64 m) < 2 ^ (64 * m) := by rw [fd_def]; exact Nat.mod_lt _ (by positivity)

/-- A number below `2^(64 m)` is the sum of its `m` lanes. -/
theorem eq_lsum {N m : ℕ} (h : N < 2 ^ (64 * m)) : N = lsum (lane N) m := by rw [lsum_lane, Nat.mod_eq_of_lt h]

theorem lsum_add (f g : ℕ → ℕ) (m : ℕ) : lsum f m + lsum g m = lsum (fun c => f c + g c) m := by
  unfold lsum; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem mul_lsum (k : ℕ) (f : ℕ → ℕ) (m : ℕ) : k * lsum f m = lsum (fun c => k * f c) m := by
  unfold lsum; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem testBit_lane (N c b : ℕ) (hb : b < 64) : (lane N c).testBit b = N.testBit (64 * c + b) := by
  unfold lane fd
  change Nat.testBit ((N >>> (64 * c)) % 2 ^ 64) b = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hb]

/-! ### Numbers put together lane by lane -/

/-- What is put to the places `p e` for `e < n`, seen at the place `q`. -/
def at_ (f p : ℕ → ℕ) (n q : ℕ) : ℕ := ∑ e ∈ range n, if p e = q then f e else 0

theorem sum_put (f p : ℕ → ℕ) (n M : ℕ) (hp : ∀ e < n, p e < M) : ∑ e ∈ range n, f e * 2 ^ (64 * p e) = lsum (at_ f p n) M := by
  unfold lsum at_
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [sum_eq_single (p e)]
  · simp
  · intro q _ hq; rw [ite_eq_right (fun h => hq h.symm), zero_mul]
  · intro h; exact absurd (mem_range.mpr (hp e (mem_range.mp he))) h

theorem at_eq {f p : ℕ → ℕ} {n e : ℕ} (hinj : ∀ i < n, ∀ j < n, p i = p j → i = j) (he : e < n) : at_ f p n (p e) = f e := by
  unfold at_
  rw [sum_eq_single e]
  · simp
  · intro i hi hne; rw [ite_eq_right fun h => hne (hinj i (mem_range.mp hi) e he h)]
  · intro h; exact absurd (mem_range.mpr he) h

theorem at_none {f p : ℕ → ℕ} {n q : ℕ} (h : ∀ e < n, p e ≠ q) : at_ f p n q = 0 :=
  sum_eq_zero fun e he => ite_eq_right (h e (mem_range.mp he))

theorem at_lt {f p : ℕ → ℕ} {n B q : ℕ} (hinj : ∀ i < n, ∀ j < n, p i = p j → i = j) (hB : 0 < B) (hf : ∀ e < n, f e < B) : at_ f p n q < B := by
  by_cases h : ∃ e < n, p e = q
  · obtain ⟨e, he, rfl⟩ := h; rw [at_eq hinj he]; exact hf e he
  · push Not at h; rw [at_none h]; exact hB

/-- Places that rise are different. -/
theorem inj_of_rise {p : ℕ → ℕ} {n : ℕ} (h : ∀ e, e + 1 < n → p e < p (e + 1)) : ∀ i < n, ∀ j < n, p i = p j → i = j := by
  have key : ∀ d i, i + d + 1 < n → p i < p (i + d + 1) := by
    intro d
    induction d with
    | zero => intro i hi; exact h i hi
    | succ d ih => intro i hi; exact (ih i (by omega)).trans (h _ (by omega))
  intro i hi j hj e
  rcases lt_trichotomy i j with h' | h' | h'
  · have := key (j - i - 1) i (by omega)
    rw [show i + (j - i - 1) + 1 = j by omega] at this; omega
  · exact h'
  · have := key (i - j - 1) j (by omega)
    rw [show j + (i - j - 1) + 1 = i by omega] at this; omega

/-! ### A loop that tests and adds up, and hands the sum on -/

/-- For `e = n - 1, …, 0`: read `v = src e`, test it, add `w v e`; at the end `k` of the sum. -/
noncomputable def loopB (q : ℕ → ℕ → Bool) (w : ℕ → ℕ → ℕ) (src : ℕ → ℕ) (k : ℕ → Bool) (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) k (fun e ih acc => seqB (fun v => selB (q v e) (seqB ih (Nat.add acc (w v e))) false) (src e)) n

theorem loopB_spec {q : ℕ → ℕ → Bool} {w : ℕ → ℕ → ℕ} {src : ℕ → ℕ} {k : ℕ → Bool} {n acc : ℕ} (h : loopB q w src k n acc = true) :
    (∀ e < n, q (src e) e = true) ∧ k (acc + ∑ e ∈ range n, w (src e) e) = true := by
  induction n generalizing acc with
  | zero => exact ⟨fun e he => absurd he (Nat.not_lt_zero _), by rw [sum_range_zero, Nat.add_zero]; exact h⟩
  | succ n ih =>
    have h' : seqB (fun v => selB (q v n) (seqB (loopB q w src k n) (Nat.add acc (w v n))) false) (src n) = true := h
    rw [seqB_eq, selB_eq, seqB_eq] at h'
    by_cases hq : q (src n) n = true
    · rw [ite_eq_left hq] at h'
      obtain ⟨h1, h2⟩ := ih h'
      refine ⟨fun e he => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp he with h3 | h3
        · exact h1 e h3
        · subst h3; exact hq
      · rw [sum_range_succ]
        have e : acc + (∑ x ∈ range n, w (src x) x + w (src n) n) = Nat.add acc (w (src n) n) + ∑ x ∈ range n, w (src x) x := by
          show _ = acc + w (src n) n + _; ring
        rw [e]; exact h2
    · rw [ite_eq_right hq] at h'; exact absurd h' (by decide)

/-! ### Operations on all lanes at once -/

theorem lsum_congr {f g : ℕ → ℕ} {m : ℕ} (h : ∀ c < m, f c = g c) : lsum f m = lsum g m :=
  sum_congr rfl fun c hc => by rw [h c (mem_range.mp hc)]

theorem lsum_sub {f g : ℕ → ℕ} {m : ℕ} (h : ∀ c < m, g c ≤ f c) : lsum f m - lsum g m = lsum (fun c => f c - g c) m := by
  have e : lsum f m = lsum (fun c => f c - g c) m + lsum g m := by
    rw [lsum_add]; exact lsum_congr fun c hc => by have := h c hc; show f c = f c - g c + g c; omega
  rw [e, Nat.add_sub_cancel]

theorem lane_land (x y c : ℕ) : lane (Nat.land x y) c = Nat.land (lane x c) (lane y c) := by
  apply Nat.eq_of_testBit_eq; intro b
  change (lane (x &&& y) c).testBit b = (lane x c &&& lane y c).testBit b
  by_cases hb : b < 64
  · rw [Nat.testBit_and, testBit_lane _ _ _ hb, testBit_lane _ _ _ hb, testBit_lane _ _ _ hb, Nat.testBit_and]
  · have hp : (2 : ℕ) ^ 64 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt _ _) hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt x _) hp)]; rfl

theorem lane_lor (x y c : ℕ) : lane (Nat.lor x y) c = Nat.lor (lane x c) (lane y c) := by
  apply Nat.eq_of_testBit_eq; intro b
  change (lane (x ||| y) c).testBit b = (lane x c ||| lane y c).testBit b
  by_cases hb : b < 64
  · rw [Nat.testBit_or, testBit_lane _ _ _ hb, testBit_lane _ _ _ hb, testBit_lane _ _ _ hb, Nat.testBit_or]
  · have hp : (2 : ℕ) ^ 64 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_or, Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt _ _) hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt x _) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt y _) hp)]; rfl

theorem lane_xor (x y c : ℕ) : lane (Nat.xor x y) c = Nat.xor (lane x c) (lane y c) := by
  apply Nat.eq_of_testBit_eq; intro b
  change (lane (x ^^^ y) c).testBit b = (lane x c ^^^ lane y c).testBit b
  by_cases hb : b < 64
  · rw [Nat.testBit_xor, testBit_lane _ _ _ hb, testBit_lane _ _ _ hb, testBit_lane _ _ _ hb, Nat.testBit_xor]
  · have hp : (2 : ℕ) ^ 64 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt _ _) hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt x _) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt y _) hp)]; rfl

theorem lsum_xor {f g : ℕ → ℕ} {m : ℕ} (hf : ∀ c < m, f c < 2 ^ 64) (hg : ∀ c < m, g c < 2 ^ 64) :
    Nat.xor (lsum f m) (lsum g m) = lsum (fun c => Nat.xor (f c) (g c)) m := by
  rw [eq_lsum (N := Nat.xor (lsum f m) (lsum g m)) (Nat.xor_lt_two_pow (lsum_lt hf) (lsum_lt hg))]
  exact lsum_congr fun c hc => by rw [lane_xor, lane_lsum hf hc, lane_lsum hg hc]

theorem lsum_lor {f g : ℕ → ℕ} {m : ℕ} (hf : ∀ c < m, f c < 2 ^ 64) (hg : ∀ c < m, g c < 2 ^ 64) :
    Nat.lor (lsum f m) (lsum g m) = lsum (fun c => Nat.lor (f c) (g c)) m := by
  rw [eq_lsum (N := Nat.lor (lsum f m) (lsum g m)) (Nat.or_lt_two_pow (lsum_lt hf) (lsum_lt hg))]
  exact lsum_congr fun c hc => by rw [lane_lor, lane_lsum hf hc, lane_lsum hg hc]

/-- `n` lanes of one. -/
noncomputable def ones (n s : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul s n)) 1) (Nat.sub (Nat.pow 2 s) 1)

theorem ones_eq (n s : ℕ) (hs : 0 < s) : ones n s = ∑ k ∈ range n, 2 ^ (s * k) := by
  have h2 : 2 ≤ 2 ^ s := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have := Nat.geomSum_eq h2 n
  simp_rw [← pow_mul] at this
  rw [this]; rfl

theorem ones_row (n S : ℕ) (hS : 0 < S) : ones n (Nat.mul 64 S) = ∑ k ∈ range n, 2 ^ (64 * S * k) := ones_eq n (64 * S) (Nat.mul_pos (by norm_num) hS)

theorem ones_lsum (n : ℕ) : ones n 64 = lsum (fun _ => 1) n := by
  rw [ones_eq _ _ (by norm_num)]; exact sum_congr rfl fun c _ => by rw [Nat.one_mul]

theorem rep_lsum (v n : ℕ) : Nat.mul v (ones n 64) = lsum (fun _ => v) n := by
  show v * _ = _
  rw [ones_lsum, mul_lsum]; exact lsum_congr fun _ _ => Nat.mul_one v

/-- `w` bits of every lane, from the bit `s` on. -/
theorem lsum_fld {f : ℕ → ℕ} {m s w : ℕ} (hf : ∀ c < m, f c < 2 ^ 64) (hsw : s + w ≤ 64) :
    Nat.land (Nat.shiftRight (lsum f m) s) (Nat.mul (2 ^ w - 1) (ones m 64)) = lsum (fun c => fd (f c) s w) m := by
  have hw : (2 : ℕ) ^ w - 1 < 2 ^ 64 := lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hr : lsum (fun _ => 2 ^ w - 1) m < 2 ^ (64 * m) := lsum_lt fun _ _ => hw
  rw [rep_lsum]
  have hlt : Nat.land (Nat.shiftRight (lsum f m) s) (lsum (fun _ => 2 ^ w - 1) m) < 2 ^ (64 * m) := lt_of_le_of_lt Nat.and_le_right hr
  rw [eq_lsum hlt]
  refine lsum_congr fun c hc => ?_
  rw [lane_land, lane_lsum (fun _ _ => hw) hc]
  apply Nat.eq_of_testBit_eq; intro b
  change (lane (lsum f m >>> s) c &&& (2 ^ w - 1)).testBit b = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  unfold fd
  change _ = ((f c >>> s) % 2 ^ w).testBit b
  rw [Nat.testBit_mod_two_pow]
  by_cases hb : b < w
  · rw [testBit_lane _ _ _ (by omega), Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    have : (f c).testBit (s + b) = (lsum f m).testBit (64 * c + (s + b)) := by rw [← testBit_lane _ _ _ (by omega), lane_lsum hf hc]
    rw [this, show s + (64 * c + b) = 64 * c + (s + b) by ring]; simp [hb]
  · simp [hb]

theorem lsum_split (f : ℕ → ℕ) (a b : ℕ) : lsum f (a + b) = lsum f a + 2 ^ (64 * a) * lsum (fun c => f (a + c)) b := by
  unfold lsum
  rw [sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun c _ => by rw [Nat.mul_add, pow_add]; ring

/-- Rows of `S` lanes, one after the other. -/
theorem rows_lsum (F : ℕ → ℕ → ℕ) (S n : ℕ) (hS : 0 < S) : ∑ k ∈ range n, lsum (F k) S * 2 ^ (64 * S * k) = lsum (fun c => F (c / S) (c % S)) (n * S) := by
  induction n with
  | zero => simp [lsum]
  | succ n ih =>
    rw [sum_range_succ, ih, show (n + 1) * S = n * S + S from Nat.succ_mul n S, lsum_split]
    congr 1
    rw [Nat.mul_comm, show 64 * S * n = 64 * (n * S) by ring]
    congr 1
    refine lsum_congr fun c hc => ?_
    show F n c = F ((n * S + c) / S) ((n * S + c) % S)
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, Nat.zero_add]

theorem lsum_if (f : ℕ → ℕ) {n S : ℕ} (h : n ≤ S) : lsum (fun c => if c < n then f c else 0) S = lsum f n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [lsum_split]
  have h1 : lsum (fun c => if c < n then f c else 0) n = lsum f n := lsum_congr fun c hc => ite_eq_left hc
  have h2 : lsum (fun c => if n + c < n then f (n + c) else 0) d = 0 := by
    unfold lsum; exact sum_eq_zero fun c _ => by
      show (if n + c < n then f (n + c) else 0) * _ = 0
      rw [ite_eq_right (by omega), zero_mul]
  rw [h1, h2, Nat.mul_zero, Nat.add_zero]

/-- A number for every row times a number for every column. -/
theorem outer_lsum (g f : ℕ → ℕ) {S n nb : ℕ} (hS : 0 < S) (hb : nb ≤ S) :
    (∑ k ∈ range n, g k * 2 ^ (64 * S * k)) * lsum f nb = lsum (fun c => if c % S < nb then g (c / S) * f (c % S) else 0) (n * S) := by
  rw [← rows_lsum (fun k l => if l < nb then g k * f l else 0) S n hS, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [lsum_if (fun l => g k * f l) hb, ← mul_lsum]; ring

/-- One column of a table of lanes, taken out and repeated over `nb` columns. -/
theorem col_lsum {F : ℕ → ℕ → ℕ} {S n nb p : ℕ} (hF : ∀ k l, F k l < 2 ^ 64) (hp : p < S) (hb : nb ≤ S) :
    Nat.mul (Nat.land (Nat.shiftRight (lsum (fun c => F (c / S) (c % S)) (n * S)) (64 * p)) (Nat.mul (ones n (Nat.mul 64 S)) 18446744073709551615)) (ones nb 64) =
      lsum (fun c => if c % S < nb then F (c / S) p else 0) (n * S) := by
  have hS : 0 < S := by omega
  have e1 : Nat.mul (ones n (Nat.mul 64 S)) 18446744073709551615 = lsum (fun c => if c % S < 1 then 18446744073709551615 else 0) (n * S) := by
    have := outer_lsum (fun _ => 18446744073709551615) (fun _ => 1) (n := n) hS (show 1 ≤ S by omega)
    simp only [Nat.mul_one] at this
    rw [← this, ones_row _ _ hS, Nat.mul_eq, sum_mul]
    simp only [lsum, sum_range_one, Nat.mul_zero, pow_zero, Nat.mul_one]
    exact sum_congr rfl fun k _ => Nat.mul_comm _ _
  have hc1 : ∀ c < n * S, (if c % S < 1 then 18446744073709551615 else 0) < 2 ^ 64 := fun c _ => by split_ifs <;> norm_num
  have e2 : Nat.land (Nat.shiftRight (lsum (fun c => F (c / S) (c % S)) (n * S)) (64 * p)) (Nat.mul (ones n (Nat.mul 64 S)) 18446744073709551615) =
      ∑ k ∈ range n, F k p * 2 ^ (64 * S * k) := by
    have h3 := outer_lsum (fun k => F k p) (fun _ => 1) (n := n) hS (show 1 ≤ S by omega)
    have h4 : lsum (fun _ => 1) 1 = 1 := by simp [lsum]
    rw [h4, Nat.mul_one] at h3
    rw [h3, e1]
    have hlt : Nat.land (Nat.shiftRight (lsum (fun c => F (c / S) (c % S)) (n * S)) (64 * p)) (lsum (fun c => if c % S < 1 then 18446744073709551615 else 0) (n * S)) <
        2 ^ (64 * (n * S)) := lt_of_le_of_lt Nat.and_le_right (lsum_lt hc1)
    rw [eq_lsum hlt]
    refine lsum_congr fun c hc => ?_
    rw [lane_land, lane_lsum hc1 hc]
    by_cases h0 : c % S < 1
    · have hc0 : c % S = 0 := by omega
      have hcp : c + p < n * S := by
        have := Nat.div_add_mod c S
        have hk : c / S < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc)
        calc c + p = S * (c / S) + p := by omega
          _ < S * (c / S) + S := by omega
          _ = S * (c / S + 1) := by ring
          _ ≤ S * n := Nat.mul_le_mul_left _ hk
          _ = n * S := Nat.mul_comm _ _
      have hd : (c + p) / S = c / S ∧ (c + p) % S = p := by
        have := Nat.div_add_mod c S
        have e : c + p = p + S * (c / S) := by omega
        rw [e, Nat.add_mul_div_left _ _ hS, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, Nat.zero_add]; exact ⟨rfl, rfl⟩
      rw [ite_eq_left h0, ite_eq_left h0, Nat.mul_one]
      have hl : lane (Nat.shiftRight (lsum (fun c => F (c / S) (c % S)) (n * S)) (64 * p)) c = F (c / S) p := by
        have : lane (Nat.shiftRight (lsum (fun c => F (c / S) (c % S)) (n * S)) (64 * p)) c = lane (lsum (fun c => F (c / S) (c % S)) (n * S)) (c + p) := by
          rw [lane_def, lane_def]
          change (_ >>> (64 * p)) / _ % _ = _
          rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, show 64 * p + 64 * c = 64 * (c + p) by ring]
        rw [this, lane_lsum (fun _ _ => hF _ _) hcp, hd.1, hd.2]
      rw [hl]
      change F (c / S) p &&& (2 ^ 64 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hF _ _)]
    · rw [ite_eq_right h0, ite_eq_right h0]
      exact Nat.and_zero _
  rw [e2, ones_lsum, Nat.mul_eq, outer_lsum _ _ hS hb]
  exact lsum_congr fun c _ => by simp only [Nat.mul_one]

/-- One row repeated `n` times. -/
theorem row_lsum (f : ℕ → ℕ) {S n nb : ℕ} (hS : 0 < S) (hb : nb ≤ S) :
    Nat.mul (lsum f nb) (ones n (Nat.mul 64 S)) = lsum (fun c => if c % S < nb then f (c % S) else 0) (n * S) := by
  have := outer_lsum (fun _ => 1) f (n := n) hS hb
  rw [ones_row _ _ hS, Nat.mul_eq, Nat.mul_comm]
  have e : ∑ k ∈ range n, 2 ^ (64 * S * k) = ∑ k ∈ range n, 1 * 2 ^ (64 * S * k) := sum_congr rfl fun k _ => by rw [Nat.one_mul]
  rw [e, this]
  exact lsum_congr fun c _ => by simp only [Nat.one_mul]

/-- A field of a sum of fields of `w` bits. -/
theorem fd_sum {f : ℕ → ℕ} {w m : ℕ} (h : ∀ c < m, f c < 2 ^ w) {c : ℕ} (hc : c < m) : fd (∑ c ∈ range m, f c * 2 ^ (w * c)) (w * c) w = f c := by
  have hlt : ∀ m, (∀ c < m, f c < 2 ^ w) → ∑ c ∈ range m, f c * 2 ^ (w * c) < 2 ^ (w * m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      rw [sum_range_succ]
      have h1 := ih fun c hc => h c (by omega)
      have h2 : f m + 1 ≤ 2 ^ w := h m (by omega)
      calc ∑ c ∈ range m, f c * 2 ^ (w * c) + f m * 2 ^ (w * m) < 2 ^ (w * m) + f m * 2 ^ (w * m) := by omega
        _ = (f m + 1) * 2 ^ (w * m) := by ring
        _ ≤ 2 ^ w * 2 ^ (w * m) := Nat.mul_le_mul_right _ h2
        _ = 2 ^ (w * (m + 1)) := by rw [← pow_add]; congr 1; ring
  induction m with
  | zero => omega
  | succ m ih =>
    have hl : ∀ c < m, f c < 2 ^ w := fun c hc => h c (by omega)
    rw [sum_range_succ, fd_def]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h1 | h1
    · have := ih hl h1
      rw [fd_def] at this
      obtain ⟨d, rfl⟩ : ∃ d, m = c + 1 + d := ⟨m - (c + 1), by omega⟩
      have e : f (c + 1 + d) * 2 ^ (w * (c + 1 + d)) = 2 ^ (w * c) * (2 ^ w * (f (c + 1 + d) * 2 ^ (w * d))) := by
        have : w * (c + 1 + d) = w * c + (w + w * d) := by ring
        rw [this, pow_add, pow_add]; ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, this]
    · subst h1
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (hlt _ hl), Nat.zero_add, Nat.mod_eq_of_lt (h c hc)]

end MPack
end StripRegular
