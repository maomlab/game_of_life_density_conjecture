import GolDensity.StripCount

/-!
# Numbered rank certificates for the core rounds (ROADMAP B.13(a))

A `RankTab` is the exported form of a rank function on the plain product of a core round: the product
vertices `(a, b, k, kk)` after at least two columns (last two column letters, top and bottom skeleton
state), numbered in increasing order of their key `rkey a b k kk`, each with its rank and its list of
successors by number, and a table `first` of the vertex reached from the start state by each pair of
first letters.  `RankTab.vertOK` and `RankTab.initOK` are the finite checks (as `TabCert2.vertOK`);
`RankTab.rankOK` turns them into `RankOK`, the hypothesis of the counting theorem `row_count`.
-/

namespace StripRegular

/-- Key of a product vertex: last two column letters `a, b < 64`, states `k, kk < 2^24`. -/
def rkey (a b k kk : ℕ) : ℕ := ((a * 64 + b) * 2 ^ 24 + k) * 2 ^ 24 + kk

theorem rkey_decode {a b k kk : ℕ} (_ha : a < 64) (hb : b < 64) (hk : k < 2 ^ 24) (hkk : kk < 2 ^ 24) :
    rkey a b k kk / 2 ^ 54 = a ∧ rkey a b k kk / 2 ^ 48 % 64 = b ∧ rkey a b k kk / 2 ^ 24 % 2 ^ 24 = k ∧
      rkey a b k kk % 2 ^ 24 = kk := by
  unfold rkey
  norm_num at hk hkk ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- A numbered rank certificate of one core round. -/
structure RankTab where
  step : ℕ → ℕ → Option ℕ
  vlist : ℕ → ℕ → List ℕ          -- the windows of the round's set W_t
  klist : ℕ → ℕ → List ℕ          -- the windows kept, W_{t+1}
  nv : ℕ
  key : ℕ → ℕ
  rk : ℕ → ℕ
  succ : ℕ → List (ℕ × ℕ)
  first : ℕ → ℕ                   -- vertex reached by the first letters d0, d1 (index d0 * 64 + d1)
  R : ℕ

namespace RankTab

variable (T : RankTab)

def ka (i : ℕ) : ℕ := T.key i / 2 ^ 54
def kb (i : ℕ) : ℕ := T.key i / 2 ^ 48 % 64
def kk1 (i : ℕ) : ℕ := T.key i / 2 ^ 24 % 2 ^ 24
def kk2 (i : ℕ) : ℕ := T.key i % 2 ^ 24

/-- The live continuations of `(a, b, k, kk)` in the order of `vlist`. -/
def conts (a b k kk : ℕ) : List ℕ :=
  (T.vlist a b).filter fun d => (T.step k (TabCert.topN d)).isSome && (T.step kk (TabCert.botN d)).isSome

/-- One edge from `(a, b, k, kk)` with rank `r` to the listed successor `(d, j)`. -/
def stepOK (a b k kk r : ℕ) (dj : ℕ × ℕ) : Bool :=
  match T.step k (TabCert.topN dj.1), T.step kk (TabCert.botN dj.1) with
  | some k2, some kk2 => decide (dj.2 < T.nv) && decide (k2 < 2 ^ 24) && decide (kk2 < 2 ^ 24) &&
      decide (dj.1 < 64) && (T.key dj.2 == rkey b dj.1 k2 kk2) &&
      decide (r + (if (T.klist a b).contains dj.1 = true then 0 else 1) ≤ T.rk dj.2)
  | _, _ => false

/-- The test at vertex `i`: key order, letter bound, rank bound, successors. -/
def vertOK (i : ℕ) : Bool :=
  (decide (T.nv ≤ i + 1) || decide (T.key i < T.key (i + 1))) && decide (T.ka i < 64) &&
  decide (T.rk i ≤ T.R) &&
  ((T.succ i).map Prod.fst == T.conts (T.ka i) (T.kb i) (T.kk1 i) (T.kk2 i)) &&
  (T.succ i).all (T.stepOK (T.ka i) (T.kb i) (T.kk1 i) (T.kk2 i) (T.rk i))

/-- The test of the first two letters `n = d0 * 64 + d1`. -/
def initOK (n : ℕ) : Bool :=
  match T.step 0 (TabCert.topN (n / 64)), T.step 0 (TabCert.botN (n / 64)) with
  | some k1, some kk1 =>
    match T.step k1 (TabCert.topN (n % 64)), T.step kk1 (TabCert.botN (n % 64)) with
    | some k2, some kk2 => decide (T.first n < T.nv) && decide (k2 < 2 ^ 24) && decide (kk2 < 2 ^ 24) &&
        (T.key (T.first n) == rkey (n / 64) (n % 64) k2 kk2)
    | _, _ => true
  | _, _ => true

/-- Vertex `i` carries the data `(a, b, k, kk)`. -/
def Matches (i a b k kk : ℕ) : Prop :=
  i < T.nv ∧ T.key i = rkey a b k kk ∧ a < 64 ∧ b < 64 ∧ k < 2 ^ 24 ∧ kk < 2 ^ 24

theorem keys_strict (hv : TabCert2.UpTo T.vertOK T.nv) : ∀ i j, i < j → j < T.nv → T.key i < T.key j := by
  have step : ∀ i, i + 1 < T.nv → T.key i < T.key (i + 1) := by
    intro i hi
    have h := hv i (by omega)
    simp only [vertOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.1.1.1.1 with h' | h'
    · omega
    · exact h'
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact lt_trans (ih h (by omega)) (step j hj)
    · subst h; exact step i hj

theorem matches_unique (hv : TabCert2.UpTo T.vertOK T.nv) {i j a b k kk : ℕ}
    (hi : T.Matches i a b k kk) (hj : T.Matches j a b k kk) : i = j := by
  have key_eq : T.key i = T.key j := by rw [hi.2.1, hj.2.1]
  rcases lt_trichotomy i j with h | h | h
  · exact absurd key_eq (ne_of_lt (T.keys_strict hv i j h hj.1))
  · exact h
  · exact absurd key_eq.symm (ne_of_lt (T.keys_strict hv j i h hi.1))

theorem decode {i a b k kk : ℕ} (hi : T.Matches i a b k kk) :
    T.ka i = a ∧ T.kb i = b ∧ T.kk1 i = k ∧ T.kk2 i = kk := by
  obtain ⟨_, hkey, ha, hb, hk, hkk⟩ := hi
  unfold ka kb kk1 kk2
  rw [hkey]
  exact rkey_decode ha hb hk hkk

open Classical in
/-- The rank of a product vertex: that of its numbered vertex, `0` if it has none. -/
noncomputable def rank (a b k kk : ℕ) : ℕ :=
  if h : ∃ i, T.Matches i a b k kk then T.rk (Nat.find h) else 0

theorem rank_eq (hv : TabCert2.UpTo T.vertOK T.nv) {i a b k kk : ℕ} (hi : T.Matches i a b k kk) :
    T.rank a b k kk = T.rk i := by
  classical
  have hex : ∃ i, T.Matches i a b k kk := ⟨i, hi⟩
  unfold rank
  rw [dif_pos hex, T.matches_unique hv (Nat.find_spec hex) hi]

/-- **Soundness of the rank checker.** -/
theorem rankOK (hv : TabCert2.UpTo T.vertOK T.nv) (hi : ∀ n < 4096, T.initOK n = true) :
    RankOK T.step T.vlist T.klist (fun a b k kk => ∃ i, T.Matches i a b k kk) T.rank T.R where
  init := by
    intro d0 d1 k1 kk1 k2 kk2 hd0 hd1 h1 h2 h3 h4
    have hn := hi (d0 * 64 + d1) (by omega)
    have e1 : (d0 * 64 + d1) / 64 = d0 := by omega
    have e2 : (d0 * 64 + d1) % 64 = d1 := by omega
    simp only [initOK, e1, e2, h1, h2, h3, h4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
    obtain ⟨⟨⟨hf, hk2⟩, hkk2⟩, hkey⟩ := hn
    exact ⟨_, hf, hkey, hd0, hd1, hk2, hkk2⟩
  next := by
    intro a b d k kk k' kk' hd ⟨i, hmi⟩ hvd h1 h2
    have hvi := hv i hmi.1
    obtain ⟨ha, hb, hk, hkk⟩ := T.decode hmi
    simp only [vertOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvi
    obtain ⟨⟨⟨_, hrk⟩, hlist⟩, hall⟩ := hvi
    rw [ha, hb, hk, hkk] at hlist hall
    have hmem : d ∈ T.conts a b k kk := by
      simp only [conts, List.mem_filter, Bool.and_eq_true]
      exact ⟨List.contains_iff_mem.mp hvd, by rw [h1]; rfl, by rw [h2]; rfl⟩
    rw [← hlist] at hmem
    obtain ⟨⟨d', j⟩, hdj, hd'⟩ := List.mem_map.mp hmem
    simp only at hd'
    subst hd'
    have hok := (List.all_eq_true.mp hall) (d', j) hdj
    simp only [stepOK, h1, h2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨hj, hk2⟩, hkk2⟩, _⟩, hkey⟩, hineq⟩ := hok
    have hmj : T.Matches j b d' k' kk' := ⟨hj, hkey, hmi.2.2.2.1, hd, hk2, hkk2⟩
    refine ⟨⟨j, hmj⟩, ?_⟩
    rw [T.rank_eq hv hmi, T.rank_eq hv hmj]
    exact hineq
  bound := by
    intro a b k kk ⟨i, hmi⟩
    rw [T.rank_eq hv hmi]
    have hvi := hv i hmi.1
    simp only [vertOK, Bool.and_eq_true, decide_eq_true_eq] at hvi
    exact hvi.1.1.2

end RankTab

end StripRegular
