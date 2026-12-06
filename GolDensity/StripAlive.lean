import GolDensity.StripCheck2
import GolDensity.Symmetry

/-!
# Extension skeletons never reject a configuration ((L3), the `halive` hypothesis)

An upward extension skeleton of depth `d` (`gol_density.strips.extension_skeleton`) rejects a row
pair word exactly when the pair does not extend by `d` rows above with every window in the window
set.  Recursively: the pair `(i - 1, i)` extends by `d` rows iff there is a row `i - 2` such that the
windows of the band `(i - 2, i - 1, i)` are valid at its interior columns and the pair `(i - 2, i - 1)`
extends by `d - 1` rows.  So the depth-`d` automaton `A` is checked against the depth-`d - 1`
automaton `B` by a finite simulation (`SimCert`): its states are joint states `(k, n, p, c, kb)` (the
state of `A`, the number of columns read capped at 2, the last two column letters of the band, the
state of `B`), each listing its successors, and the check `SimCert.jOK` says that every letter `e`
compatible with the windows and with `B` leads to a listed joint state with `A` alive.
`SimCert.sound` turns this into `Sound`: on every configuration whose windows are valid the run of
`A` on any row-pair word stays alive.  Depth 0 is the automaton that never rejects
(`sound_const`).

The certificate skeleton is the product of the upward automaton and the downward one (the upward one
read on vertically flipped letters); `ProdCert.sound` checks the product against its two factors,
using the reflection `x ∘ flipY` of the configuration (the window set must be flip symmetric,
`FlipSym`).
-/

namespace StripRegular

/-- The run of a partial automaton over `ℕ` from state `0`. -/
def orun (step : ℕ → ℕ → Option ℕ) (g : ℕ → ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | n + 1 => (orun step g n).bind fun k => step k (g n)

/-- All windows of `x` lie in the window set given by the lists `vl a b`. -/
def WinOK (vl : ℕ → ℕ → List ℕ) (x : Config) : Prop :=
  ∀ j i : ℤ, (vl (colCode x (j - 1) i) (colCode x j i)).contains (colCode x (j + 1) i) = true

/-- The automaton stays alive on every row-pair word of a configuration with valid windows. -/
def Sound (vl : ℕ → ℕ → List ℕ) (step : ℕ → ℕ → Option ℕ) : Prop :=
  ∀ x, WinOK vl x → ∀ (a i : ℤ) (n : ℕ), (orun step (fun m => (pairCode x (a - 1 + m) i : ℕ)) n).isSome

theorem sound_const (vl : ℕ → ℕ → List ℕ) : Sound vl (fun _ _ => some 0) := by
  intro x _ a i n
  have : ∀ n, orun (fun _ _ => some 0) (fun m => (pairCode x (a - 1 + m) i : ℕ)) n = some 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [orun, ih, Option.bind_some]
  rw [this]; rfl

/-- Key of a joint state `(k, n, p, c, kb)` (`n < 4`, `p, c < 64`, `kb < 2^24`; `k` unbounded). -/
def jkey (k n p c kb : ℕ) : ℕ := (((k * 4 + n) * 64 + p) * 64 + c) * 2 ^ 24 + kb

theorem jkey_decode {k n p c kb : ℕ} (hn : n < 4) (hp : p < 64) (hc : c < 64) (hkb : kb < 2 ^ 24) :
    jkey k n p c kb / 2 ^ 38 = k ∧ jkey k n p c kb / 2 ^ 36 % 4 = n ∧ jkey k n p c kb / 2 ^ 30 % 64 = p ∧
      jkey k n p c kb / 2 ^ 24 % 64 = c ∧ jkey k n p c kb % 2 ^ 24 = kb := by
  unfold jkey
  norm_num at hkb ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A simulation certificate of the depth-`d` automaton `stepA` against the depth-`d - 1` automaton
`stepB`. -/
structure SimCert where
  stepA : ℕ → ℕ → Option ℕ
  stepB : ℕ → ℕ → Option ℕ
  vlist : ℕ → ℕ → List ℕ
  nj : ℕ
  key : ℕ → ℕ
  succ : ℕ → List (ℕ × ℕ)

namespace SimCert

variable (S : SimCert)

def jk (i : ℕ) : ℕ := S.key i / 2 ^ 38
def jn (i : ℕ) : ℕ := S.key i / 2 ^ 36 % 4
def jp (i : ℕ) : ℕ := S.key i / 2 ^ 30 % 64
def jc (i : ℕ) : ℕ := S.key i / 2 ^ 24 % 64
def jb (i : ℕ) : ℕ := S.key i % 2 ^ 24

/-- Candidate letters: any letter for the first two columns, then the valid continuations. -/
def cands (n p c : ℕ) : List ℕ := if 2 ≤ n then S.vlist p c else List.range 64

/-- The letters that keep `B` alive. -/
def conts (n p c kb : ℕ) : List ℕ :=
  (S.cands n p c).filter fun e => (S.stepB kb (TabCert.topN e)).isSome

def edgeOK (k n c kb : ℕ) (ej : ℕ × ℕ) : Bool :=
  match S.stepA k (TabCert.botN ej.1), S.stepB kb (TabCert.topN ej.1) with
  | some k2, some kb2 => decide (ej.2 < S.nj) && decide (kb2 < 2 ^ 24) &&
      (S.key ej.2 == jkey k2 (min (n + 1) 2) c ej.1 kb2)
  | _, _ => false

/-- The test at joint state `i`. -/
def jOK (i : ℕ) : Bool :=
  ((S.succ i).map Prod.fst == S.conts (S.jn i) (S.jp i) (S.jc i) (S.jb i)) &&
  (S.succ i).all (S.edgeOK (S.jk i) (S.jn i) (S.jc i) (S.jb i))

def startOK : Bool := decide (0 < S.nj) && (S.key 0 == 0)

theorem decode {i k n p c kb : ℕ} (h : S.key i = jkey k n p c kb) (hn : n < 4) (hp : p < 64) (hc : c < 64)
    (hkb : kb < 2 ^ 24) : S.jk i = k ∧ S.jn i = n ∧ S.jp i = p ∧ S.jc i = c ∧ S.jb i = kb := by
  unfold jk jn jp jc jb
  rw [h]
  exact jkey_decode hn hp hc hkb

theorem colCode_lt (x : Config) (j i : ℤ) : (colCode x j i : ℕ) < 64 := (colCode x j i).isLt

theorem top_colCode (x : Config) (j i : ℤ) :
    TabCert.topN (colCode x j i) = (pairCode x j i : ℕ) := by
  rw [TabCert.topN_eq, top64_colCode]

theorem bot_colCode (x : Config) (j i : ℤ) :
    TabCert.botN (colCode x j (i - 1)) = (pairCode x j i : ℕ) := by
  rw [TabCert.botN_eq, bot64_colCode, sub_add_cancel]

/-- **Soundness of the simulation check**: if the depth-`d - 1` automaton is sound, so is the
depth-`d` one. -/
theorem sound (hB : Sound S.vlist S.stepB) (h0 : S.startOK = true) (hall : ∀ i < S.nj, S.jOK i = true) :
    Sound S.vlist S.stepA := by
  intro x hx a i
  simp only [startOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h0
  -- the band letters (rows i - 2, i - 1, i)
  let e : ℕ → ℕ := fun m => (colCode x (a - 1 + m) (i - 1) : ℕ)
  let P : ℕ → ℕ := fun m => if 2 ≤ m then e (m - 2) else 0
  let Cc : ℕ → ℕ := fun m => if 1 ≤ m then e (m - 1) else 0
  have hPl : ∀ m, P m < 64 := fun m => by
    simp only [P]; split
    · exact colCode_lt _ _ _
    · omega
  have hCl : ∀ m, Cc m < 64 := fun m => by
    simp only [Cc]; split
    · exact colCode_lt _ _ _
    · omega
  have hBs := hB x hx a (i - 1)
  have claim : ∀ m, ∃ k kb idx, orun S.stepA (fun m => (pairCode x (a - 1 + m) i : ℕ)) m = some k ∧
      orun S.stepB (fun m => (pairCode x (a - 1 + m) (i - 1) : ℕ)) m = some kb ∧ idx < S.nj ∧
      S.key idx = jkey k (min m 2) (P m) (Cc m) kb ∧ kb < 2 ^ 24 := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, 0, rfl, rfl, h0.1, by rw [h0.2]; simp [jkey, P, Cc], by norm_num⟩
    | succ m ih =>
      obtain ⟨k, kb, idx, hA, hBr, hidx, hkey, hkb⟩ := ih
      obtain ⟨hk, hn, hp, hc, hb⟩ := S.decode hkey (by omega) (hPl m) (hCl m) hkb
      have hj := hall idx hidx
      simp only [jOK, Bool.and_eq_true, beq_iff_eq] at hj
      obtain ⟨hlist, hedges⟩ := hj
      rw [hn, hp, hc, hb] at hlist
      rw [hk, hn, hc, hb] at hedges
      -- the next band letter is a candidate
      have hcand : e m ∈ S.cands (min m 2) (P m) (Cc m) := by
        unfold cands
        split
        · have h2 : 2 ≤ m := by omega
          have hw := hx (a - 1 + ((m - 1 : ℕ) : ℤ)) (i - 1)
          have e1 : a - 1 + ((m - 1 : ℕ) : ℤ) - 1 = a - 1 + ((m - 2 : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub h2]; ring
          have e2 : a - 1 + ((m - 1 : ℕ) : ℤ) + 1 = a - 1 + (m : ℤ) := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
          rw [e1, e2, List.contains_iff_mem] at hw
          simp only [P, Cc, e, if_pos h2, if_pos (by omega : 1 ≤ m)]
          exact hw
        · exact List.mem_range.mpr (colCode_lt _ _ _)
      -- B stays alive on the next upper pair
      have hBn := hBs (m + 1)
      simp only [orun, hBr, Option.bind_some] at hBn
      obtain ⟨kb2, hkb2⟩ := Option.isSome_iff_exists.mp hBn
      have htop : TabCert.topN (e m) = (pairCode x (a - 1 + m) (i - 1) : ℕ) := top_colCode _ _ _
      have hmem : e m ∈ S.conts (min m 2) (P m) (Cc m) kb := by
        simp only [conts, List.mem_filter]
        exact ⟨hcand, by rw [htop, hkb2]; rfl⟩
      rw [← hlist] at hmem
      obtain ⟨⟨e', j⟩, hej, he'⟩ := List.mem_map.mp hmem
      simp only at he'
      subst he'
      have hok := (List.all_eq_true.mp hedges) (e m, j) hej
      have hbot : TabCert.botN (e m) = (pairCode x (a - 1 + m) i : ℕ) := bot_colCode _ _ _
      simp only [edgeOK] at hok
      rw [htop, hkb2, hbot] at hok
      revert hok
      cases hA2 : S.stepA k (pairCode x (a - 1 + m) i : ℕ) with
      | none => simp
      | some k2 =>
        intro hok
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨⟨hjl, hkb2l⟩, hkeyj⟩ := hok
        refine ⟨k2, kb2, j, ?_, ?_, hjl, ?_, hkb2l⟩
        · simp only [orun, hA, Option.bind_some, hA2]
        · simp only [orun, hBr, Option.bind_some, hkb2]
        · have e1 : min (min m 2 + 1) 2 = min (m + 1) 2 := by omega
          have e2 : Cc m = P (m + 1) := by
            simp only [Cc, P]
            by_cases hm : 1 ≤ m
            · rw [if_pos hm, if_pos (by omega : 2 ≤ m + 1), show m + 1 - 2 = m - 1 by omega]
            · rw [if_neg hm, if_neg (by omega : ¬ 2 ≤ m + 1)]
          have e3 : e m = Cc (m + 1) := by
            simp only [Cc]
            rw [if_pos (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
          rw [hkeyj, e1, e2, e3]
  intro n
  obtain ⟨k, _, _, hA, _⟩ := claim n
  rw [hA]; rfl

end SimCert

/-! ### Reflection and the product skeleton -/

/-- Vertical flip of a row-pair code (swap the two rows). -/
def flipN (g : ℕ) : ℕ := g / 2 % 2 + 2 * (g % 2) + 4 * (g / 8 % 2) + 8 * (g / 4 % 2)

/-- Vertical flip of a column-letter code (swap rows `0` and `2`). -/
def flip64N (d : ℕ) : ℕ :=
  d / 4 % 2 + 2 * (d / 2 % 2) + 4 * (d % 2) + 8 * (d / 32 % 2) + 16 * (d / 16 % 2) + 32 * (d / 8 % 2)

theorem life_flipY (x : Config) : life (x ∘ flipY) = life x ∘ flipY :=
  life_comp flipY flipY_add offsetList_flipY x

theorem pairCode_flip (x : Config) (j i : ℤ) :
    (pairCode (x ∘ flipY) j (1 - i) : ℕ) = flipN (pairCode x j i) := by
  simp only [pairCode, life_flipY, Function.comp_apply, flipY]
  have e1 : -(1 - i - 1) = i := by ring
  have e2 : -(1 - i) = i - 1 := by ring
  rw [e1, e2]
  unfold flipN
  cases x (j, i - 1) <;> cases x (j, i) <;> cases life x (j, i - 1) <;> cases life x (j, i) <;>
    simp [b2n]

theorem colCode_flip (x : Config) (j r : ℤ) :
    (colCode (x ∘ flipY) j r : ℕ) = flip64N (colCode x j (-r)) := by
  simp only [colCode, life_flipY, Function.comp_apply, flipY]
  have e1 : -(r - 1) = -r + 1 := by ring
  have e2 : -(r + 1) = -r - 1 := by ring
  rw [e1, e2]
  unfold flip64N
  cases x (j, -r - 1) <;> cases x (j, -r) <;> cases x (j, -r + 1) <;>
    cases life x (j, -r - 1) <;> cases life x (j, -r) <;> cases life x (j, -r + 1) <;> simp [b2n]

/-- The window set is symmetric under the vertical flip. -/
def FlipSym (vl : ℕ → ℕ → List ℕ) : Bool :=
  (List.range 64).all fun a => (List.range 64).all fun b =>
    (vl a b).all fun d => (vl (flip64N a) (flip64N b)).contains (flip64N d)

theorem winOK_flip {vl : ℕ → ℕ → List ℕ} (hs : FlipSym vl = true) {x : Config} (hx : WinOK vl x) :
    WinOK vl (x ∘ flipY) := by
  intro j i
  rw [colCode_flip, colCode_flip, colCode_flip]
  have h := hx j (-i)
  rw [List.contains_iff_mem] at h
  simp only [FlipSym, List.all_eq_true, List.mem_range] at hs
  exact hs _ (colCode_lt' x _ _) _ (colCode_lt' x _ _) _ h
where
  colCode_lt' (x : Config) (j i : ℤ) : (colCode x j i : ℕ) < 64 := (colCode x j i).isLt

/-- The product skeleton `step` against the upward automaton `stepU` and the downward one
(`stepU` on flipped letters), through the component maps `u`, `dn`. -/
structure ProdCert where
  step : ℕ → ℕ → Option ℕ
  stepU : ℕ → ℕ → Option ℕ
  K : ℕ
  u : ℕ → ℕ
  dn : ℕ → ℕ

namespace ProdCert

variable (Q : ProdCert)

def stOK (k g : ℕ) : Bool :=
  match Q.stepU (Q.u k) g, Q.stepU (Q.dn k) (flipN g) with
  | some a, some b => match Q.step k g with
    | some k2 => decide (k2 < Q.K) && (Q.u k2 == a) && (Q.dn k2 == b)
    | none => false
  | _, _ => true

def check : Bool :=
  decide (0 < Q.K) && (Q.u 0 == 0) && (Q.dn 0 == 0) &&
    (List.range Q.K).all fun k => (List.range 16).all fun g => Q.stOK k g

theorem sound {vl : ℕ → ℕ → List ℕ} (hU : Sound vl Q.stepU) (hs : FlipSym vl = true)
    (hQ : ∀ k < Q.K, ∀ g < 16, Q.stOK k g = true) (h0 : 0 < Q.K ∧ Q.u 0 = 0 ∧ Q.dn 0 = 0) :
    Sound vl Q.step := by
  intro x hx a i
  have hup := hU x hx a i
  have hdn := hU (x ∘ flipY) (winOK_flip hs hx) a (1 - i)
  have claim : ∀ m, ∃ k, orun Q.step (fun m => (pairCode x (a - 1 + m) i : ℕ)) m = some k ∧ k < Q.K ∧
      orun Q.stepU (fun m => (pairCode x (a - 1 + m) i : ℕ)) m = some (Q.u k) ∧
      orun Q.stepU (fun m => (pairCode (x ∘ flipY) (a - 1 + m) (1 - i) : ℕ)) m = some (Q.dn k) := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl, h0.1, by rw [h0.2.1]; rfl, by rw [h0.2.2]; rfl⟩
    | succ m ih =>
      obtain ⟨k, hk, hkK, hu, hd⟩ := ih
      have hu1 := hup (m + 1)
      have hd1 := hdn (m + 1)
      simp only [orun, hu, hd, Option.bind_some] at hu1 hd1
      obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.mp hu1
      obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp hd1
      have hst := hQ k hkK (pairCode x (a - 1 + m) i) (pairCode x (a - 1 + m) i).isLt
      rw [pairCode_flip] at hb2
      simp only [stOK, ha2, hb2] at hst
      revert hst
      cases hs2 : Q.step k (pairCode x (a - 1 + m) i : ℕ) with
      | none => simp
      | some k2 =>
        intro hst
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
        obtain ⟨⟨hK2, hu2⟩, hd2⟩ := hst
        refine ⟨k2, ?_, hK2, ?_, ?_⟩
        · simp only [orun, hk, Option.bind_some, hs2]
        · simp only [orun, hu, Option.bind_some, ha2, hu2]
        · show (orun Q.stepU (fun m => (pairCode (x ∘ flipY) (a - 1 + m) (1 - i) : ℕ)) m).bind
              (fun k => Q.stepU k (pairCode (x ∘ flipY) (a - 1 + m) (1 - i) : ℕ)) = some (Q.dn k2)
          rw [hd, Option.bind_some, pairCode_flip, hb2, hd2]
  intro n
  obtain ⟨k, hk, _⟩ := claim n
  rw [hk]; rfl

theorem sound_of_check {vl : ℕ → ℕ → List ℕ} (hU : Sound vl Q.stepU) (hs : FlipSym vl = true)
    (h : Q.check = true) : Sound vl Q.step := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  exact Q.sound hU hs (fun k hk g hg => h.2 k hk g hg) ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- The rows of the product check (for a check in blocks). -/
def rowOK (k : ℕ) : Bool := (List.range 16).all (Q.stOK k)

theorem sound_of_upTo {vl : ℕ → ℕ → List ℕ} (hU : Sound vl Q.stepU) (hs : FlipSym vl = true)
    (h0 : 0 < Q.K ∧ Q.u 0 = 0 ∧ Q.dn 0 = 0) (hr : TabCert2.UpTo Q.rowOK Q.K) : Sound vl Q.step :=
  Q.sound hU hs (fun k hk g hg => (List.all_eq_true.mp (hr k hk)) g (List.mem_range.mpr hg)) h0

end ProdCert

/-- The run of a numbered certificate's skeleton is the partial run. -/
theorem TabCert2.run_eq (T : TabCert2) (g : ℕ → Fin 16) (n : ℕ) :
    run T.cert.step T.cert.s0 g n = orun T.step (fun m => (g m : ℕ)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (run T.cert.step T.cert.s0 g n).bind (fun k => T.step k (g n)) = _
    rw [ih]; rfl

/-- `halive` for a numbered certificate whose skeleton is sound. -/
theorem TabCert2.alive_of_sound (T : TabCert2) (hS : Sound T.vlist T.step) (x : Config)
    (hx : WinOK T.vlist x) (a i : ℤ) (n : ℕ) :
    T.cert.alive (run T.cert.step T.cert.s0 (fun m => pairCode x (a - 1 + m) i) n) := by
  show (run T.cert.step T.cert.s0 (fun m => pairCode x (a - 1 + m) i) n).isSome
  rw [TabCert2.run_eq]
  exact hS x hx a i n

/-- **The strip bound for a numbered certificate with a sound skeleton**: every configuration whose
windows lie in the window set has, for every width `w + 1`, phase-averaged density eventually at most
`1/2 + (C + η (w + 1)) / (2 (w + 1)) + ε` (values over `D`). -/
theorem TabCert2.density_of_sound (T : TabCert2) (hD : 0 < T.D) (hE : Edges T.cert)
    (hS : Sound T.vlist T.step) (B : ℝ) (hφ : ∀ k g, |(T.phi k g : ℝ)| ≤ B) (hψ : ∀ k, |(T.psi k : ℝ)| ≤ B)
    (hC : 0 ≤ T.C) (hη : 0 ≤ T.eta) (x : Config) (hx : WinOK T.vlist x) (w : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + ((T.C : ℝ) / T.D + (T.eta : ℝ) / T.D * (w + 1)) /
        (2 * (w + 1 : ℕ)) + ε := by
  have hD' : (1 : ℝ) ≤ T.D := by exact_mod_cast hD
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hφ 0 0)
  have hdiv : ∀ z : ℤ, |(z : ℝ)| ≤ B → |(z : ℝ) / T.D| ≤ B := by
    intro z hz
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < T.D)]
    calc |(z : ℝ)| / T.D ≤ |(z : ℝ)| := div_le_self (abs_nonneg _) hD'
      _ ≤ B := hz
  have hBφ : ∀ (s : Option ℕ) (a : Fin 16), |T.cert.φ s a| ≤ B := by
    intro s a
    cases s with
    | none => show |(0 : ℝ)| ≤ B; simpa using hB0
    | some k => exact hdiv _ (hφ k a)
  have hBψ : ∀ s : Option ℕ, |T.cert.ψ s| ≤ B := by
    intro s
    cases s with
    | none => show |(0 : ℝ)| ≤ B; simpa using hB0
    | some k => exact hdiv _ (hψ k)
  have hC' : 0 ≤ T.cert.C := by
    show (0 : ℝ) ≤ (T.C : ℝ) / T.D
    exact div_nonneg (by exact_mod_cast hC) (by linarith)
  have hη' : 0 ≤ T.cert.η := by
    show (0 : ℝ) ≤ (T.eta : ℝ) / T.D
    exact div_nonneg (by exact_mod_cast hη) (by linarith)
  have hv : ∀ j i : ℤ, T.cert.valid (colCode x (j - 1) i) (colCode x j i) (colCode x (j + 1) i) :=
    fun j i => hx j i
  exact period2_density_of_code_cert T.cert hE rfl rfl (fun _ => rfl) hC' hη' B hBφ hBψ x hv w
    (fun a i n _ => T.alive_of_sound hS x hx a i n)

/-- **Density at most one half** from a numbered certificate with `η = 0` and a sound skeleton. -/
theorem TabCert2.density_half_of_sound (T : TabCert2) (hD : 0 < T.D) (hE : Edges T.cert)
    (hS : Sound T.vlist T.step) (B : ℝ) (hφ : ∀ k g, |(T.phi k g : ℝ)| ≤ B) (hψ : ∀ k, |(T.psi k : ℝ)| ≤ B)
    (hC : 0 ≤ T.C) (hη : T.eta = 0) (x : Config) (hx : WinOK T.vlist x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε := by
  intro ε hε
  have hD' : (0 : ℝ) < T.D := by exact_mod_cast hD
  set c : ℝ := (T.C : ℝ) / T.D with hc
  have hc0 : 0 ≤ c := div_nonneg (by exact_mod_cast hC) hD'.le
  obtain ⟨w, hw⟩ := exists_nat_gt (c / ε)
  obtain ⟨N, hN⟩ := T.density_of_sound hD hE hS B hφ hψ hC (by rw [hη]) x hx w (ε / 2) (by linarith)
  refine ⟨N, fun n hn v => ?_⟩
  have h := hN n hn v
  rw [hη] at h
  have hw1 : (0 : ℝ) < (w + 1 : ℕ) := by positivity
  have key : c / (2 * (w + 1 : ℕ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : c < ε * w := by rwa [div_lt_iff₀ hε, mul_comm] at hw
    push_cast at this ⊢
    nlinarith
  have e : ((T.C : ℝ) / T.D + ((0 : ℤ) : ℝ) / T.D * (w + 1)) / (2 * (w + 1 : ℕ)) = c / (2 * (w + 1 : ℕ)) := by
    simp [hc]
  rw [e] at h
  linarith

end StripRegular
