import GolDensity.StripAlive
import GolDensity.StripDefects

/-!
# The block lemma for numbered certificates, with local soundness (ROADMAP B.13(b))

`GolDensity/StripDefects.lean` proves the block lemma for certificates over abstract letters.  This
file gives the same for the coded certificates of `StripCode`/`StripCheck2` (`TabCert2`), which is
the form the generated checks export, and makes its hypothesis concrete:

* `period2_density_of_code_cert_defects`: the coded form (a pair `(a, i)` is `CodeGood` when the
  windows of the strip are valid and the two skeleton runs it reads stay alive);
* **local soundness** of extension skeletons: `SimCert.sound` and `ProdCert.sound` assume that every
  window of the configuration is valid.  `LSound`, `SimCert.lsound` and `ProdCert.lsound` assume it
  only in the band the automaton reads: a depth-`d` product skeleton stays alive on the row pair
  `(i - 1, i)` from column `a - 1` for `n` letters when the windows centred at rows `i - d … i + d - 1`
  and columns `a … a + n` are valid.  The checks are the same (`jOK`, `stOK`), so a certificate whose
  skeleton is checked by a chain of `SimCert`s and a `ProdCert` is locally sound with no new data;
* `TabCert2.density_half_of_lsound_sparse`: a numbered certificate with `η = 0` and a locally sound
  skeleton bounds by `1/2` the density of **every configuration with at most `Bw` windows outside
  its window set in each row**.  A pair `(a, i)` can only be bad if the box of columns
  `a … a + w + 3` and rows `i - d … i + d` holds an invalid window, so each row has at most
  `(2d + 1) Bw (w + 4)` bad strips, and the block lemma applies.

The bound `Bw` on the windows outside the final iterated core W* is the counting half of B.13
(docs/RESEARCH_LOG.md, 2026-12-13): rank functions on the plain products of the core rounds.
-/

open Finset

namespace StripRegular

/-! ### The code-level block lemma -/

/-- The strip inequality of a coded certificate for one strip `a` (width `w + 1`) and one row `i`. -/
theorem code_row_bound {σ : Type*} (c : Cert (Fin 64) (Fin 16) σ)
    (hc : Edges c) (htop : c.top = top64) (hbot : c.bot = bot64) (hchi : ∀ d, c.chi d = (chi64 d : ℝ))
    (x : Config) (w : ℕ) (a i : ℤ)
    (hx : ∀ j : ℤ, a ≤ j → j ≤ a + w → c.valid (colCode x (j - 1) i) (colCode x j i) (colCode x (j + 1) i))
    (halive : ∀ (i' : ℤ) (n : ℕ), (i' = i ∨ i' = i + 1) → n ≤ w + 3 →
      c.alive (run c.step c.s0 (fun m => pairCode x (a - 1 + m) i') n)) :
    ((∑ j ∈ Finset.Ico a (a + ((w + 1 : ℕ) : ℤ)), StripBound.excess x (j, i) : ℤ) : ℝ) ≤
      codePot c x w a (i + 1) - codePot c x w a i + (c.C + c.η * (w + 1)) := by
  have hv : ∀ j, 1 ≤ j → j ≤ w + 1 →
      c.valid (colCode x (a - 1 + ((j - 1 : ℕ) : ℤ)) i) (colCode x (a - 1 + (j : ℤ)) i)
        (colCode x (a - 1 + ((j + 1 : ℕ) : ℤ)) i) := by
    intro j hj hj2
    have := hx (a - 1 + (j : ℤ)) (by omega) (by omega)
    have e1 : a - 1 + ((j - 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) - 1 := by push_cast [Nat.cast_sub hj]; ring
    have e2 : a - 1 + ((j + 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) + 1 := by push_cast; ring
    rw [e1, e2]; exact this
  have hal : ∀ n, n ≤ w + 3 →
      c.alive (run c.step c.s0 (c.top ∘ fun n : ℕ => colCode x (a - 1 + (n : ℤ)) i) n) ∧
      c.alive (run c.step c.s0 (c.bot ∘ fun n : ℕ => colCode x (a - 1 + (n : ℤ)) i) n) := by
    intro n hn
    have et : (c.top ∘ fun n : ℕ => colCode x (a - 1 + (n : ℤ)) i) =
        fun m : ℕ => pairCode x (a - 1 + (m : ℤ)) i := by
      funext m; simp [htop, top64_colCode]
    have eb : (c.bot ∘ fun n : ℕ => colCode x (a - 1 + (n : ℤ)) i) =
        fun m : ℕ => pairCode x (a - 1 + (m : ℤ)) (i + 1) := by
      funext m; simp [hbot, bot64_colCode]
    rw [et, eb]; exact ⟨halive i n (Or.inl rfl) hn, halive (i + 1) n (Or.inr rfl) hn⟩
  have hb := word_bound c (fun n => colCode x (a - 1 + n) i) hc w hv hal
  have hl : ∑ j ∈ Finset.Ico 1 (w + 2), (c.chi (colCode x (a - 1 + (j : ℤ)) i) - c.η) =
      ((∑ j ∈ Finset.Ico a (a + ((w + 1 : ℕ) : ℤ)), StripBound.excess x (j, i) : ℤ) : ℝ) -
        c.η * (w + 1) := by
    rw [Finset.sum_sub_distrib]
    simp only [hchi, chi64_colCode]
    rw [sum_reindex (fun j => (StripBound.excess x (j, i) : ℝ)) a w]
    push_cast; simp; ring
  have hp1 : pot c.step c.s0 c.φ c.ψ (c.bot ∘ fun n => colCode x (a - 1 + n) i) (w + 3) =
      codePot c x w a (i + 1) := by
    unfold codePot; congr 1; funext n; simp [hbot, bot64_colCode]
  have hp2 : pot c.step c.s0 c.φ c.ψ (c.top ∘ fun n => colCode x (a - 1 + n) i) (w + 3) =
      codePot c x w a i := by
    unfold codePot; congr 1; funext n; simp [htop, top64_colCode]
  rw [hl, hp1, hp2] at hb
  linarith

/-- A (strip, row) pair is good for a coded certificate when the strip's windows are valid and the two
skeleton runs it reads stay alive. -/
def CodeGood {σ : Type*} (c : Cert (Fin 64) (Fin 16) σ) (x : Config) (w : ℕ) (a i : ℤ) : Prop :=
  (∀ j : ℤ, a ≤ j → j ≤ a + w → c.valid (colCode x (j - 1) i) (colCode x j i) (colCode x (j + 1) i)) ∧
  (∀ (i' : ℤ) (n : ℕ), (i' = i ∨ i' = i + 1) → n ≤ w + 3 →
    c.alive (run c.step c.s0 (fun m => pairCode x (a - 1 + m) i') n))

end StripRegular

open StripRegular in
/-- **The block lemma, coded form.** -/
theorem period2_density_of_code_cert_defects {σ : Type*}
    (c : Cert (Fin 64) (Fin 16) σ)
    (hc : Edges c) (htop : c.top = top64) (hbot : c.bot = bot64) (hchi : ∀ d, c.chi d = (chi64 d : ℝ))
    (hC : 0 ≤ c.C) (hη : 0 ≤ c.η) (B : ℝ) (hφ : ∀ k a, |c.φ k a| ≤ B) (hψ : ∀ k, |c.ψ k| ≤ B)
    (x : Config) (w K : ℕ)
    (hK : ∀ (i : ℤ) (T : Finset ℤ), (∀ a ∈ T, ¬ CodeGood c x w a i) → T.card ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + (c.C + c.η * (w + 1)) / (2 * (w + 1 : ℕ)) + ε := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hψ c.s0)
  exact period2_density_of_strip_potential_defects x (w + 1) (by omega) (c.C + c.η * (w + 1))
    ((w + 3 + 1) * B) (by positivity) (codePot c x w)
    (fun a i => by
      have := abs_pot_le c.step c.s0 c.φ c.ψ (fun n => pairCode x (a - 1 + n) i) (w + 3) B hφ hψ
      unfold codePot; push_cast at this ⊢; linarith)
    (fun a i => ¬ CodeGood c x w a i) K hK
    (fun a i hg => by
      have hg' := not_not.mp hg
      exact code_row_bound c hc htop hbot hchi x w a i hg'.1 hg'.2)

open StripRegular in
/-- **The block lemma with `η = 0`, coded form**: boundedly many bad strips per row, for every width,
give density at most `1/2`. -/
theorem period2_density_le_half_of_code_cert_defects {σ : Type*}
    (c : Cert (Fin 64) (Fin 16) σ)
    (hc : Edges c) (htop : c.top = top64) (hbot : c.bot = bot64) (hchi : ∀ d, c.chi d = (chi64 d : ℝ))
    (hC : 0 ≤ c.C) (hη : c.η = 0) (B : ℝ) (hφ : ∀ k a, |c.φ k a| ≤ B) (hψ : ∀ k, |c.ψ k| ≤ B)
    (x : Config)
    (hK : ∀ w : ℕ, ∃ K : ℕ, ∀ (i : ℤ) (T : Finset ℤ), (∀ a ∈ T, ¬ CodeGood c x w a i) → T.card ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε := by
  intro ε hε
  obtain ⟨w, hw⟩ := exists_nat_gt (c.C / ε)
  obtain ⟨K, hK'⟩ := hK w
  obtain ⟨N, hN⟩ := period2_density_of_code_cert_defects c hc htop hbot hchi hC hη.ge B hφ hψ
    x w K hK' (ε / 2) (by linarith)
  refine ⟨N, fun n hn v => (hN n hn v).trans ?_⟩
  rw [hη, zero_mul, add_zero]
  have hw1 : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by positivity
  have : c.C / (2 * ((w + 1 : ℕ) : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hε).mp hw
    push_cast
    nlinarith
  linarith

namespace StripRegular

/-! ### Local soundness of extension skeletons -/

/-- The windows of `x` centred at columns `j0 … j1` and rows `i0 … i1` lie in the window set. -/
def WinOKOn (vl : ℕ → ℕ → List ℕ) (x : Config) (j0 j1 i0 i1 : ℤ) : Prop :=
  ∀ j i : ℤ, j0 ≤ j → j ≤ j1 → i0 ≤ i → i ≤ i1 →
    (vl (colCode x (j - 1) i) (colCode x j i)).contains (colCode x (j + 1) i) = true

theorem WinOKOn.mono {vl : ℕ → ℕ → List ℕ} {x : Config} {j0 j1 i0 i1 j0' j1' i0' i1' : ℤ}
    (h : WinOKOn vl x j0 j1 i0 i1) (hj0 : j0 ≤ j0') (hj1 : j1' ≤ j1) (hi0 : i0 ≤ i0') (hi1 : i1' ≤ i1) :
    WinOKOn vl x j0' j1' i0' i1' :=
  fun j i h1 h2 h3 h4 => h j i (by omega) (by omega) (by omega) (by omega)

/-- **Local soundness of an upward automaton of depth `d`**: its run on the row pair `(i - 1, i)` from
column `a - 1` stays alive for `n` letters when the windows centred at rows `i - d … i - 1` and columns
`a … a + n` are valid. -/
def LSound (vl : ℕ → ℕ → List ℕ) (step : ℕ → ℕ → Option ℕ) (d : ℕ) : Prop :=
  ∀ (x : Config) (a i : ℤ) (n : ℕ), WinOKOn vl x a (a + n) (i - d) (i - 1) →
    (orun step (fun m => (pairCode x (a - 1 + m) i : ℕ)) n).isSome

theorem lsound_const (vl : ℕ → ℕ → List ℕ) (d : ℕ) : LSound vl (fun _ _ => some 0) d := by
  intro x a i n _
  have : ∀ n, orun (fun _ _ => some 0) (fun m => (pairCode x (a - 1 + m) i : ℕ)) n = some 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [orun, ih, Option.bind_some]
  rw [this]; rfl

namespace SimCert

variable (S : SimCert)

/-- **`SimCert.sound`, locally**: the same checks give local soundness one depth up. -/
theorem lsound {d : ℕ} (hB : LSound S.vlist S.stepB d) (h0 : S.startOK = true)
    (hall : ∀ i < S.nj, S.jOK i = true) : LSound S.vlist S.stepA (d + 1) := by
  intro x a i n hx
  simp only [startOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h0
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
  have hBs : ∀ m, m ≤ n → (orun S.stepB (fun m => (pairCode x (a - 1 + m) (i - 1) : ℕ)) m).isSome := by
    intro m hm
    apply hB x a (i - 1) m
    exact hx.mono le_rfl (by omega) (by push_cast; omega) (by omega)
  have claim : ∀ m, m ≤ n → ∃ k kb idx, orun S.stepA (fun m => (pairCode x (a - 1 + m) i : ℕ)) m = some k ∧
      orun S.stepB (fun m => (pairCode x (a - 1 + m) (i - 1) : ℕ)) m = some kb ∧ idx < S.nj ∧
      S.key idx = jkey k (min m 2) (P m) (Cc m) kb ∧ kb < 2 ^ 24 := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, 0, 0, rfl, rfl, h0.1, by rw [h0.2]; simp [jkey, P, Cc], by norm_num⟩
    | succ m ih =>
      intro hm
      obtain ⟨k, kb, idx, hA, hBr, hidx, hkey, hkb⟩ := ih (by omega)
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
            (by push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; omega)
            (by push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; omega) (by push_cast; omega) le_rfl
          have e1 : a - 1 + ((m - 1 : ℕ) : ℤ) - 1 = a - 1 + ((m - 2 : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub h2]; ring
          have e2 : a - 1 + ((m - 1 : ℕ) : ℤ) + 1 = a - 1 + (m : ℤ) := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
          rw [e1, e2, List.contains_iff_mem] at hw
          simp only [P, Cc, e, if_pos h2, if_pos (by omega : 1 ≤ m)]
          exact hw
        · exact List.mem_range.mpr (colCode_lt _ _ _)
      -- B stays alive on the next upper pair
      have hBn := hBs (m + 1) hm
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
  obtain ⟨k, _, _, hA, _⟩ := claim n le_rfl
  rw [hA]; rfl

end SimCert

/-- Flipping a box of valid windows. -/
theorem winOKOn_flip {vl : ℕ → ℕ → List ℕ} (hs : FlipSym vl = true) {x : Config} {j0 j1 i0 i1 : ℤ}
    (hx : WinOKOn vl x j0 j1 i0 i1) : WinOKOn vl (x ∘ flipY) j0 j1 (-i1) (-i0) := by
  intro j i h1 h2 h3 h4
  rw [colCode_flip, colCode_flip, colCode_flip]
  have h := hx j (-i) h1 h2 (by omega) (by omega)
  rw [List.contains_iff_mem] at h
  simp only [FlipSym, List.all_eq_true, List.mem_range] at hs
  exact hs _ (colCode x (j - 1) (-i)).isLt _ (colCode x j (-i)).isLt _ h

/-- **Local soundness of a product skeleton of depth `d`** (upward and downward): its run on the row
pair `(i - 1, i)` from column `a - 1` stays alive for `n` letters when the windows centred at rows
`i - d … i + d - 1` and columns `a … a + n` are valid. -/
def LSound2 (vl : ℕ → ℕ → List ℕ) (step : ℕ → ℕ → Option ℕ) (d : ℕ) : Prop :=
  ∀ (x : Config) (a i : ℤ) (n : ℕ), WinOKOn vl x a (a + n) (i - d) (i + d - 1) →
    (orun step (fun m => (pairCode x (a - 1 + m) i : ℕ)) n).isSome

namespace ProdCert

variable (Q : ProdCert)

/-- **`ProdCert.sound`, locally.** -/
theorem lsound {vl : ℕ → ℕ → List ℕ} {d : ℕ} (hU : LSound vl Q.stepU d) (hs : FlipSym vl = true)
    (hQ : ∀ k < Q.K, ∀ g < 16, Q.stOK k g = true) (h0 : 0 < Q.K ∧ Q.u 0 = 0 ∧ Q.dn 0 = 0) :
    LSound2 vl Q.step d := by
  intro x a i n hx
  have hup : ∀ m, m ≤ n → (orun Q.stepU (fun m => (pairCode x (a - 1 + m) i : ℕ)) m).isSome :=
    fun m hm => hU x a i m (hx.mono le_rfl (by omega) le_rfl (by omega))
  have hdn : ∀ m, m ≤ n →
      (orun Q.stepU (fun m => (pairCode (x ∘ flipY) (a - 1 + m) (1 - i) : ℕ)) m).isSome :=
    fun m hm => hU (x ∘ flipY) a (1 - i) m
      ((winOKOn_flip hs hx).mono le_rfl (by omega) (by omega) (by omega))
  have claim : ∀ m, m ≤ n → ∃ k, orun Q.step (fun m => (pairCode x (a - 1 + m) i : ℕ)) m = some k ∧
      k < Q.K ∧ orun Q.stepU (fun m => (pairCode x (a - 1 + m) i : ℕ)) m = some (Q.u k) ∧
      orun Q.stepU (fun m => (pairCode (x ∘ flipY) (a - 1 + m) (1 - i) : ℕ)) m = some (Q.dn k) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, rfl, h0.1, by rw [h0.2.1]; rfl, by rw [h0.2.2]; rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨k, hk, hkK, hu, hd⟩ := ih (by omega)
      have hu1 := hup (m + 1) hm
      have hd1 := hdn (m + 1) hm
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
  obtain ⟨k, hk, _⟩ := claim n le_rfl
  rw [hk]; rfl

theorem lsound_of_upTo {vl : ℕ → ℕ → List ℕ} {d : ℕ} (hU : LSound vl Q.stepU d) (hs : FlipSym vl = true)
    (h0 : 0 < Q.K ∧ Q.u 0 = 0 ∧ Q.dn 0 = 0) (hr : TabCert2.UpTo Q.rowOK Q.K) : LSound2 vl Q.step d :=
  Q.lsound hU hs (fun k hk g hg => (List.all_eq_true.mp (hr k hk)) g (List.mem_range.mpr hg)) h0

end ProdCert

/-! ### Sparse invalid windows -/

namespace TabCert2

variable (T : TabCert2)

/-- A box of valid windows makes a strip good. -/
theorem codeGood_of_box {d : ℕ} (hS : LSound2 T.vlist T.step d) (x : Config) (w : ℕ) (a i : ℤ)
    (hx : WinOKOn T.vlist x a (a + w + 3) (i - d) (i + d)) : CodeGood T.cert x w a i := by
  refine ⟨fun j h1 h2 => ?_, fun i' n hi' hn => ?_⟩
  · show T.valid _ _ _ = true
    exact hx j i h1 (by omega) (by omega) (by omega)
  · show (run T.cert.step T.cert.s0 (fun m => pairCode x (a - 1 + m) i') n).isSome
    rw [TabCert2.run_eq]
    apply hS x a i' n
    rcases hi' with rfl | rfl
    · exact hx.mono le_rfl (by omega) le_rfl (by omega)
    · exact hx.mono le_rfl (by omega) (by omega) (by omega)

/-- At most `Bw` invalid windows in each row give at most `(2d + 1) Bw (w + 4)` bad strips in each row. -/
theorem card_bad_le {d : ℕ} (hS : LSound2 T.vlist T.step d) (x : Config) (Bw : ℕ)
    (hx : ∀ (r : ℤ) (J : Finset ℤ),
      (∀ j ∈ J, (T.vlist (colCode x (j - 1) r) (colCode x j r)).contains (colCode x (j + 1) r) = false) →
        J.card ≤ Bw)
    (w : ℕ) (i : ℤ) (S : Finset ℤ) (hSb : ∀ a ∈ S, ¬ CodeGood T.cert x w a i) :
    S.card ≤ (2 * d + 1) * Bw * (w + 4) := by
  classical
  let bad : ℤ → ℤ → Prop := fun j r =>
    (T.vlist (colCode x (j - 1) r) (colCode x j r)).contains (colCode x (j + 1) r) = false
  let cols : Finset ℤ := S.biUnion fun a => Finset.Icc a (a + w + 3)
  let Inv : ℤ → Finset ℤ := fun r => cols.filter fun j => bad j r
  have hsub : S ⊆ (Finset.Icc (i - d) (i + d)).biUnion
      (fun r => (Inv r).biUnion fun j => Finset.Icc (j - w - 3) j) := by
    intro a ha
    have hng := hSb a ha
    have hnb : ¬ WinOKOn T.vlist x a (a + w + 3) (i - d) (i + d) := fun hb => hng (T.codeGood_of_box hS x w a i hb)
    simp only [WinOKOn, not_forall] at hnb
    obtain ⟨j, r, h1, h2, h3, h4, hj⟩ := hnb
    have hjr : bad j r := by simpa [bad] using hj
    simp only [Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨r, ⟨h3, h4⟩, j, ?_, by omega, h1⟩
    simp only [Inv, cols, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨⟨a, ha, h1, h2⟩, hjr⟩
  have hInv : ∀ r, (Inv r).card ≤ Bw := fun r => hx r (Inv r) (fun j hj => (Finset.mem_filter.mp hj).2)
  calc S.card ≤ ((Finset.Icc (i - d) (i + d)).biUnion
        (fun r => (Inv r).biUnion fun j => Finset.Icc (j - w - 3) j)).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.Icc (i - d) (i + d), ((Inv r).biUnion fun j => Finset.Icc (j - w - 3) j).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.Icc (i - d) (i + d), ∑ j ∈ Inv r, (Finset.Icc (j - w - 3) j).card :=
        Finset.sum_le_sum fun r _ => Finset.card_biUnion_le
    _ = ∑ r ∈ Finset.Icc (i - d) (i + d), (Inv r).card * (w + 4) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hc : ∀ j ∈ Inv r, (Finset.Icc (j - w - 3) j).card = w + 4 := fun j _ => by
          rw [Int.card_Icc]; omega
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ _r ∈ Finset.Icc (i - d) (i + d), Bw * (w + 4) :=
        Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right _ (hInv r)
    _ = (2 * d + 1) * Bw * (w + 4) := by
        rw [Finset.sum_const, smul_eq_mul, Int.card_Icc]
        have : (i + d + 1 - (i - d)).toNat = 2 * d + 1 := by omega
        rw [this]; ring

/-- **The block lemma for a numbered certificate.**  A certificate with `η = 0` and a locally sound
skeleton (a chain of `SimCert`s and a `ProdCert`, `SimCert.lsound`, `ProdCert.lsound`) bounds by
`1/2` the density of every configuration with at most `Bw` windows outside its window set in each row. -/
theorem density_half_of_lsound_sparse (hD : 0 < T.D) (hE : Edges T.cert) {d : ℕ}
    (hS : LSound2 T.vlist T.step d) (B : ℝ) (hφ : ∀ k g, |(T.phi k g : ℝ)| ≤ B)
    (hψ : ∀ k, |(T.psi k : ℝ)| ≤ B) (hC : 0 ≤ T.C) (hη : T.eta = 0) (x : Config) (Bw : ℕ)
    (hx : ∀ (r : ℤ) (J : Finset ℤ),
      (∀ j ∈ J, (T.vlist (colCode x (j - 1) r) (colCode x j r)).contains (colCode x (j + 1) r) = false) →
        J.card ≤ Bw) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε := by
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
  have hη' : T.cert.η = 0 := by
    show (T.eta : ℝ) / T.D = 0
    rw [hη]; simp
  exact period2_density_le_half_of_code_cert_defects T.cert hE rfl rfl (fun _ => rfl) hC' hη' B hBφ hBψ x
    (fun w => ⟨(2 * d + 1) * Bw * (w + 4), fun i S hSb => T.card_bad_le hS x Bw hx w i S hSb⟩)

end TabCert2

end StripRegular
