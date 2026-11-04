import GolDensity.TwistedP2Core
import GolDensity.Certs.GlueAllowedData

/-!
# Glue costs density in translation families

A `3 × 3` pair window of a period-2 oscillator (a `3 × 3` block in one phase and the same block in
the next phase) is *allowed* if it is one of the `1191` windows of `glueAllowedCodes`: the static
and complementary windows, and the windows that occur in a known period-2 orbit of density `1/2`
(every orbit on a torus with at most `32` cells or on a cylinder of width at most `6`, closed under
the cheapest glue of the translation families, `search/p2_genuine_closure.py`).  Every other pair
window is *glue*.  The relaxation on the `3 × 3` pair window lets glue raise the density above
`1/2`; real configurations pay for it instead.

`GCert.glueBound2` turns a checked generalized certificate with value `1/2`, valid modulo a period
vector `s`, whose extra factors reward glue, into the bound
`density ≤ 1/2 - κ · (fraction of glue windows)` for every period-2 oscillator invariant under `s`
(`GlueBound2 s κ`).  The extra factors are a constant `2P` and a table `Y` that is `-P` for each of
the two phase orders of the centre window that is allowed; that `Y` reads the right cells is
checked through the representatives of the window cells modulo `s` (`idxOKS`), and that it counts
allowed windows through its nonzero paths (`VTree.nzPaths`).  The certificates for the translation
families are in `GolDensity/GlueFamilies.lean`.
-/

open Finset

/-! ## Pair windows and glue -/

/-- The `18` cells of the `3 × 3` pair window: the `3 × 3` block around the origin in a phase and the
same block in the next phase, phase by phase, rows from the bottom, cells from the left. -/
def pairOffsets : List Pt :=
  [(-1, -1, 0), (0, -1, 0), (1, -1, 0), (-1, 0, 0), (0, 0, 0), (1, 0, 0), (-1, 1, 0), (0, 1, 0),
   (1, 1, 0), (-1, -1, 1), (0, -1, 1), (1, -1, 1), (-1, 0, 1), (0, 0, 1), (1, 0, 1), (-1, 1, 1),
   (0, 1, 1), (1, 1, 1)]

/-- The pair window of the period-2 orbit of `x` at `v`, in the phases `t` and `t + 1`. -/
def pairWin (x : Config) (v : ℤ × ℤ) (t : ℕ) : List Bool :=
  pairOffsets.map (fun q => lift x 2 (q + (v.1, v.2, (t : ℤ))))

/-- The allowed pair windows; cell `k` of `pairOffsets` is bit `k` of the code. -/
def glueAllowed : List (List Bool) :=
  glueAllowedCodes.map (fun c => (List.range 18).map (fun k => c.testBit k))

/-- The fraction of glue windows (pair windows that are not allowed) of `x` in the box `box v n`,
over both phase orders. -/
noncomputable def glueFreq (x : Config) (v : ℤ × ℤ) (n : ℕ) : ℝ :=
  (∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
    (if pairWin x (v.1 + i, v.2 + j) t ∈ glueAllowed then (0 : ℝ) else 1)) / (2 * (n : ℝ) ^ 2)

/-- Every period-2 oscillator invariant under the translation `s` has density at most
`1/2 - κ · glueFreq` (up to `ε`, in large boxes). -/
def GlueBound2 (s : ℤ × ℤ) (κ : ℝ) : Prop :=
  ∀ x : Config, life^[2] x = x → (∀ w, x (w + s) = x w) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 - κ * glueFreq x v n + ε

set_option maxRecDepth 100000 in
theorem glueAllowedT_wf : glueAllowedT.wf 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem glueAllowedT_paths : glueAllowedT.nzPaths = glueAllowed := by decide +kernel

set_option maxRecDepth 100000 in
theorem glueAllowed_length : glueAllowed.length = 1191 := by decide +kernel

theorem mem_glueAllowed (c : List Bool) (hc : c.length = 18) (h : glueAllowedT.eval c ≠ 0) :
    c ∈ glueAllowed := by
  rw [← glueAllowedT_paths]
  exact VTree.mem_nzPaths _ 18 c glueAllowedT_wf hc h

/-- The glue indicator of a pair window, computed with the tree of allowed windows. -/
def glueInd (c : List Bool) : ℤ := if glueAllowedT.eval c = 0 then 1 else 0

/-- The bits at the positions `pos` of a list of bits. -/
def codeAt (pos : List ℕ) (π : List Bool) : List Bool := pos.map (fun k => π.getD k false)

/-- The cells of the pair window at a point of generation `0`, in a window of the generations `-1`
and `0`: code A (generation `-1`, then `0`) and code B (generation `0`, then `-1`). -/
def glueQA : List Pt := pairOffsets.map (fun q => q + (0, 0, -1))

/-- See `glueQA`. -/
def glueQB : List Pt := pairOffsets.map (fun q => if q.2.2 = 0 then q else q + (0, 0, -2))

theorem lift_two_congr (x : Config) (i j c c' : ℤ) (h : c % 2 = c' % 2) :
    lift x 2 (i, j, c) = lift x 2 (i, j, c') := by
  simp only [lift, Nat.cast_ofNat, h]

theorem glueQA_map (x : Config) (a b : ℤ) (t : ℕ) (ht : t < 2) :
    glueQA.map (fun q => lift x 2 (q + (a, b, (t : ℤ)))) = pairWin x (a, b) (1 - t) := by
  unfold glueQA pairWin
  rw [List.map_map]
  refine List.map_congr_left (fun q _ => ?_)
  obtain ⟨q1, q2, q3⟩ := q
  simp only [Function.comp, Prod.mk_add_mk, add_zero]
  apply lift_two_congr
  interval_cases t <;> (simp; try omega)

theorem glueQB_map (x : Config) (a b : ℤ) (t : ℕ) :
    glueQB.map (fun q => lift x 2 (q + (a, b, (t : ℤ)))) = pairWin x (a, b) t := by
  unfold glueQB pairWin
  rw [List.map_map]
  refine List.map_congr_left (fun q _ => ?_)
  obtain ⟨q1, q2, q3⟩ := q
  simp only [Function.comp]
  split_ifs
  · rfl
  · simp only [Prod.mk_add_mk, add_zero]
    apply lift_two_congr
    omega

theorem getD_map_of_lt {α β : Type} (l : List α) (f : α → β) (k : ℕ) (d : α) (e : β)
    (hk : k < l.length) : (l.map f).getD k e = f (l.getD k d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk]
  simp

/-! ## Certificates with extra terms, for period 2 and a period vector -/

/-- `GCert.period2_density_le_add_bad` for certificates valid modulo a period vector: a `GCert`
with `life` and `lifeBack` constraints whose extra factors are at least `-K` times a function
`bad` of the window position bounds the density of period-2 oscillators invariant under `G.s` by
`c / den` plus `K / den` times the average of `bad`. -/
theorem GCert.period2_density_le_add_bad_periodic (G : GCert) (hV : G.base.validS G.s = true)
    (hS : G.Sound)
    (hkind : G.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true)
    (x : Config) (hx : life^[2] x = x) (hsx : ∀ w, x (w + G.s) = x w) (K : ℝ) (bad : Pt → ℝ)
    (hext : ∀ u : Pt,
      -(K * bad u) ≤ (G.extraVal (winPat G.base.W (fun q => lift x 2 (q + u))) : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ (G.base.c : ℝ) / G.base.den +
        K / G.base.den * ((∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
          bad (v.1 + i, v.2 + j, (t : ℤ))) / (2 * (n : ℝ) ^ 2)) + ε := by
  have hden : (0 : ℝ) < G.base.den := by
    have := hV
    simp only [Cert.validS, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1.1.1
  have hsub : ∀ K ∈ G.base.cons, K.vis.Sublist offsetList := by
    intro K hK
    have := hV
    simp only [Cert.validS, Bool.and_eq_true, List.all_eq_true] at this
    have h := this.1.2 K hK
    simp only [LCon.validS, Bool.and_eq_true] at h
    exact List.isSublist_iff_sublist.mp h.2
  have hstep := fun i j t => lift_step x 2 (by norm_num) hx i j t
  have hper2 : ∀ i j t, lift x 2 (i, j, t + 2) = lift x 2 (i, j, t) := fun i j t => by
    have := lift_periodic x 2 (i, j, t)
    simpa [Prod.mk_add_mk] using this
  have hcons : ∀ u, ∀ K ∈ G.base.cons, K.holdsPt (fun q => lift x 2 (q + u)) = true := by
    intro u K hK
    have hk : K.kind = .life ∨ K.kind = .lifeBack := by
      have := List.all_eq_true.mp hkind K hK
      simpa [Bool.or_eq_true, beq_iff_eq] using this
    rcases hk with hk | hk
    · exact holdsPt_life (lift x 2) hstep K hk (hsub K hK) u
    · exact holdsPt_lifeBack (lift x 2) hstep hper2 K hk (hsub K hK) u
  have hsp : ∀ u, lift x 2 (shiftS G.s u) = lift x 2 u := lift_shift x 2 G.s hsx
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (G.base.K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hb := G.spaceTime_bound hV hS (lift x 2) 2 (lift_periodic x 2) hsp hcons v n
  set B := ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n, bad (v.1 + i, v.2 + j, (t : ℤ))
  have hlive : ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
      (if lift x 2 (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) =
        ∑ t ∈ range 2, (liveCount (life^[t] x) (box v n) : ℝ) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [liveCount_box]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [lift_layer x 2 _ _ t (mem_range.mp ht)]
  have hdrop : ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
      ((if lift x 2 (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) -
        K / G.base.den * bad (v.1 + i, v.2 + j, (t : ℤ))) ≤
      ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
      ((if lift x 2 (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) +
          (G.extraVal (winPat G.base.W (fun q => lift x 2 (q + (v.1 + i, v.2 + j, (t : ℤ))))) : ℝ) /
            G.base.den) := by
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := hext (v.1 + i, v.2 + j, (t : ℤ))
    have : -(K / G.base.den * bad (v.1 + i, v.2 + j, (t : ℤ))) ≤
        (G.extraVal (winPat G.base.W (fun q => lift x 2 (q + (v.1 + i, v.2 + j, (t : ℤ))))) : ℝ) /
          G.base.den := by
      have e : -(K / G.base.den * bad (v.1 + i, v.2 + j, (t : ℤ))) =
          (-(K * bad (v.1 + i, v.2 + j, (t : ℤ)))) / G.base.den := by ring
      rw [e]; exact (div_le_div_iff_of_pos_right hden).2 h
    linarith
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hdrop
  rw [hlive] at hdrop
  have hb2 : ∑ t ∈ range 2, (liveCount (life^[t] x) (box v n) : ℝ) ≤
      (G.base.c : ℝ) / G.base.den * 2 * n ^ 2 + G.base.K * n * 2 + K / G.base.den * B := by
    have := hdrop.trans hb
    push_cast at this
    linarith
  have hK : G.base.K / n ≤ ε := by
    rw [div_le_iff₀ hn']
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 := (div_lt_iff₀ hε).mp hN
    nlinarith [G.base.K_nonneg]
  have hd : phaseAvgDensity x 2 v n ≤ (G.base.c : ℝ) / G.base.den +
      K / G.base.den * (B / (2 * (n : ℝ) ^ 2)) + G.base.K / n := by
    unfold phaseAvgDensity
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hb2
      _ = ((G.base.c : ℝ) / G.base.den + K / G.base.den * (B / (2 * (n : ℝ) ^ 2)) +
            G.base.K / n) * (((2 : ℕ) : ℝ) * (n : ℝ) ^ 2) := by
          push_cast; field_simp; ring
  linarith

/-! ## Glue certificates -/

/-- **Glue certificates.**  Let `G` be a checked generalized certificate with value `1/2` and
`life`/`lifeBack` constraints, valid modulo the period vector `G.s`, whose extra factors are a
constant `2P` and a table `Y` on the window cells `scope`.  Suppose that the cells `isA` and `isB`
of the window represent, modulo `G.s`, the two phase orders of the pair window at the origin
(`glueQA`, `glueQB`), that they sit at the positions `posA`, `posB` of `scope`, and that on every
nonzero path of `Y` the value `2P + Y` is at least `P` times the number of the two codes that are
not allowed.  Then every period-2 oscillator invariant under `G.s` has density at most
`1/2 - (2P / den) · glueFreq`. -/
theorem GCert.glueBound2 (G : GCert) (hV : G.base.validS G.s = true) (hS : G.Sound)
    (hkind : G.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true)
    (hc : (G.base.c : ℝ) / G.base.den = 1 / 2)
    (P : ℕ) (scope : List ℕ) (Y : VTree) (isA isB posA posB : List ℕ)
    (hextra : G.extra = [⟨[], .leaf (2 * (P : ℤ))⟩, ⟨scope, Y⟩])
    (hwf : Y.wf scope.length = true)
    (hposA : posA.map (fun k => scope.getD k 0) = isA)
    (hposB : posB.map (fun k => scope.getD k 0) = isB)
    (hltA : posA.all (· < scope.length) = true)
    (hltB : posB.all (· < scope.length) = true)
    (hA : idxOKS G.s G.base.W id isA glueQA = true)
    (hB : idxOKS G.s G.base.W id isB glueQB = true)
    (hpaths : Y.nzPaths.all (fun π => decide ((P : ℤ) *
      (glueInd (codeAt posA π) + glueInd (codeAt posB π)) ≤ 2 * P + Y.eval π)) = true) :
    GlueBound2 G.s (2 * P / G.base.den) := by
  intro x hx hsx
  have hden : (0 : ℝ) < G.base.den := by
    have := hV
    simp only [Cert.validS, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1.1.1
  -- the codes read through `scope` are the pair windows
  have hcode : ∀ (pos is : List ℕ) (qs : List Pt), pos.map (fun k => scope.getD k 0) = is →
      pos.all (· < scope.length) = true → idxOKS G.s G.base.W id is qs = true →
      ∀ u : Pt, codeAt pos (scope.map (winPat G.base.W (fun q => lift x 2 (q + u)))) =
        qs.map (fun q => lift x 2 (q + u)) := by
    intro pos is qs hpos hlt hok u
    have hz : ∀ q, (fun q => lift x 2 (q + u)) (shiftS G.s q) = (fun q => lift x 2 (q + u)) q := by
      intro q
      have e : shiftS G.s q + u = shiftS G.s (q + u) := by
        obtain ⟨q1, q2, q3⟩ := q
        obtain ⟨u1, u2, u3⟩ := u
        simp only [shiftS, Prod.mk_add_mk]
        ext <;> simp <;> ring
      simp only [e, lift_shift x 2 G.s hsx]
    have h1 := map_of_idxOKS (W := G.base.W) (z := fun q => lift x 2 (q + u)) (f := id) G.s hz
      is qs hok
    simp only [id] at h1
    rw [← h1, ← hpos, List.map_map]
    unfold codeAt
    refine List.map_congr_left (fun k hk => ?_)
    have hk' : k < scope.length := by
      have := List.all_eq_true.mp hlt k hk
      simpa using this
    simp only [Function.comp]
    rw [getD_map_of_lt scope _ k 0 false hk']
    rfl
  have hlen : ∀ (pos is : List ℕ) (qs : List Pt), pos.map (fun k => scope.getD k 0) = is →
      idxOKS G.s G.base.W id is qs = true → qs.length = 18 → ∀ π, (codeAt pos π).length = 18 := by
    intro pos is qs hpos hok hq π
    have := hok
    simp only [idxOKS, Bool.and_eq_true, beq_iff_eq] at this
    simp only [codeAt, List.length_map]
    rw [← hq, ← this.1, ← hpos, List.length_map]
  have hQA : glueQA.length = 18 := by decide
  have hQB : glueQB.length = 18 := by decide
  have hind : ∀ c : List Bool, c.length = 18 →
      (if c ∈ glueAllowed then (0 : ℤ) else 1) ≤ glueInd c := by
    intro c hc
    unfold glueInd
    by_cases h1 : c ∈ glueAllowed
    · simp only [h1, ite_true]; split_ifs <;> norm_num
    · simp only [h1, ite_false]
      by_cases h2 : glueAllowedT.eval c = 0
      · simp [h2]
      · exact absurd (mem_glueAllowed c hc h2) h1
  have hind1 : ∀ c : List Bool, (if c ∈ glueAllowed then (0 : ℤ) else 1) ≤ 1 := by
    intro c; split_ifs <;> norm_num
  have hind0 : ∀ c : List Bool, (0 : ℤ) ≤ (if c ∈ glueAllowed then (0 : ℤ) else 1) := by
    intro c; split_ifs <;> norm_num
  -- the extra factors pay `P` per glue window
  have hextv : ∀ u : Pt,
      (P : ℤ) * ((if glueQA.map (fun q => lift x 2 (q + u)) ∈ glueAllowed then 0 else 1) +
        (if glueQB.map (fun q => lift x 2 (q + u)) ∈ glueAllowed then 0 else 1)) ≤
      G.extraVal (winPat G.base.W (fun q => lift x 2 (q + u))) := by
    intro u
    set b := scope.map (winPat G.base.W (fun q => lift x 2 (q + u))) with hbdef
    have hval : G.extraVal (winPat G.base.W (fun q => lift x 2 (q + u))) = 2 * P + Y.eval b := by
      simp [GCert.extraVal, hextra, Factor.val, VTree.eval, hbdef]
    rw [hval, ← hcode posA isA glueQA hposA hltA hA u, ← hcode posB isB glueQB hposB hltB hB u]
    have hP : (0 : ℤ) ≤ P := by positivity
    have gA1 := hind1 (codeAt posA b)
    have gB1 := hind1 (codeAt posB b)
    have gA0 := hind0 (codeAt posA b)
    have gB0 := hind0 (codeAt posB b)
    by_cases hY : Y.eval b = 0
    · rw [hY]
      nlinarith
    · have hmem : b ∈ Y.nzPaths :=
        VTree.mem_nzPaths Y scope.length b hwf (by simp [hbdef]) hY
      have hp := List.all_eq_true.mp hpaths b hmem
      simp only [decide_eq_true_eq] at hp
      have iA := hind _ (hlen posA isA glueQA hposA hA hQA b)
      have iB := hind _ (hlen posB isB glueQB hposB hB hQB b)
      calc (P : ℤ) * ((if codeAt posA b ∈ glueAllowed then 0 else 1) +
              (if codeAt posB b ∈ glueAllowed then 0 else 1))
          ≤ (P : ℤ) * (glueInd (codeAt posA b) + glueInd (codeAt posB b)) := by
            apply mul_le_mul_of_nonneg_left _ hP; linarith
        _ ≤ 2 * P + Y.eval b := hp
  -- the glue of both phase orders at each point of the space-time box
  let gl : List Bool → ℝ := fun c => if c ∈ glueAllowed then 0 else 1
  let bad : Pt → ℝ := fun u =>
    -(gl (glueQA.map (fun q => lift x 2 (q + u))) + gl (glueQB.map (fun q => lift x 2 (q + u))))
  have hext : ∀ u : Pt, -((P : ℝ) * bad u) ≤
      (G.extraVal (winPat G.base.W (fun q => lift x 2 (q + u))) : ℝ) := by
    intro u
    have h := hextv u
    have e : -((P : ℝ) * bad u) = (((P : ℤ) *
        ((if glueQA.map (fun q => lift x 2 (q + u)) ∈ glueAllowed then 0 else 1) +
          (if glueQB.map (fun q => lift x 2 (q + u)) ∈ glueAllowed then 0 else 1)) : ℤ) : ℝ) := by
      simp only [bad, gl]
      push_cast
      split_ifs <;> ring
    rw [e]
    exact_mod_cast h
  have h := G.period2_density_le_add_bad_periodic hV hS hkind x hx hsx (P : ℝ) bad hext
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have hbad : ∀ (i j t : ℕ), t < 2 → bad (v.1 + i, v.2 + j, (t : ℤ)) =
      -(gl (pairWin x (v.1 + i, v.2 + j) (1 - t)) + gl (pairWin x (v.1 + i, v.2 + j) t)) := by
    intro i j t ht
    simp only [bad]
    rw [glueQA_map x _ _ t ht, glueQB_map]
  have hB : (∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n, bad (v.1 + i, v.2 + j, (t : ℤ))) =
      -2 * ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
        (if pairWin x (v.1 + i, v.2 + j) t ∈ glueAllowed then (0 : ℝ) else 1) := by
    rw [Finset.sum_congr rfl (fun t ht => Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => hbad i j t (mem_range.mp ht))))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      gl, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    ring
  have := hN n hn v
  rw [hc, hB] at this
  have e : (P : ℝ) / G.base.den * ((-2 * (∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
      (if pairWin x (v.1 + i, v.2 + j) t ∈ glueAllowed then (0 : ℝ) else 1))) / (2 * (n : ℝ) ^ 2)) =
      -(2 * P / G.base.den * glueFreq x v n) := by
    unfold glueFreq; ring
  rw [e] at this
  linarith

/-- A glue bound for the translation `s` gives the same bound for `-s`. -/
theorem GlueBound2.neg {s : ℤ × ℤ} {κ : ℝ} (h : GlueBound2 s κ) : GlueBound2 (-s) κ := by
  intro x hx hsx
  refine h x hx fun w => ?_
  have := hsx (w + s)
  rw [add_neg_cancel_right] at this
  exact this.symm
