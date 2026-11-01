import GolDensity.General
import GolDensity.PerPhase
import GolDensity.Certs.CertP2FData
import GolDensity.Certs.CertP2FBnb0
import GolDensity.Certs.CertP2FBnb1

/-!
# Period 2: the obstruction on the `3 × 3` window is two oscillators

The period-2 relaxation on the `3 × 3` pair window has value `16/31`, not `1/2`.  Its optimal
pseudo-measures are assembled mostly from pieces of two small period-2 oscillators of density
`1/2`, on the tori `⟨(5,0),(2,5)⟩` (25 cells) and `⟨(5,0),(2,4)⟩` (20 cells).  If their `328`
mixed `3 × 3` windows are forbidden, the relaxation has value exactly `1/2`
(`search/p2_forbid.py`).  Here this becomes a theorem: **a period-2 oscillator none of whose `3 × 3`
pair windows is one of these patterns has density at most `1/2`**
(`period2_density_le_half_of_avoid`).

The certificate (`search/p2forbid_cert.py`) is a `GCert` on the 18-cell pair window: the exact
rational tables of the restricted relaxation, a time transfer that averages the two phases, and an
extra objective factor that is `-M` on the forbidden patterns and `0` elsewhere.  For an oscillator
that avoids the forbidden patterns the extra factor vanishes at every window position.
-/

open Finset

/-! ## Decision trees with nonzero leaves at full depth -/

/-- The paths to the nonzero leaves of a decision tree. -/
def VTree.nzPaths : VTree → List (List Bool)
  | .leaf v => if v = 0 then [] else [[]]
  | .node f t => f.nzPaths.map (false :: ·) ++ t.nzPaths.map (true :: ·)

/-- Nonzero leaves lie at depth exactly `d`, and no node lies at depth `d` or more. -/
def VTree.wf : VTree → ℕ → Bool
  | .leaf v, d => v == 0 || d == 0
  | .node f t, d => d != 0 && f.wf (d - 1) && t.wf (d - 1)

theorem VTree.mem_nzPaths : ∀ (T : VTree) (d : ℕ) (bits : List Bool), T.wf d = true →
    bits.length = d → T.eval bits ≠ 0 → bits ∈ T.nzPaths
  | .leaf v, d, bits, hw, hl, he => by
    simp only [VTree.eval] at he
    simp only [VTree.wf, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with h | h
    · exact absurd h he
    · subst h
      rw [List.length_eq_zero_iff] at hl
      subst hl
      simp [VTree.nzPaths, he]
  | .node f t, d, bits, hw, hl, he => by
    simp only [VTree.wf, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
    obtain ⟨⟨hd, hf⟩, ht⟩ := hw
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    match bits, hl with
    | b :: bs, hl =>
      simp only [List.length_cons, add_left_inj] at hl
      simp only [Nat.add_sub_cancel] at hf ht
      cases b
      · simp only [VTree.eval, Bool.cond_false] at he
        have := VTree.mem_nzPaths f d' bs hf hl he
        simp [VTree.nzPaths, this]
      · simp only [VTree.eval, Bool.cond_true] at he
        have := VTree.mem_nzPaths t d' bs ht hl he
        simp [VTree.nzPaths, this]

/-- The smallest leaf of a decision tree. -/
def VTree.minLeaf : VTree → ℤ
  | .leaf v => v
  | .node f t => min f.minLeaf t.minLeaf

theorem VTree.minLeaf_le_eval : ∀ (T : VTree) (l : List Bool), T.minLeaf ≤ T.eval l
  | .leaf v, _ => le_refl v
  | .node f t, [] => (min_le_left _ _).trans (VTree.minLeaf_le_eval f [])
  | .node f t, b :: bs => by
    cases b
    · exact (min_le_left _ _).trans (VTree.minLeaf_le_eval f bs)
    · exact (min_le_right _ _).trans (VTree.minLeaf_le_eval t bs)

/-! ## Certificates with extra terms, for period 2 -/

/-- A `GCert` with `life` and `lifeBack` constraints whose extra factors are at least `-K` times a
function `bad` of the window position bounds the density of period-2 oscillators by `c / den` plus
`K / den` times the average of `bad`. -/
theorem GCert.period2_density_le_add_bad (G : GCert) (hV : G.base.validS G.s = true)
    (hS : G.Sound) (hs : G.s = (0, 0))
    (hkind : G.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true)
    (x : Config) (hx : life^[2] x = x) (K : ℝ) (bad : Pt → ℝ)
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
  have hsp : ∀ u, lift x 2 (shiftS G.s u) = lift x 2 u := by
    intro u; rw [hs]; obtain ⟨a, b, c⟩ := u; simp [shiftS, Prod.mk_add_mk]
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

/-! ## Certificates with a nonnegative extra term, for period 2 -/

/-- A `GCert` with `life` and `lifeBack` constraints bounds the density of period-2 oscillators
whose windows all give the extra factors a nonnegative value. -/
theorem GCert.period2_density_le_of_extra (G : GCert) (hV : G.base.validS G.s = true)
    (hS : G.Sound) (hs : G.s = (0, 0))
    (hkind : G.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true)
    (x : Config) (hx : life^[2] x = x)
    (hext : ∀ u : Pt, 0 ≤ G.extraVal (winPat G.base.W (fun q => lift x 2 (q + u)))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ (G.base.c : ℝ) / G.base.den + ε := by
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
  have hsp : ∀ u, lift x 2 (shiftS G.s u) = lift x 2 u := by
    intro u; rw [hs]; obtain ⟨a, b, c⟩ := u; simp [shiftS, Prod.mk_add_mk]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (G.base.K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hb := G.spaceTime_bound hV hS (lift x 2) 2 (lift_periodic x 2) hsp hcons v n
  have hlive : ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
      (if lift x 2 (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) =
        ∑ t ∈ range 2, (liveCount (life^[t] x) (box v n) : ℝ) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [liveCount_box]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [lift_layer x 2 _ _ t (mem_range.mp ht)]
  have hdrop : ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
      (if lift x 2 (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) ≤
      ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
      ((if lift x 2 (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) +
          (G.extraVal (winPat G.base.W (fun q => lift x 2 (q + (v.1 + i, v.2 + j, (t : ℤ))))) : ℝ) /
            G.base.den) := by
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact le_add_of_nonneg_right (div_nonneg (by exact_mod_cast hext _) hden.le)
  rw [hlive] at hdrop
  have hb2 := hdrop.trans hb
  have hK : G.base.K / n ≤ ε := by
    rw [div_le_iff₀ hn']
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 := (div_lt_iff₀ hε).mp hN
    nlinarith [G.base.K_nonneg]
  have hd : phaseAvgDensity x 2 v n ≤ (G.base.c : ℝ) / G.base.den + G.base.K / n := by
    unfold phaseAvgDensity
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hb2
      _ = ((G.base.c : ℝ) / G.base.den + G.base.K / n) * (((2 : ℕ) : ℝ) * (n : ℝ) ^ 2) := by
          push_cast; field_simp
  linarith

/-! ## The certificate -/

set_option maxRecDepth 100000

theorem certP2F_static : certP2F.checkStatic = true := by decide +kernel

theorem certP2F_bnb : bdfs certP2F.base.c certP2F.base.W.length 0 certP2F.mfactors = true := by
  show bdfs certP2F.base.c (12 + 6) 0 certP2F.mfactors = true
  refine bdfs_of_prefixes _ 12 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certP2F_p0, certP2F_p1, certP2F_p2, certP2F_p3, certP2F_p4, certP2F_p5, certP2F_p6, certP2F_p7, certP2F_p8, certP2F_p9, certP2F_p10, certP2F_p11, certP2F_p12, certP2F_p13, certP2F_p14, certP2F_p15, certP2F_p16, certP2F_p17, certP2F_p18, certP2F_p19, certP2F_p20, certP2F_p21, certP2F_p22, certP2F_p23, certP2F_p24, certP2F_p25, certP2F_p26, certP2F_p27, certP2F_p28, certP2F_p29, certP2F_p30, certP2F_p31, certP2F_p32, certP2F_p33, certP2F_p34, certP2F_p35, certP2F_p36, certP2F_p37, certP2F_p38, certP2F_p39, certP2F_p40, certP2F_p41, certP2F_p42, certP2F_p43, certP2F_p44, certP2F_p45, certP2F_p46, certP2F_p47, certP2F_p48, certP2F_p49, certP2F_p50, certP2F_p51, certP2F_p52, certP2F_p53, certP2F_p54, certP2F_p55, certP2F_p56, certP2F_p57, certP2F_p58, certP2F_p59, certP2F_p60, certP2F_p61, certP2F_p62, certP2F_p63]

theorem certP2F_sound : certP2F.Sound := certP2F.sound certP2F_static certP2F_bnb

theorem certP2F_valid : certP2F.base.validS certP2F.s = true := by
  have h := certP2F_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certP2F_kind :
    certP2F.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true := by
  decide +kernel

theorem certP2F_xtree_wf : certP2F_xtree.wf 18 = true := by decide +kernel

theorem certP2F_xtree_paths : ∀ p ∈ certP2F_xtree.nzPaths, p ∈ p2forbidden := by decide +kernel

/-! ## The theorem -/

/-- The pair window of `x` at position `v` and time `t`: the values of the 18 cells of the window of
`certP2F` (a `3 × 3` block in phase `t` and the same block in phase `t + 1`, listed phase by phase,
rows from the bottom, cells from the left), as a list. -/
def p2win (x : Config) (v : ℤ × ℤ) (t : ℕ) : List Bool :=
  certP2F.base.W.map (fun q => lift x 2 (q + (v.1, v.2, (t : ℤ))))

theorem certP2F_extraVal (b : ℕ → Bool) :
    certP2F.extraVal b = certP2F_xtree.eval ((List.range 18).map b) := by
  simp [GCert.extraVal, certP2F, Factor.val, List.range_succ]

theorem winPat_certP2F (z : Pt → Bool) :
    (List.range 18).map (winPat certP2F.base.W z) = certP2F.base.W.map z := by
  simp [winPat, certP2F, certP2FBase, List.range_succ]

theorem lift_two_mod (x : Config) (q : Pt) (a b c : ℤ) :
    lift x 2 (q + (a, b, c)) = lift x 2 (q + (a, b, ((c % 2).toNat : ℤ))) := by
  obtain ⟨q1, q2, q3⟩ := q
  simp only [lift, Prod.mk_add_mk]
  have h : (q3 + c) % ((2 : ℕ) : ℤ) = (q3 + ((c % 2).toNat : ℤ)) % ((2 : ℕ) : ℤ) := by omega
  rw [h]

/-- **Period-2 oscillators that avoid the forbidden windows have density at most `1/2`.**
`p2forbidden` lists the `328` mixed `3 × 3` pair windows of the period-2 oscillators on the tori
`⟨(5,0),(2,5)⟩` and `⟨(5,0),(2,4)⟩` (all orientations, both phase orders). -/
theorem period2_density_le_half_of_avoid (x : Config) (hx : life^[2] x = x)
    (havoid : ∀ (v : ℤ × ℤ) (t : ℕ), p2win x v t ∉ p2forbidden) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + ε := by
  have hext : ∀ u : Pt,
      0 ≤ certP2F.extraVal (winPat certP2F.base.W (fun q => lift x 2 (q + u))) := by
    intro u
    obtain ⟨a, b, c⟩ := u
    rw [certP2F_extraVal, winPat_certP2F]
    have hw : certP2F.base.W.map (fun q => lift x 2 (q + (a, b, c))) =
        p2win x (a, b) (c % 2).toNat := by
      unfold p2win
      exact List.map_congr_left fun q _ => lift_two_mod x q a b c
    rw [hw]
    by_contra hneg
    have hne : certP2F_xtree.eval (p2win x (a, b) (c % 2).toNat) ≠ 0 := by
      intro h0; rw [h0] at hneg; exact hneg le_rfl
    have hlen : (p2win x (a, b) (c % 2).toNat).length = 18 := by
      simp [p2win, certP2F, certP2FBase]
    exact havoid (a, b) _ (certP2F_xtree_paths _
      (VTree.mem_nzPaths _ 18 _ certP2F_xtree_wf hlen hne))
  have h := GCert.period2_density_le_of_extra certP2F certP2F_valid certP2F_sound rfl certP2F_kind
    x hx hext
  have hc : (certP2F.base.c : ℝ) / certP2F.base.den = 1 / 2 := by
    norm_num [certP2F, certP2FBase]
  simpa only [hc] using h

theorem certP2F_xtree_min : certP2F_xtree.minLeaf = -(10 * certP2F.base.den : ℤ) := by
  decide +kernel

/-- The fraction of the pair windows of `x` in the box `box v n`, over both phase orders, that are
forbidden patterns. -/
noncomputable def p2forbFreq (x : Config) (v : ℤ × ℤ) (n : ℕ) : ℝ :=
  (∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
    (if p2win x (v.1 + i, v.2 + j) t ∈ p2forbidden then (1 : ℝ) else 0)) / (2 * (n : ℝ) ^ 2)

/-- **Excess density of a period-2 oscillator needs the forbidden windows**: the density is at
most `1/2` plus `10` times the fraction of its `3 × 3` pair windows that are mixed windows of the
oscillators on the tori `⟨(5,0),(2,5)⟩` and `⟨(5,0),(2,4)⟩`. -/
theorem period2_density_le_half_add_forbidden (x : Config) (hx : life^[2] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + 10 * p2forbFreq x v n + ε := by
  set M : ℝ := 10 * certP2F.base.den
  let bad : Pt → ℝ := fun u =>
    if p2win x (u.1, u.2.1) (u.2.2 % 2).toNat ∈ p2forbidden then 1 else 0
  have hext : ∀ u : Pt, -(M * bad u) ≤
      (certP2F.extraVal (winPat certP2F.base.W (fun q => lift x 2 (q + u))) : ℝ) := by
    intro u
    obtain ⟨a, b, c⟩ := u
    rw [certP2F_extraVal, winPat_certP2F]
    have hw : certP2F.base.W.map (fun q => lift x 2 (q + (a, b, c))) =
        p2win x (a, b) (c % 2).toNat := by
      unfold p2win
      exact List.map_congr_left fun q _ => lift_two_mod x q a b c
    rw [hw]
    simp only [bad]
    split_ifs with hf
    · have h1 := VTree.minLeaf_le_eval certP2F_xtree (p2win x (a, b) (c % 2).toNat)
      rw [certP2F_xtree_min] at h1
      have h2 : (-(10 * certP2F.base.den : ℤ) : ℝ) ≤
          (certP2F_xtree.eval (p2win x (a, b) (c % 2).toNat) : ℝ) := by exact_mod_cast h1
      simp only [M]; push_cast at h2 ⊢; linarith
    · have hlen : (p2win x (a, b) (c % 2).toNat).length = 18 := by
        simp [p2win, certP2F, certP2FBase]
      have h0 : certP2F_xtree.eval (p2win x (a, b) (c % 2).toNat) = 0 := by
        by_contra hne
        exact hf (certP2F_xtree_paths _ (VTree.mem_nzPaths _ 18 _ certP2F_xtree_wf hlen hne))
      rw [h0]; simp
  have h := GCert.period2_density_le_add_bad certP2F certP2F_valid certP2F_sound rfl certP2F_kind
    x hx M bad hext
  have hc : (certP2F.base.c : ℝ) / certP2F.base.den = 1 / 2 := by
    norm_num [certP2F, certP2FBase]
  have hM : M / certP2F.base.den = 10 := by
    simp only [M]; field_simp [show (certP2F.base.den : ℝ) ≠ 0 by norm_num [certP2F, certP2FBase]]
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have hB : (∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n, bad (v.1 + i, v.2 + j, (t : ℤ))) =
      ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
        (if p2win x (v.1 + i, v.2 + j) t ∈ p2forbidden then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    have ht2 : (((t : ℤ) % 2).toNat) = t := by
      have := Finset.mem_range.1 ht; omega
    simp only [bad, ht2]
  have := hN n hn v
  rw [hc, hM, hB] at this
  simpa [p2forbFreq] using this
