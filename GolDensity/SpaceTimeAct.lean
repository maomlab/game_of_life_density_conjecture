import GolDensity.SpaceTime

/-!
# Space-time certificates with extra objective factors: density plus activity

`SCertX` is `SCert` (`GolDensity/SpaceTime.lean`) with extra objective factors, as `GCert` has in
`GolDensity/General.lean`.  With one extra factor `κ [P(0) ≠ P(0 + e₃)]` a checked certificate
bounds `density + (κ / den) * activity` (`SCertX.oscillator_density_add_activity_le`).  For
`κ < 0` this is a bound of the form of `oscillator_density_le_half_add_activity`; for `κ > 0`
it says that changing state *costs* density.
-/

open Finset

structure SCertX where
  base : Cert
  /-- space-time period vector -/
  S : Pt
  /-- extra objective factors (tables on window cells) -/
  extra : List Factor
  /-- penalty factors, one `Step` (with no kids) per constraint -/
  pen : List Step
  deriving Repr

def SCertX.extraVal (G : SCertX) (b : ℕ → Bool) : ℤ := (G.extra.map (fun F => F.val b)).sum

/-- Point-level soundness, for space-time configurations periodic under `S`. -/
def SCertX.Sound (G : SCertX) : Prop :=
  ∀ z : Pt → Bool, (∀ q, z (q + G.S) = z q) → (∀ K ∈ G.base.cons, K.holdsPt z = true) →
    (G.base.den : ℤ) * (bit (z 0) : ℤ) + G.extraVal (winPat G.base.W z) +
      (G.base.terms.map (fun T => T.deltaPt z)).sum ≤ G.base.c

def SCertX.factors (G : SCertX) : List (List ℕ × VTree) :=
  (G.base.initFactors ++ G.extra ++ G.pen.map Step.out).map (fun F => (F.scope, F.tbl))

def SCertX.checkStatic (G : SCertX) : Bool :=
  G.base.validT G.S && G.pen.all (fun st => st.kids.isEmpty && st.check G.base) &&
  G.factors.all (fun p => sortedLt p.1 && p.1.all (fun i => decide (i < G.base.W.length)))

def SCertX.mfactors (G : SCertX) : List (List ℕ × MTree) :=
  G.factors.map (fun p => (p.1, p.2.annotate))

theorem SCertX.mfactors_erase (G : SCertX) : G.mfactors.map eraseF = G.factors := by
  unfold SCertX.mfactors
  rw [List.map_map]
  conv_rhs => rw [← List.map_id G.factors]
  exact List.map_congr_left (fun p _ => by simp [eraseF, VTree.erase_annotate])

theorem SCertX.mfactors_ok (G : SCertX) : ∀ p ∈ G.mfactors, p.2.ok = true := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact VTree.ok_annotate _

/-- **Soundness of a branch-and-bound check of a space-time certificate with extra factors.** -/
theorem SCertX.sound (G : SCertX) (h1 : G.checkStatic = true)
    (h2 : bdfs G.base.c G.base.W.length 0 G.mfactors = true) : G.Sound := by
  intro z hz hcons
  have h1' := h1
  simp only [SCertX.checkStatic, Bool.and_eq_true, List.all_eq_true] at h1'
  obtain ⟨⟨hV, hpen⟩, hscope⟩ := h1'
  have hV' := hV
  simp only [Cert.validT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hV'
  obtain ⟨⟨⟨_, horig⟩, hconsV⟩, hterms⟩ := hV'
  set b := winPat G.base.W z with hb
  have hidx : ∀ K ∈ G.base.cons, K.holdsIdx b = true := fun K hK =>
    (LCon.holdsIdx_eqT G.S (hconsV K hK) z hz).trans (hcons K hK)
  have hinv : DInv 0 G.base.W.length (G.mfactors.map eraseF) := by
    rw [G.mfactors_erase]
    intro p hp
    have := hscope p hp
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, fun i hi => ⟨Nat.zero_le _, by simpa using this.2 i hi⟩⟩
  have hsum := bdfs_sound _ _ _ _ hinv G.mfactors_ok h2 b
  rw [G.mfactors_erase] at hsum
  simp only [SCertX.factors, List.map_map, List.map_append, List.sum_append] at hsum
  have hpen0 : 0 ≤ ((G.pen.map Step.out).map (fun F => F.val b)).sum := by
    apply List.sum_nonneg
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨st, hst, rfl⟩ := hx
    obtain ⟨hk, hc⟩ := hpen st hst
    have := Step.check_sound hc b hidx
    rw [List.isEmpty_iff.mp hk] at this
    simpa using this
  have hinit := initFactors_sum G.base b
  have e1 : (G.base.initFactors.map (fun F => F.val b)) =
      G.base.initFactors.map ((fun p => p.2.eval (p.1.map b)) ∘ fun F => (F.scope, F.tbl)) := rfl
  have e2 : (G.extra.map (fun F => F.val b)) =
      G.extra.map ((fun p => p.2.eval (p.1.map b)) ∘ fun F => (F.scope, F.tbl)) := rfl
  have e3 : ((G.pen.map Step.out).map (fun F => F.val b)) =
      (G.pen.map Step.out).map ((fun p => p.2.eval (p.1.map b)) ∘ fun F => (F.scope, F.tbl)) := rfl
  rw [e1] at hinit
  rw [e3, List.map_map] at hpen0
  have hextra : G.extraVal b = (G.extra.map ((fun p => p.2.eval (p.1.map b)) ∘
      fun F => (F.scope, F.tbl))).sum := by rw [SCertX.extraVal, e2]
  have horig' : b G.base.iorig = z 0 := getD_map_of_getElem? horig
  have hdelta : G.base.terms.map (fun T => T.deltaIdx b) =
      G.base.terms.map (fun T => T.deltaPt z) :=
    List.map_congr_left (fun T hT => Term.deltaIdx_eqT G.S (hterms T hT) z hz)
  rw [horig', hdelta] at hinit
  simp only [Function.comp_def] at hsum hpen0 hinit hextra
  rw [hextra]
  linarith

/-! ## Space-time bound with extra terms -/

theorem SCertX.spaceTime_bound (G : SCertX) (hV : G.base.validT G.S = true) (hS : G.Sound)
    (y : Pt → Bool) (p : ℕ)
    (hper : ∀ u, y (u + (0, 0, (p : ℤ))) = y u)
    (hsp : ∀ u, y (u + G.S) = y u)
    (hcons : ∀ u, ∀ K ∈ G.base.cons, K.holdsPt (fun q => y (q + u)) = true)
    (v : ℤ × ℤ) (n : ℕ) :
    ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
        ((if y (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) +
          (G.extraVal (winPat G.base.W (fun q => y (q + (v.1 + i, v.2 + j, (t : ℤ))))) : ℝ) /
            G.base.den)
      ≤ (G.base.c : ℝ) / G.base.den * p * n ^ 2 + G.base.K * n * p := by
  have hden : (0 : ℝ) < G.base.den := by
    have := hV
    simp only [Cert.validT, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1.1.1
  set L := G.base.terms
  let Gk : Fin L.length → Pt → ℝ := fun k u =>
    (L[k.1].tbl.eval (L[k.1].pts.map (fun q => y (q + u))) : ℝ) / G.base.den
  let M : Fin L.length → ℝ := fun k => (L[k.1].tbl.bound : ℝ) / G.base.den
  have hM : ∀ k ∈ (univ : Finset (Fin L.length)), ∀ u, |Gk k u| ≤ M k := by
    intro k _ u
    simp only [Gk, M, abs_div, abs_of_pos hden]
    gcongr
    exact_mod_cast VTree.abs_eval_le _ _
  have hperG : ∀ k ∈ (univ : Finset (Fin L.length)), ∀ i j t,
      Gk k (i, j, t + p) = Gk k (i, j, t) := by
    intro k _ i j t
    simp only [Gk]
    congr 3
    refine List.map_congr_left (fun q _ => ?_)
    rw [← hper (q + (i, j, t))]
    congr 1
    obtain ⟨a, b, c⟩ := q
    simp only [Prod.mk_add_mk]
    ring_nf
  have hloc : ∀ u, ((if y u then (1 : ℝ) else 0) +
      (G.extraVal (winPat G.base.W (fun q => y (q + u))) : ℝ) / G.base.den) +
      ∑ k ∈ (univ : Finset (Fin L.length)), (Gk k (u + L[k.1].d) - Gk k u) ≤
        (G.base.c : ℝ) / G.base.den := by
    intro u
    have hzper : ∀ q, (fun q => y (q + u)) (q + G.S) = (fun q => y (q + u)) q := by
      intro q
      simp only
      rw [← hsp (q + u)]
      congr 1
      abel
    have h := hS (fun q => y (q + u)) hzper (hcons u)
    simp only [zero_add] at h
    have hsum : ∑ k ∈ (univ : Finset (Fin L.length)), (Gk k (u + L[k.1].d) - Gk k u) =
        ((L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum : ℝ) / G.base.den := by
      rw [← Fin.sum_univ_fun_getElem L, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hf : (fun q => y (q + (u + L[k.1].d))) =
          (fun q => (fun q => y (q + u)) (q + L[k.1].d)) := by
        funext q; congr 1; abel
      simp only [Gk, Term.deltaPt, Int.cast_sub, sub_div, hf]
    rw [hsum]
    have h' : ((G.base.den : ℤ) * (bit (y u) : ℤ) +
        G.extraVal (winPat G.base.W (fun q => y (q + u))) +
        (L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum : ℝ) ≤ (G.base.c : ℝ) := by
      exact_mod_cast h
    have hb : (if y u then (1 : ℝ) else 0) = (bit (y u) : ℝ) := by
      cases y u <;> simp [bit]
    rw [hb]
    rw [show ((bit (y u) : ℝ) + (G.extraVal (winPat G.base.W (fun q => y (q + u))) : ℝ) /
        G.base.den) + ((L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum : ℝ) / G.base.den =
        ((G.base.den : ℝ) * (bit (y u) : ℝ) +
          (G.extraVal (winPat G.base.W (fun q => y (q + u))) : ℝ) +
          ((L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum : ℝ)) / G.base.den by
      field_simp]
    rw [div_le_div_iff_of_pos_right hden]
    push_cast at h'
    simp only [List.map_map, Function.comp_def] at h' ⊢
    linarith
  have := abstract_sound (univ : Finset (Fin L.length)) (fun k => L[k.1].d) Gk M hM p hperG
    (fun u => (if y u then (1 : ℝ) else 0) +
      (G.extraVal (winPat G.base.W (fun q => y (q + u))) : ℝ) / G.base.den)
    ((G.base.c : ℝ) / G.base.den) hloc v n
  convert this using 2
  unfold Cert.K
  rw [← Fin.sum_univ_fun_getElem L]

/-! ## Density plus activity -/

/-- The table `κ [b₀ ≠ b₁]` on two cells. -/
def flipTreeZ (κ : ℤ) : VTree :=
  .node (.node (.leaf 0) (.leaf κ)) (.node (.leaf κ) (.leaf 0))

theorem flipTreeZ_eval (κ : ℤ) (b0 b1 : Bool) :
    (flipTreeZ κ).eval [b0, b1] = if b0 ≠ b1 then κ else 0 := by
  cases b0 <;> cases b1 <;> simp [flipTreeZ, VTree.eval]

/-- Over one period, the flips between consecutive layers of the lift are the flips of the
orbit. -/
theorem flips_lift (x : Config) (p : ℕ) (hp : 0 < p) (hx : life^[p] x = x) (w : ℤ × ℤ) :
    ∑ t ∈ range p, (if lift x p (w.1, w.2, (t : ℤ)) ≠ lift x p (w.1, w.2, (t : ℤ) + 1)
        then (1 : ℝ) else 0) =
      ∑ t ∈ range p, (if (life^[t] x) w ≠ (life^[t + 1] x) w then (1 : ℝ) else 0) := by
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have ht' := Finset.mem_range.mp ht
  have h0 : lift x p (w.1, w.2, (t : ℤ)) = (life^[t] x) w := lift_layer x p _ _ t ht'
  have h1 : lift x p (w.1, w.2, (t : ℤ) + 1) = (life^[t + 1] x) w := by
    by_cases hlt : t + 1 < p
    · have := lift_layer x p w.1 w.2 (t + 1) hlt
      exact_mod_cast this
    · have htp : t + 1 = p := by omega
      have e : ((t : ℤ) + 1) = 0 + (p : ℤ) := by rw [← htp]; push_cast; ring
      have hper := lift_periodic x p (w.1, w.2, 0)
      simp only [Prod.mk_add_mk, add_zero, zero_add] at hper
      rw [e, zero_add, hper, htp, hx]
      exact lift_layer x p w.1 w.2 0 hp
  rw [h0, h1]

/-- **Density plus activity.**  Let `G` be a checked space-time certificate with `life`
constraints and one extra factor `κ [P(0) ≠ P(0 + e₃)]`.  If `x` is an oscillator of period `p`
with the space-time period vector `G.S = (s, k)`, then
`density + (κ / den) * activity ≤ c / den` (up to `ε`). -/
theorem SCertX.oscillator_density_add_activity_le (G : SCertX) (hV : G.base.validT G.S = true)
    (hS : G.Sound) (κ : ℤ) (i0 i1 : ℕ)
    (hext : G.extra = [⟨[i0, i1], flipTreeZ κ⟩])
    (hi0 : G.base.W[i0]? = some 0) (hi1 : G.base.W[i1]? = some (0, 0, 1))
    (hlife : G.base.cons.all (fun K => K.kind == .life) = true)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (s : ℤ × ℤ) (k : ℕ)
    (hGS : G.S = (s.1, s.2, (k : ℤ))) (hsx : ∀ w, (life^[k] x) (w + s) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n + (κ : ℝ) / G.base.den * phaseAvgActivity x p v n ≤
        (G.base.c : ℝ) / G.base.den + ε := by
  have hden : (0 : ℝ) < G.base.den := by
    have := hV
    simp only [Cert.validT, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1.1.1
  have hsub : ∀ K ∈ G.base.cons, K.vis.Sublist offsetList := by
    intro K hK
    have := hV
    simp only [Cert.validT, Bool.and_eq_true, List.all_eq_true] at this
    have h := this.1.2 K hK
    simp only [LCon.validT, Bool.and_eq_true] at h
    exact List.isSublist_iff_sublist.mp h.2
  have hcons : ∀ u, ∀ K ∈ G.base.cons, K.holdsPt (fun q => lift x p (q + u)) = true := by
    intro u K hK
    have hk : K.kind = .life := by simpa using List.all_eq_true.mp hlife K hK
    exact holdsPt_life (lift x p) (fun i j t => lift_step x p hp hx i j t) K hk (hsub K hK) u
  have hsp : ∀ u, lift x p (u + G.S) = lift x p u := by
    intro u
    rw [hGS]
    exact lift_stPeriod x p hp hx s k hsx u
  have hextra : ∀ u : Pt, (G.extraVal (winPat G.base.W (fun q => lift x p (q + u))) : ℝ) =
      (κ : ℝ) * (if lift x p u ≠ lift x p (u + (0, 0, 1)) then 1 else 0) := by
    intro u
    simp only [SCertX.extraVal, hext, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Factor.val]
    have h0 : winPat G.base.W (fun q => lift x p (q + u)) i0 = lift x p u := by
      rw [winPat, getD_map_of_getElem? hi0, zero_add]
    have h1 : winPat G.base.W (fun q => lift x p (q + u)) i1 = lift x p (u + (0, 0, 1)) := by
      rw [winPat, getD_map_of_getElem? hi1, add_comm]
    simp only [h0, h1, flipTreeZ_eval]
    split_ifs <;> simp
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (G.base.K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hb := G.spaceTime_bound hV hS (lift x p) p (lift_periodic x p) hsp hcons v n
  simp only [Finset.sum_add_distrib, hextra] at hb
  have hlive : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
      (if lift x p (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) =
        ∑ t ∈ range p, (liveCount (life^[t] x) (box v n) : ℝ) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [liveCount_box]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [lift_layer x p _ _ t (mem_range.mp ht)]
  have hflip : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
      (if lift x p (v.1 + i, v.2 + j, (t : ℤ)) ≠ lift x p ((v.1 + i, v.2 + j, (t : ℤ)) + (0, 0, 1))
        then (1 : ℝ) else 0) =
        ∑ t ∈ range p, (flips (life^[t] x) (life^[t + 1] x) (box v n) : ℝ) := by
    have e : ∀ (i j : ℕ) (t : ℕ), ((v.1 + i, v.2 + j, (t : ℤ)) + (0, 0, 1) : Pt) =
        (v.1 + i, v.2 + j, (t : ℤ) + 1) := by
      intro i j t; simp only [Prod.mk_add_mk, add_zero]
    simp only [e]
    calc _ = ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range p,
          (if lift x p (v.1 + i, v.2 + j, (t : ℤ)) ≠ lift x p (v.1 + i, v.2 + j, (t : ℤ) + 1)
            then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range p,
          (if (life^[t] x) (v.1 + i, v.2 + j) ≠ (life^[t + 1] x) (v.1 + i, v.2 + j)
            then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
            (fun j _ => flips_lift x p hp hx (v.1 + i, v.2 + j)))
      _ = ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
          (if (life^[t] x) (v.1 + i, v.2 + j) ≠ (life^[t + 1] x) (v.1 + i, v.2 + j)
            then (1 : ℝ) else 0) := by
          rw [show (∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range p,
              (if (life^[t] x) (v.1 + i, v.2 + j) ≠ (life^[t + 1] x) (v.1 + i, v.2 + j)
                then (1 : ℝ) else 0)) = ∑ i ∈ range n, ∑ t ∈ range p, ∑ j ∈ range n,
              (if (life^[t] x) (v.1 + i, v.2 + j) ≠ (life^[t + 1] x) (v.1 + i, v.2 + j)
                then (1 : ℝ) else 0) from Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
          exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun t _ => by
          rw [flips, card_filter_box])
  rw [hlive] at hb
  have hb2 : ∑ t ∈ range p, (liveCount (life^[t] x) (box v n) : ℝ) +
      (κ : ℝ) / G.base.den * ∑ t ∈ range p, (flips (life^[t] x) (life^[t + 1] x) (box v n) : ℝ) ≤
      (G.base.c : ℝ) / G.base.den * p * n ^ 2 + G.base.K * n * p := by
    have hpos : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
        (κ : ℝ) * (if lift x p (v.1 + i, v.2 + j, (t : ℤ)) ≠
          lift x p ((v.1 + i, v.2 + j, (t : ℤ)) + (0, 0, 1)) then 1 else 0) / G.base.den =
        (κ : ℝ) / G.base.den *
          ∑ t ∈ range p, (flips (life^[t] x) (life^[t + 1] x) (box v n) : ℝ) := by
      rw [← hflip, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hpos] at hb
    linarith
  have hK : G.base.K / n ≤ ε := by
    rw [div_le_iff₀ hn']
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 := (div_lt_iff₀ hε).mp hN
    nlinarith [G.base.K_nonneg]
  have hd : phaseAvgDensity x p v n + (κ : ℝ) / G.base.den * phaseAvgActivity x p v n ≤
      (G.base.c : ℝ) / G.base.den + G.base.K / n := by
    unfold phaseAvgDensity phaseAvgActivity
    have hpn : (0 : ℝ) < (p : ℝ) * (n : ℝ) ^ 2 := by positivity
    have e : (∑ t ∈ range p, (liveCount (life^[t] x) (box v n) : ℝ)) / ((p : ℝ) * (n : ℝ) ^ 2) +
        (κ : ℝ) / G.base.den *
          ((∑ t ∈ range p, (flips (life^[t] x) (life^[t + 1] x) (box v n) : ℝ)) /
            ((p : ℝ) * (n : ℝ) ^ 2)) =
        (∑ t ∈ range p, (liveCount (life^[t] x) (box v n) : ℝ) +
          (κ : ℝ) / G.base.den *
            ∑ t ∈ range p, (flips (life^[t] x) (life^[t + 1] x) (box v n) : ℝ)) /
          ((p : ℝ) * (n : ℝ) ^ 2) := by ring
    rw [e, div_le_iff₀ hpn]
    calc _ ≤ _ := hb2
      _ = ((G.base.c : ℝ) / G.base.den + G.base.K / n) * (p * n ^ 2) := by field_simp
  linarith
