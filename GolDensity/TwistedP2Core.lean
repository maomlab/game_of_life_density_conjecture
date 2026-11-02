import GolDensity.Period2Forbid
import GolDensity.Symmetry

/-!
# Period-2 oscillators invariant under a translation

`GCert.oscillator_density_le_periodic` (`GolDensity/General.lean`) bounds oscillators of every
period that are invariant under a translation, using `life` constraints only.  For period 2 the
window can also carry `lifeBack` constraints (the generation below is the successor of the
current one), as in `GCert.period2_density_le_of_extra` (`GolDensity/Period2Forbid.lean`).  This
file combines the two: a checked `GCert` with `life` and `lifeBack` constraints, valid modulo the
period vector `G.s`, bounds the density of period-2 oscillators invariant under `G.s`.  The
certificates for the twisted vectors `(±4, ±1)`, `(±1, ±4)`, `(±5, ±1)` and `(±1, ±5)` are in
`GolDensity/TwistedP2.lean`.
-/

open Finset

/-- **Period-2 oscillators with a period vector.**  If `x` is an oscillator of period dividing `2`
that is invariant under the translation by `G.s`, and `G` is a checked generalized certificate
with `life` and `lifeBack` constraints and no extra terms, then the phase-averaged density of `x`
is at most `c/den` (up to `ε`). -/
theorem GCert.period2_density_le_periodic (G : GCert) (hV : G.base.validS G.s = true)
    (hS : G.Sound) (hextra : G.extra = [])
    (hkind : G.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true)
    (x : Config) (hx : life^[2] x = x) (hsx : ∀ w, x (w + G.s) = x w) :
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
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (G.base.K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hb := G.spaceTime_bound hV hS (lift x 2) 2 (lift_periodic x 2) (lift_shift x 2 G.s hsx)
    hcons v n
  simp only [GCert.extraVal, hextra, List.map_nil, List.sum_nil, Int.cast_zero, zero_div,
    add_zero] at hb
  have hlive : ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
      (if lift x 2 (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) =
        ∑ t ∈ range 2, (liveCount (life^[t] x) (box v n) : ℝ) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [liveCount_box]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [lift_layer x 2 _ _ t (mem_range.mp ht)]
  rw [hlive] at hb
  have hK : G.base.K / n ≤ ε := by
    rw [div_le_iff₀ hn']
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 := (div_lt_iff₀ hε).mp hN
    nlinarith [G.base.K_nonneg]
  have hd : phaseAvgDensity x 2 v n ≤ (G.base.c : ℝ) / G.base.den + G.base.K / n := by
    unfold phaseAvgDensity
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hb
      _ = ((G.base.c : ℝ) / G.base.den + G.base.K / n) * (((2 : ℕ) : ℝ) * (n : ℝ) ^ 2) := by
          push_cast; field_simp
  linarith

/-- Every period-2 oscillator invariant under the translation `s` has density at most `c`. -/
def DensBound2 (s : ℤ × ℤ) (c : ℝ) : Prop :=
  ∀ x : Config, life^[2] x = x → (∀ w, x (w + s) = x w) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ c + ε

theorem DensBound2.neg {s : ℤ × ℤ} {c : ℝ} (h : DensBound2 s c) : DensBound2 (-s) c := by
  intro x hx hsx
  refine h x hx fun w => ?_
  have := hsx (w + s)
  rw [add_neg_cancel_right] at this
  exact this.symm

/-- A bound for the translation `s` gives the same bound for the reflected translation. -/
theorem DensBound2.flipY {s : ℤ × ℤ} {c : ℝ} (h : DensBound2 s c) : DensBound2 (_root_.flipY s) c := by
  intro x hx hsx ε hε
  have hx' : life^[2] (x ∘ _root_.flipY) = x ∘ _root_.flipY := by
    rw [iterate_life_comp _ flipY_add offsetList_flipY, hx]
  obtain ⟨N, hN⟩ := h _ hx' (comp_flipY_shift x s hsx) ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have hv := hN n hn (v.1, -v.2 - n + 1)
  rwa [phaseAvgDensity_comp_flipY] at hv

/-- A bound for the translation `s` gives the same bound for the transposed translation. -/
theorem DensBound2.swapXY {s : ℤ × ℤ} {c : ℝ} (h : DensBound2 s c) : DensBound2 (_root_.swapXY s) c := by
  intro x hx hsx ε hε
  have hx' : life^[2] (x ∘ _root_.swapXY) = x ∘ _root_.swapXY := by
    rw [iterate_life_comp _ swapXY_add offsetList_swapXY, hx]
  obtain ⟨N, hN⟩ := h _ hx' (comp_swapXY_shift x s hsx) ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have hv := hN n hn (v.2, v.1)
  rwa [phaseAvgDensity_comp_swapXY] at hv
