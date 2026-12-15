import GolDensity.StripCheck3
import GolDensity.StripCoupledCert

/-!
# The mask checker for coupled certificates (ROADMAP item 10, C-d; 2026-12-14)

`TabCert2C.vertOK` with the continuation lists compared by bit masks and the edges in natural
numbers, as `TabCert2.fastVertOK2` (GolDensity/StripCheck3.lean) does for `TabCert2.vertOK`.  The only
change is the per-edge constant: the window edge `(a, b, d)` reads `eta - D chi(b) - cpl a b d`
(`xC`), so it is computed per successor letter instead of once per vertex.  `vertOK_of_fast2C` gives
`TabCert2C.vertOK`, so `TabCert2C.edges_of_vert` applies unchanged (`edges_of_fast2C`).
-/

namespace StripRegular

namespace TabCert2C

variable (T : TabCert2C)

/-- The constant of the window edge `(a, b, d)` (in units of `1/D`). -/
def xC (a b d : ℕ) : ℤ := T.eta - (T.D : ℤ) * TabCert.chiN b - T.cpl a b d

/-- The coupled vertex test with masks and edges in natural numbers. -/
def fastVertOK2C (vm : ℕ → ℕ → ℕ) (tm bm : ℕ → ℕ) (K : ℕ) (hN : ℕ → ℕ) (pN : ℕ → ℕ → ℕ)
    (i : ℕ) : Bool :=
  (decide (T.nv ≤ i + 1) || decide (T.key i < T.key (i + 1))) &&
  (Nat.blt (T.kk1 i) K && Nat.blt (T.kk2 i) K && incr ((T.succ i).map Prod.fst) &&
    Nat.beq (lmask ((T.succ i).map Prod.fst)) (Nat.land (Nat.land (vm (T.ka i) (T.kb i)) (tm (T.kk1 i)))
      (bm (T.kk2 i)))) &&
  (T.succ i).all (fun dj => T.toTabCert2.stepN hN pN (T.kb i) (T.kk1 i) (T.kk2 i) (hN i)
      (Int.toNat (-(T.xC (T.ka i) (T.kb i) dj.1))) (Int.toNat (T.xC (T.ka i) (T.kb i) dj.1)) dj) &&
  (!T.kf i || decide (-T.C ≤ T.hv i + T.psi (T.kk2 i) - T.psi (T.kk1 i)))

variable {T}

theorem vertOK_of_fast2C {vm : ℕ → ℕ → ℕ} {tm bm : ℕ → ℕ} {K : ℕ} {hN : ℕ → ℕ} {pN : ℕ → ℕ → ℕ}
    {Bh Bp : ℤ} (hh : ∀ i, T.hv i = (hN i : ℤ) - Bh) (hp : ∀ k g, T.phi k g = (pN k g : ℤ) - Bp)
    (hvl : T.toTabCert2.vlistOK vm = true) (hst : TabCert2.UpTo (T.toTabCert2.stateOK tm bm) K) {i : ℕ}
    (h : T.fastVertOK2C vm tm bm K hN pN i = true) : T.vertOK i = true := by
  simp only [fastVertOK2C, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, ⟨⟨⟨hk, hkk⟩, hinc⟩, hm⟩⟩, h3⟩, h4⟩ := h
  have hl := TabCert2.conts_of_mask hvl (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (hst _ hk) (hst _ hkk) hinc hm
  simp only [vertOK, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨h1, hl⟩, List.all_eq_true.mpr fun dj hdj => ?_⟩, h4⟩
  have hd : dj.1 < 64 := by
    have hm : dj.1 ∈ T.conts (T.ka i) (T.kb i) (T.kk1 i) (T.kk2 i) := hl ▸ List.mem_map_of_mem hdj
    exact (TabCert2.vlist_spec hvl (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))).2.1 _
      (List.mem_filter.mp hm).1
  exact TabCert2.stepOK_of_stepN hh hp hd ((List.all_eq_true.mp h3) dj hdj)

/-- **Soundness of the coupled mask checker with edges in natural numbers.** -/
theorem edges_of_fast2C {vm : ℕ → ℕ → ℕ} {tm bm : ℕ → ℕ} {K : ℕ} {hN : ℕ → ℕ} {pN : ℕ → ℕ → ℕ}
    {Bh Bp : ℤ} (hD : 0 < T.D) (hs : T.checkStart = true) (hf : T.checkFirst = true)
    (hh : ∀ i, T.hv i = (hN i : ℤ) - Bh) (hp : ∀ k g, T.phi k g = (pN k g : ℤ) - Bp)
    (hvl : T.toTabCert2.vlistOK vm = true) (hst : TabCert2.UpTo (T.toTabCert2.stateOK tm bm) K)
    (hv : TabCert2.UpTo (T.fastVertOK2C vm tm bm K hN pN) T.nv) : EdgesW T.cert :=
  T.edges_of_vert hD hs hf fun i hi => vertOK_of_fast2C hh hp hvl hst (hv i hi)

end TabCert2C

end StripRegular
