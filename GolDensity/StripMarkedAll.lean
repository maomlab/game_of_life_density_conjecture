import GolDensity.StripMarkedPack

/-!
# A packed marked certificate over all windows (2026-12-28, ROADMAP L.4)

`density_of_pack` speaks about the oscillators whose windows lie in the set of the certificate.  If the set contains every window that a pair `(y, life y)` can show, as far as nine cells tell
(`fFull`, one test for every two column letters, as for `fPair`), nothing is left to assume: `oscillator_density_of_pack`.
-/

namespace StripRegular

namespace MPack
variable (P : MPack)

/-- The set contains every possible window whose first column letters are the digits of `n` to the base 64. -/
def fFull (n : ℕ) : Bool :=
  (List.range 64).all fun c => !(admOKAll (n / 64) (n % 64) c) || (P.wm (n / 64) (n % 64)).testBit c

theorem win_of_full (h : ∀ n < 4096, P.fFull n = true) (y : Config) (u : ℤ × ℤ) : P.num.Win (W3 y u) = true := by
  have ha : (W3 y u).1 < 64 := (colCode y (u.1 - 1) u.2).isLt
  have hb : (W3 y u).2.1 < 64 := (colCode y u.1 u.2).isLt
  have hc : (W3 y u).2.2 < 64 := (colCode y (u.1 + 1) u.2).isLt
  have hall : admOKAll (W3 y u).1 (W3 y u).2.1 (W3 y u).2.2 = true := allWin_config y u
  have e1 : ((W3 y u).1 * 64 + (W3 y u).2.1) / 64 = (W3 y u).1 := by omega
  have e2 : ((W3 y u).1 * 64 + (W3 y u).2.1) % 64 = (W3 y u).2.1 := by omega
  have := List.all_eq_true.mp (h ((W3 y u).1 * 64 + (W3 y u).2.1) (by omega)) _ (List.mem_range.mpr hc)
  rw [e1, e2, hall] at this
  show (decide _ && decide _ && decide _ && (P.wm _ _).testBit _) = true
  rw [decide_eq_true ha, decide_eq_true hb, decide_eq_true hc]
  simpa using this

/-- **Density of every oscillator, of any period**, from a packed marked certificate over all windows. -/
theorem oscillator_density_of_pack (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hx : ∀ a < 64, P.fNext a = true) (hv : ∀ i < P.nv, P.fVert i = true) (hw : ∀ n < 4096, P.fPair n = true) (hall : ∀ n < 4096, P.fFull n = true)
    (p : ℕ) (hp : 0 < p) (x : Config) (hper : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (P.eta : ℝ) / P.D / 2 + ε :=
  density_of_pack P hK hD hS hst hx hv hw p hp x hper fun t u => P.win_of_full hall (life^[t] x) u

end MPack

end StripRegular
