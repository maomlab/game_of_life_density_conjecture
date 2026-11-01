import GolDensity.Assembly
import GolDensity.Elim
import GolDensity.Certs.Cert813Data

/-!
# Milestone M3: the 8/13 bound for oscillators

The classical bound (1992): every live cell of generation `t+1` has at most three live
neighbours in generation `t`, hence at least five dead ones; let it send `1/13` to each of them.
A dead cell receives at most `8/13`, a live cell keeps at most `8/13`.  As a certificate this
uses the eight space-time vectors `(-o, +1)`, `o` a Moore offset, on an 18-point window, and is
checked by the kernel with the elimination checker `ECert.check`.
-/

theorem cert813_check : cert813.check = true := by decide +kernel

theorem cert813_life : cert813.base.cons.all (fun K => K.kind == .life) = true := by
  decide +kernel

/-- **Oscillators have average density at most `8/13`.** -/
theorem oscillator_density_le_8_13 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 8 / 13 + ε := by
  have h := Cert.oscillator_density_le cert813.base (cert813.valid cert813_check)
    (cert813.sound cert813_check) cert813_life p hp x hx
  have hc : (cert813.base.c : ℝ) / cert813.base.den = 8 / 13 := by
    norm_num [cert813, cert813Base]
  simpa only [hc] using h
