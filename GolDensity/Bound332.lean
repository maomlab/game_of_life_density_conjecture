import GolDensity.Assembly
import GolDensity.DFS
import GolDensity.Certs.Cert332Data
import GolDensity.Certs.Cert332Dfs0
import GolDensity.Certs.Cert332Dfs1
import GolDensity.Certs.Cert332Dfs2
import GolDensity.Certs.Cert332Dfs3

/-!
# Milestone M3 (improvement): oscillators have average density at most `16/31`

The local LP relaxation on the 3×3×2 space-time window (one exact B3/S23 constraint at the
centre, telescoping terms along `e₁, e₂, e₃` with tables on the 2×3×2, 3×2×2 and 3×3×1
sub-windows) has optimal value `16/31 ≈ 0.516129`.  An exact rational optimal solution (denominator
`31·10⁶`, reconstructed from the tight constraints of an interior-point solution by
`search/exact332.py`, exported by `search/cert332_dfs.py`) gives a certificate with
constant exactly `c = 16/31`.  It is checked by the kernel with the DFS checker `DCert.check`; the
enumeration of all `2^18` patterns is split into 64 prefix lemmas (`Certs/Cert332Dfs*.lean`).
-/

set_option maxRecDepth 100000

theorem cert332_static : cert332.checkStatic = true := by decide +kernel

theorem cert332_dfs : dfs cert332.base.c cert332.base.W.length 0 cert332.factors = true := by
  show dfs cert332.base.c (12 + 6) 0 cert332.factors = true
  refine dfs_of_prefixes _ 12 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [cert332_p0, cert332_p1, cert332_p2, cert332_p3, cert332_p4, cert332_p5, cert332_p6, cert332_p7, cert332_p8, cert332_p9, cert332_p10, cert332_p11, cert332_p12, cert332_p13, cert332_p14, cert332_p15, cert332_p16, cert332_p17, cert332_p18, cert332_p19, cert332_p20, cert332_p21, cert332_p22, cert332_p23, cert332_p24, cert332_p25, cert332_p26, cert332_p27, cert332_p28, cert332_p29, cert332_p30, cert332_p31, cert332_p32, cert332_p33, cert332_p34, cert332_p35, cert332_p36, cert332_p37, cert332_p38, cert332_p39, cert332_p40, cert332_p41, cert332_p42, cert332_p43, cert332_p44, cert332_p45, cert332_p46, cert332_p47, cert332_p48, cert332_p49, cert332_p50, cert332_p51, cert332_p52, cert332_p53, cert332_p54, cert332_p55, cert332_p56, cert332_p57, cert332_p58, cert332_p59, cert332_p60, cert332_p61, cert332_p62, cert332_p63]

theorem cert332_check : cert332.check = true := cert332.check_of cert332_static cert332_dfs

theorem cert332_life : cert332.base.cons.all (fun K => K.kind == .life) = true := by
  decide +kernel

/-- **Oscillators have average density at most `16/31 ≈ 0.516129`.** -/
theorem oscillator_density_le_16_31 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 16 / 31 + ε := by
  have h := Cert.oscillator_density_le cert332.base (cert332.valid cert332_check)
    (cert332.sound cert332_check) cert332_life p hp x hx
  have hc : (cert332.base.c : ℝ) / cert332.base.den = 16 / 31 := by
    norm_num [cert332, cert332Base]
  simpa only [hc] using h
