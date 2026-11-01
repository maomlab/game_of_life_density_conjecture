import GolDensity.PerPhase
import GolDensity.DFS
import GolDensity.Certs.CertM5Data
import GolDensity.Certs.CertM5Dfs0
import GolDensity.Certs.CertM5Dfs1
import GolDensity.Certs.CertM5Dfs2
import GolDensity.Certs.CertM5Dfs3

/-!
# Towards M5: each phase of a period-2 oscillator has density at most `0.5358`

Elkies asked whether each phase of a period-2 oscillator has density at most `1/2`.  We prove
the weaker bound `2679/5000 = 0.5358`.  The certificate lives on the 3×3 *pair window*
(generations `x` and `life x` on a 3×3 block, 18 cells).  It uses B3/S23 constraints in both
directions (`life` from `x` to `life x`, `lifeBack` from `life x` back to `x = life (life x)`,
with partially visible neighbourhoods), and purely spatial telescoping terms.  The LP optimum
for this window is `0.53579981…` (`search/m5_cert.py`); the 4×3 pair window gives `8/15`, so
small windows cannot reach `1/2`.
-/

set_option maxRecDepth 100000

theorem certM5_static : certM5.checkStatic = true := by decide +kernel

theorem certM5_dfs : dfs certM5.base.c certM5.base.W.length 0 certM5.factors = true := by
  show dfs certM5.base.c (12 + 6) 0 certM5.factors = true
  refine dfs_of_prefixes _ 12 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certM5_p0, certM5_p1, certM5_p2, certM5_p3, certM5_p4, certM5_p5, certM5_p6, certM5_p7, certM5_p8, certM5_p9, certM5_p10, certM5_p11, certM5_p12, certM5_p13, certM5_p14, certM5_p15, certM5_p16, certM5_p17, certM5_p18, certM5_p19, certM5_p20, certM5_p21, certM5_p22, certM5_p23, certM5_p24, certM5_p25, certM5_p26, certM5_p27, certM5_p28, certM5_p29, certM5_p30, certM5_p31, certM5_p32, certM5_p33, certM5_p34, certM5_p35, certM5_p36, certM5_p37, certM5_p38, certM5_p39, certM5_p40, certM5_p41, certM5_p42, certM5_p43, certM5_p44, certM5_p45, certM5_p46, certM5_p47, certM5_p48, certM5_p49, certM5_p50, certM5_p51, certM5_p52, certM5_p53, certM5_p54, certM5_p55, certM5_p56, certM5_p57, certM5_p58, certM5_p59, certM5_p60, certM5_p61, certM5_p62, certM5_p63]

theorem certM5_check : certM5.check = true := certM5.check_of certM5_static certM5_dfs

theorem certM5_kinds :
    certM5.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true := by
  decide +kernel

theorem certM5_spatial : certM5.base.terms.all (fun T => T.d.2.2 == 0) = true := by
  decide +kernel

/-- **Each phase of a period-2 oscillator has density at most `2679/5000 = 0.5358`.**
(Applied to `x`; the other phase `life x` is again an oscillator of period 2.) -/
theorem period2_phase_density_le (x : Config) (hx : life (life x) = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ 2679 / 5000 + ε := by
  have h := Cert.phase_density_le_p2 certM5.base (certM5.valid certM5_check)
    (certM5.sound certM5_check) certM5_kinds certM5_spatial x hx
  have hc : (certM5.base.c : ℝ) / certM5.base.den = 2679 / 5000 := by
    norm_num [certM5, certM5Base]
  simpa only [hc] using h

/-- Both phases of a period-2 oscillator. -/
theorem period2_both_phases_le (x : Config) (hx : life^[2] x = x) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ 2679 / 5000 + ε ∧
      (liveCount (life x) (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ 2679 / 5000 + ε := by
  have hx' : life (life x) = x := by simpa using hx
  have hy : life (life (life x)) = life x := by rw [hx']
  obtain ⟨N1, h1⟩ := period2_phase_density_le x hx' ε hε
  obtain ⟨N2, h2⟩ := period2_phase_density_le (life x) hy ε hε
  exact ⟨max N1 N2, fun n hn v =>
    ⟨h1 n (le_of_max_le_left hn) v, h2 n (le_of_max_le_right hn) v⟩⟩
