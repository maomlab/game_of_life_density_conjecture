import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 162..170. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_162_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 162 = true :=
  VSym.of_range' (f := fun i => d.orb i 162) 0 96 (by decide +kernel)
theorem orb_162_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 162 = true :=
  VSym.of_range' (f := fun i => d.orb i 162) 96 192 (by decide +kernel)
theorem orb_162_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 162 = true :=
  VSym.of_range' (f := fun i => d.orb i 162) 192 288 (by decide +kernel)
theorem orb_162_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 162 = true :=
  VSym.of_range' (f := fun i => d.orb i 162) 288 384 (by decide +kernel)
theorem orb_162_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 162 = true :=
  VSym.of_range' (f := fun i => d.orb i 162) 384 480 (by decide +kernel)
theorem orb_162_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 162 = true :=
  VSym.of_range' (f := fun i => d.orb i 162) 480 576 (by decide +kernel)
theorem orb_162_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 162 = true :=
  VSym.of_range' (f := fun i => d.orb i 162) 576 672 (by decide +kernel)
theorem orb_162_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 162 = true :=
  VSym.of_range' (f := fun i => d.orb i 162) 672 687 (by decide +kernel)
theorem orb_163_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 163 = true :=
  VSym.of_range' (f := fun i => d.orb i 163) 0 96 (by decide +kernel)
theorem orb_163_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 163 = true :=
  VSym.of_range' (f := fun i => d.orb i 163) 96 192 (by decide +kernel)
theorem orb_163_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 163 = true :=
  VSym.of_range' (f := fun i => d.orb i 163) 192 288 (by decide +kernel)
theorem orb_163_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 163 = true :=
  VSym.of_range' (f := fun i => d.orb i 163) 288 384 (by decide +kernel)
theorem orb_163_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 163 = true :=
  VSym.of_range' (f := fun i => d.orb i 163) 384 480 (by decide +kernel)
theorem orb_163_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 163 = true :=
  VSym.of_range' (f := fun i => d.orb i 163) 480 576 (by decide +kernel)
theorem orb_163_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 163 = true :=
  VSym.of_range' (f := fun i => d.orb i 163) 576 672 (by decide +kernel)
theorem orb_163_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 163 = true :=
  VSym.of_range' (f := fun i => d.orb i 163) 672 687 (by decide +kernel)
theorem orb_164_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 164 = true :=
  VSym.of_range' (f := fun i => d.orb i 164) 0 96 (by decide +kernel)
theorem orb_164_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 164 = true :=
  VSym.of_range' (f := fun i => d.orb i 164) 96 192 (by decide +kernel)
theorem orb_164_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 164 = true :=
  VSym.of_range' (f := fun i => d.orb i 164) 192 288 (by decide +kernel)
theorem orb_164_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 164 = true :=
  VSym.of_range' (f := fun i => d.orb i 164) 288 384 (by decide +kernel)
theorem orb_164_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 164 = true :=
  VSym.of_range' (f := fun i => d.orb i 164) 384 480 (by decide +kernel)
theorem orb_164_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 164 = true :=
  VSym.of_range' (f := fun i => d.orb i 164) 480 576 (by decide +kernel)
theorem orb_164_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 164 = true :=
  VSym.of_range' (f := fun i => d.orb i 164) 576 672 (by decide +kernel)
theorem orb_164_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 164 = true :=
  VSym.of_range' (f := fun i => d.orb i 164) 672 687 (by decide +kernel)
theorem orb_165_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 165 = true :=
  VSym.of_range' (f := fun i => d.orb i 165) 0 96 (by decide +kernel)
theorem orb_165_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 165 = true :=
  VSym.of_range' (f := fun i => d.orb i 165) 96 192 (by decide +kernel)
theorem orb_165_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 165 = true :=
  VSym.of_range' (f := fun i => d.orb i 165) 192 288 (by decide +kernel)
theorem orb_165_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 165 = true :=
  VSym.of_range' (f := fun i => d.orb i 165) 288 384 (by decide +kernel)
theorem orb_165_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 165 = true :=
  VSym.of_range' (f := fun i => d.orb i 165) 384 480 (by decide +kernel)
theorem orb_165_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 165 = true :=
  VSym.of_range' (f := fun i => d.orb i 165) 480 576 (by decide +kernel)
theorem orb_165_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 165 = true :=
  VSym.of_range' (f := fun i => d.orb i 165) 576 672 (by decide +kernel)
theorem orb_165_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 165 = true :=
  VSym.of_range' (f := fun i => d.orb i 165) 672 687 (by decide +kernel)
theorem orb_166_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 166 = true :=
  VSym.of_range' (f := fun i => d.orb i 166) 0 96 (by decide +kernel)
theorem orb_166_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 166 = true :=
  VSym.of_range' (f := fun i => d.orb i 166) 96 192 (by decide +kernel)
theorem orb_166_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 166 = true :=
  VSym.of_range' (f := fun i => d.orb i 166) 192 288 (by decide +kernel)
theorem orb_166_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 166 = true :=
  VSym.of_range' (f := fun i => d.orb i 166) 288 384 (by decide +kernel)
theorem orb_166_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 166 = true :=
  VSym.of_range' (f := fun i => d.orb i 166) 384 480 (by decide +kernel)
theorem orb_166_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 166 = true :=
  VSym.of_range' (f := fun i => d.orb i 166) 480 576 (by decide +kernel)
theorem orb_166_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 166 = true :=
  VSym.of_range' (f := fun i => d.orb i 166) 576 672 (by decide +kernel)
theorem orb_166_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 166 = true :=
  VSym.of_range' (f := fun i => d.orb i 166) 672 687 (by decide +kernel)
theorem orb_167_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 167 = true :=
  VSym.of_range' (f := fun i => d.orb i 167) 0 96 (by decide +kernel)
theorem orb_167_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 167 = true :=
  VSym.of_range' (f := fun i => d.orb i 167) 96 192 (by decide +kernel)
theorem orb_167_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 167 = true :=
  VSym.of_range' (f := fun i => d.orb i 167) 192 288 (by decide +kernel)
theorem orb_167_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 167 = true :=
  VSym.of_range' (f := fun i => d.orb i 167) 288 384 (by decide +kernel)
theorem orb_167_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 167 = true :=
  VSym.of_range' (f := fun i => d.orb i 167) 384 480 (by decide +kernel)
theorem orb_167_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 167 = true :=
  VSym.of_range' (f := fun i => d.orb i 167) 480 576 (by decide +kernel)
theorem orb_167_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 167 = true :=
  VSym.of_range' (f := fun i => d.orb i 167) 576 672 (by decide +kernel)
theorem orb_167_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 167 = true :=
  VSym.of_range' (f := fun i => d.orb i 167) 672 687 (by decide +kernel)
theorem orb_168_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 168 = true :=
  VSym.of_range' (f := fun i => d.orb i 168) 0 96 (by decide +kernel)
theorem orb_168_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 168 = true :=
  VSym.of_range' (f := fun i => d.orb i 168) 96 192 (by decide +kernel)
theorem orb_168_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 168 = true :=
  VSym.of_range' (f := fun i => d.orb i 168) 192 288 (by decide +kernel)
theorem orb_168_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 168 = true :=
  VSym.of_range' (f := fun i => d.orb i 168) 288 384 (by decide +kernel)
theorem orb_168_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 168 = true :=
  VSym.of_range' (f := fun i => d.orb i 168) 384 480 (by decide +kernel)
theorem orb_168_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 168 = true :=
  VSym.of_range' (f := fun i => d.orb i 168) 480 576 (by decide +kernel)
theorem orb_168_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 168 = true :=
  VSym.of_range' (f := fun i => d.orb i 168) 576 672 (by decide +kernel)
theorem orb_168_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 168 = true :=
  VSym.of_range' (f := fun i => d.orb i 168) 672 687 (by decide +kernel)
theorem orb_169_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 169 = true :=
  VSym.of_range' (f := fun i => d.orb i 169) 0 96 (by decide +kernel)
theorem orb_169_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 169 = true :=
  VSym.of_range' (f := fun i => d.orb i 169) 96 192 (by decide +kernel)
theorem orb_169_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 169 = true :=
  VSym.of_range' (f := fun i => d.orb i 169) 192 288 (by decide +kernel)
theorem orb_169_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 169 = true :=
  VSym.of_range' (f := fun i => d.orb i 169) 288 384 (by decide +kernel)
theorem orb_169_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 169 = true :=
  VSym.of_range' (f := fun i => d.orb i 169) 384 480 (by decide +kernel)
theorem orb_169_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 169 = true :=
  VSym.of_range' (f := fun i => d.orb i 169) 480 576 (by decide +kernel)
theorem orb_169_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 169 = true :=
  VSym.of_range' (f := fun i => d.orb i 169) 576 672 (by decide +kernel)
theorem orb_169_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 169 = true :=
  VSym.of_range' (f := fun i => d.orb i 169) 672 687 (by decide +kernel)
theorem orb_170_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 170 = true :=
  VSym.of_range' (f := fun i => d.orb i 170) 0 96 (by decide +kernel)
theorem orb_170_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 170 = true :=
  VSym.of_range' (f := fun i => d.orb i 170) 96 192 (by decide +kernel)
theorem orb_170_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 170 = true :=
  VSym.of_range' (f := fun i => d.orb i 170) 192 288 (by decide +kernel)
theorem orb_170_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 170 = true :=
  VSym.of_range' (f := fun i => d.orb i 170) 288 384 (by decide +kernel)
theorem orb_170_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 170 = true :=
  VSym.of_range' (f := fun i => d.orb i 170) 384 480 (by decide +kernel)
theorem orb_170_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 170 = true :=
  VSym.of_range' (f := fun i => d.orb i 170) 480 576 (by decide +kernel)
theorem orb_170_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 170 = true :=
  VSym.of_range' (f := fun i => d.orb i 170) 576 672 (by decide +kernel)
theorem orb_170_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 170 = true :=
  VSym.of_range' (f := fun i => d.orb i 170) 672 687 (by decide +kernel)
end VSym7
