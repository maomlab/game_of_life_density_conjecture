import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 207..215. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_207_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 207 = true :=
  VSym.of_range' (f := fun i => d.orb i 207) 0 96 (by decide +kernel)
theorem orb_207_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 207 = true :=
  VSym.of_range' (f := fun i => d.orb i 207) 96 192 (by decide +kernel)
theorem orb_207_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 207 = true :=
  VSym.of_range' (f := fun i => d.orb i 207) 192 288 (by decide +kernel)
theorem orb_207_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 207 = true :=
  VSym.of_range' (f := fun i => d.orb i 207) 288 384 (by decide +kernel)
theorem orb_207_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 207 = true :=
  VSym.of_range' (f := fun i => d.orb i 207) 384 480 (by decide +kernel)
theorem orb_207_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 207 = true :=
  VSym.of_range' (f := fun i => d.orb i 207) 480 576 (by decide +kernel)
theorem orb_207_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 207 = true :=
  VSym.of_range' (f := fun i => d.orb i 207) 576 672 (by decide +kernel)
theorem orb_207_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 207 = true :=
  VSym.of_range' (f := fun i => d.orb i 207) 672 687 (by decide +kernel)
theorem orb_208_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 208 = true :=
  VSym.of_range' (f := fun i => d.orb i 208) 0 96 (by decide +kernel)
theorem orb_208_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 208 = true :=
  VSym.of_range' (f := fun i => d.orb i 208) 96 192 (by decide +kernel)
theorem orb_208_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 208 = true :=
  VSym.of_range' (f := fun i => d.orb i 208) 192 288 (by decide +kernel)
theorem orb_208_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 208 = true :=
  VSym.of_range' (f := fun i => d.orb i 208) 288 384 (by decide +kernel)
theorem orb_208_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 208 = true :=
  VSym.of_range' (f := fun i => d.orb i 208) 384 480 (by decide +kernel)
theorem orb_208_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 208 = true :=
  VSym.of_range' (f := fun i => d.orb i 208) 480 576 (by decide +kernel)
theorem orb_208_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 208 = true :=
  VSym.of_range' (f := fun i => d.orb i 208) 576 672 (by decide +kernel)
theorem orb_208_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 208 = true :=
  VSym.of_range' (f := fun i => d.orb i 208) 672 687 (by decide +kernel)
theorem orb_209_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 209 = true :=
  VSym.of_range' (f := fun i => d.orb i 209) 0 96 (by decide +kernel)
theorem orb_209_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 209 = true :=
  VSym.of_range' (f := fun i => d.orb i 209) 96 192 (by decide +kernel)
theorem orb_209_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 209 = true :=
  VSym.of_range' (f := fun i => d.orb i 209) 192 288 (by decide +kernel)
theorem orb_209_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 209 = true :=
  VSym.of_range' (f := fun i => d.orb i 209) 288 384 (by decide +kernel)
theorem orb_209_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 209 = true :=
  VSym.of_range' (f := fun i => d.orb i 209) 384 480 (by decide +kernel)
theorem orb_209_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 209 = true :=
  VSym.of_range' (f := fun i => d.orb i 209) 480 576 (by decide +kernel)
theorem orb_209_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 209 = true :=
  VSym.of_range' (f := fun i => d.orb i 209) 576 672 (by decide +kernel)
theorem orb_209_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 209 = true :=
  VSym.of_range' (f := fun i => d.orb i 209) 672 687 (by decide +kernel)
theorem orb_210_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 210 = true :=
  VSym.of_range' (f := fun i => d.orb i 210) 0 96 (by decide +kernel)
theorem orb_210_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 210 = true :=
  VSym.of_range' (f := fun i => d.orb i 210) 96 192 (by decide +kernel)
theorem orb_210_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 210 = true :=
  VSym.of_range' (f := fun i => d.orb i 210) 192 288 (by decide +kernel)
theorem orb_210_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 210 = true :=
  VSym.of_range' (f := fun i => d.orb i 210) 288 384 (by decide +kernel)
theorem orb_210_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 210 = true :=
  VSym.of_range' (f := fun i => d.orb i 210) 384 480 (by decide +kernel)
theorem orb_210_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 210 = true :=
  VSym.of_range' (f := fun i => d.orb i 210) 480 576 (by decide +kernel)
theorem orb_210_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 210 = true :=
  VSym.of_range' (f := fun i => d.orb i 210) 576 672 (by decide +kernel)
theorem orb_210_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 210 = true :=
  VSym.of_range' (f := fun i => d.orb i 210) 672 687 (by decide +kernel)
theorem orb_211_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 211 = true :=
  VSym.of_range' (f := fun i => d.orb i 211) 0 96 (by decide +kernel)
theorem orb_211_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 211 = true :=
  VSym.of_range' (f := fun i => d.orb i 211) 96 192 (by decide +kernel)
theorem orb_211_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 211 = true :=
  VSym.of_range' (f := fun i => d.orb i 211) 192 288 (by decide +kernel)
theorem orb_211_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 211 = true :=
  VSym.of_range' (f := fun i => d.orb i 211) 288 384 (by decide +kernel)
theorem orb_211_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 211 = true :=
  VSym.of_range' (f := fun i => d.orb i 211) 384 480 (by decide +kernel)
theorem orb_211_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 211 = true :=
  VSym.of_range' (f := fun i => d.orb i 211) 480 576 (by decide +kernel)
theorem orb_211_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 211 = true :=
  VSym.of_range' (f := fun i => d.orb i 211) 576 672 (by decide +kernel)
theorem orb_211_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 211 = true :=
  VSym.of_range' (f := fun i => d.orb i 211) 672 687 (by decide +kernel)
theorem orb_212_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 212 = true :=
  VSym.of_range' (f := fun i => d.orb i 212) 0 96 (by decide +kernel)
theorem orb_212_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 212 = true :=
  VSym.of_range' (f := fun i => d.orb i 212) 96 192 (by decide +kernel)
theorem orb_212_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 212 = true :=
  VSym.of_range' (f := fun i => d.orb i 212) 192 288 (by decide +kernel)
theorem orb_212_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 212 = true :=
  VSym.of_range' (f := fun i => d.orb i 212) 288 384 (by decide +kernel)
theorem orb_212_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 212 = true :=
  VSym.of_range' (f := fun i => d.orb i 212) 384 480 (by decide +kernel)
theorem orb_212_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 212 = true :=
  VSym.of_range' (f := fun i => d.orb i 212) 480 576 (by decide +kernel)
theorem orb_212_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 212 = true :=
  VSym.of_range' (f := fun i => d.orb i 212) 576 672 (by decide +kernel)
theorem orb_212_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 212 = true :=
  VSym.of_range' (f := fun i => d.orb i 212) 672 687 (by decide +kernel)
theorem orb_213_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 213 = true :=
  VSym.of_range' (f := fun i => d.orb i 213) 0 96 (by decide +kernel)
theorem orb_213_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 213 = true :=
  VSym.of_range' (f := fun i => d.orb i 213) 96 192 (by decide +kernel)
theorem orb_213_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 213 = true :=
  VSym.of_range' (f := fun i => d.orb i 213) 192 288 (by decide +kernel)
theorem orb_213_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 213 = true :=
  VSym.of_range' (f := fun i => d.orb i 213) 288 384 (by decide +kernel)
theorem orb_213_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 213 = true :=
  VSym.of_range' (f := fun i => d.orb i 213) 384 480 (by decide +kernel)
theorem orb_213_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 213 = true :=
  VSym.of_range' (f := fun i => d.orb i 213) 480 576 (by decide +kernel)
theorem orb_213_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 213 = true :=
  VSym.of_range' (f := fun i => d.orb i 213) 576 672 (by decide +kernel)
theorem orb_213_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 213 = true :=
  VSym.of_range' (f := fun i => d.orb i 213) 672 687 (by decide +kernel)
theorem orb_214_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 214 = true :=
  VSym.of_range' (f := fun i => d.orb i 214) 0 96 (by decide +kernel)
theorem orb_214_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 214 = true :=
  VSym.of_range' (f := fun i => d.orb i 214) 96 192 (by decide +kernel)
theorem orb_214_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 214 = true :=
  VSym.of_range' (f := fun i => d.orb i 214) 192 288 (by decide +kernel)
theorem orb_214_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 214 = true :=
  VSym.of_range' (f := fun i => d.orb i 214) 288 384 (by decide +kernel)
theorem orb_214_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 214 = true :=
  VSym.of_range' (f := fun i => d.orb i 214) 384 480 (by decide +kernel)
theorem orb_214_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 214 = true :=
  VSym.of_range' (f := fun i => d.orb i 214) 480 576 (by decide +kernel)
theorem orb_214_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 214 = true :=
  VSym.of_range' (f := fun i => d.orb i 214) 576 672 (by decide +kernel)
theorem orb_214_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 214 = true :=
  VSym.of_range' (f := fun i => d.orb i 214) 672 687 (by decide +kernel)
theorem orb_215_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 215 = true :=
  VSym.of_range' (f := fun i => d.orb i 215) 0 96 (by decide +kernel)
theorem orb_215_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 215 = true :=
  VSym.of_range' (f := fun i => d.orb i 215) 96 192 (by decide +kernel)
theorem orb_215_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 215 = true :=
  VSym.of_range' (f := fun i => d.orb i 215) 192 288 (by decide +kernel)
theorem orb_215_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 215 = true :=
  VSym.of_range' (f := fun i => d.orb i 215) 288 384 (by decide +kernel)
theorem orb_215_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 215 = true :=
  VSym.of_range' (f := fun i => d.orb i 215) 384 480 (by decide +kernel)
theorem orb_215_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 215 = true :=
  VSym.of_range' (f := fun i => d.orb i 215) 480 576 (by decide +kernel)
theorem orb_215_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 215 = true :=
  VSym.of_range' (f := fun i => d.orb i 215) 576 672 (by decide +kernel)
theorem orb_215_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 215 = true :=
  VSym.of_range' (f := fun i => d.orb i 215) 672 687 (by decide +kernel)
end VSym7
