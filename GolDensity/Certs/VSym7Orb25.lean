import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 225..233. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_225_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 225 = true :=
  VSym.of_range' (f := fun i => d.orb i 225) 0 96 (by decide +kernel)
theorem orb_225_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 225 = true :=
  VSym.of_range' (f := fun i => d.orb i 225) 96 192 (by decide +kernel)
theorem orb_225_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 225 = true :=
  VSym.of_range' (f := fun i => d.orb i 225) 192 288 (by decide +kernel)
theorem orb_225_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 225 = true :=
  VSym.of_range' (f := fun i => d.orb i 225) 288 384 (by decide +kernel)
theorem orb_225_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 225 = true :=
  VSym.of_range' (f := fun i => d.orb i 225) 384 480 (by decide +kernel)
theorem orb_225_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 225 = true :=
  VSym.of_range' (f := fun i => d.orb i 225) 480 576 (by decide +kernel)
theorem orb_225_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 225 = true :=
  VSym.of_range' (f := fun i => d.orb i 225) 576 672 (by decide +kernel)
theorem orb_225_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 225 = true :=
  VSym.of_range' (f := fun i => d.orb i 225) 672 687 (by decide +kernel)
theorem orb_226_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 226 = true :=
  VSym.of_range' (f := fun i => d.orb i 226) 0 96 (by decide +kernel)
theorem orb_226_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 226 = true :=
  VSym.of_range' (f := fun i => d.orb i 226) 96 192 (by decide +kernel)
theorem orb_226_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 226 = true :=
  VSym.of_range' (f := fun i => d.orb i 226) 192 288 (by decide +kernel)
theorem orb_226_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 226 = true :=
  VSym.of_range' (f := fun i => d.orb i 226) 288 384 (by decide +kernel)
theorem orb_226_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 226 = true :=
  VSym.of_range' (f := fun i => d.orb i 226) 384 480 (by decide +kernel)
theorem orb_226_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 226 = true :=
  VSym.of_range' (f := fun i => d.orb i 226) 480 576 (by decide +kernel)
theorem orb_226_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 226 = true :=
  VSym.of_range' (f := fun i => d.orb i 226) 576 672 (by decide +kernel)
theorem orb_226_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 226 = true :=
  VSym.of_range' (f := fun i => d.orb i 226) 672 687 (by decide +kernel)
theorem orb_227_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 227 = true :=
  VSym.of_range' (f := fun i => d.orb i 227) 0 96 (by decide +kernel)
theorem orb_227_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 227 = true :=
  VSym.of_range' (f := fun i => d.orb i 227) 96 192 (by decide +kernel)
theorem orb_227_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 227 = true :=
  VSym.of_range' (f := fun i => d.orb i 227) 192 288 (by decide +kernel)
theorem orb_227_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 227 = true :=
  VSym.of_range' (f := fun i => d.orb i 227) 288 384 (by decide +kernel)
theorem orb_227_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 227 = true :=
  VSym.of_range' (f := fun i => d.orb i 227) 384 480 (by decide +kernel)
theorem orb_227_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 227 = true :=
  VSym.of_range' (f := fun i => d.orb i 227) 480 576 (by decide +kernel)
theorem orb_227_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 227 = true :=
  VSym.of_range' (f := fun i => d.orb i 227) 576 672 (by decide +kernel)
theorem orb_227_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 227 = true :=
  VSym.of_range' (f := fun i => d.orb i 227) 672 687 (by decide +kernel)
theorem orb_228_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 228 = true :=
  VSym.of_range' (f := fun i => d.orb i 228) 0 96 (by decide +kernel)
theorem orb_228_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 228 = true :=
  VSym.of_range' (f := fun i => d.orb i 228) 96 192 (by decide +kernel)
theorem orb_228_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 228 = true :=
  VSym.of_range' (f := fun i => d.orb i 228) 192 288 (by decide +kernel)
theorem orb_228_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 228 = true :=
  VSym.of_range' (f := fun i => d.orb i 228) 288 384 (by decide +kernel)
theorem orb_228_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 228 = true :=
  VSym.of_range' (f := fun i => d.orb i 228) 384 480 (by decide +kernel)
theorem orb_228_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 228 = true :=
  VSym.of_range' (f := fun i => d.orb i 228) 480 576 (by decide +kernel)
theorem orb_228_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 228 = true :=
  VSym.of_range' (f := fun i => d.orb i 228) 576 672 (by decide +kernel)
theorem orb_228_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 228 = true :=
  VSym.of_range' (f := fun i => d.orb i 228) 672 687 (by decide +kernel)
theorem orb_229_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 229 = true :=
  VSym.of_range' (f := fun i => d.orb i 229) 0 96 (by decide +kernel)
theorem orb_229_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 229 = true :=
  VSym.of_range' (f := fun i => d.orb i 229) 96 192 (by decide +kernel)
theorem orb_229_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 229 = true :=
  VSym.of_range' (f := fun i => d.orb i 229) 192 288 (by decide +kernel)
theorem orb_229_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 229 = true :=
  VSym.of_range' (f := fun i => d.orb i 229) 288 384 (by decide +kernel)
theorem orb_229_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 229 = true :=
  VSym.of_range' (f := fun i => d.orb i 229) 384 480 (by decide +kernel)
theorem orb_229_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 229 = true :=
  VSym.of_range' (f := fun i => d.orb i 229) 480 576 (by decide +kernel)
theorem orb_229_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 229 = true :=
  VSym.of_range' (f := fun i => d.orb i 229) 576 672 (by decide +kernel)
theorem orb_229_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 229 = true :=
  VSym.of_range' (f := fun i => d.orb i 229) 672 687 (by decide +kernel)
theorem orb_230_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 230 = true :=
  VSym.of_range' (f := fun i => d.orb i 230) 0 96 (by decide +kernel)
theorem orb_230_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 230 = true :=
  VSym.of_range' (f := fun i => d.orb i 230) 96 192 (by decide +kernel)
theorem orb_230_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 230 = true :=
  VSym.of_range' (f := fun i => d.orb i 230) 192 288 (by decide +kernel)
theorem orb_230_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 230 = true :=
  VSym.of_range' (f := fun i => d.orb i 230) 288 384 (by decide +kernel)
theorem orb_230_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 230 = true :=
  VSym.of_range' (f := fun i => d.orb i 230) 384 480 (by decide +kernel)
theorem orb_230_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 230 = true :=
  VSym.of_range' (f := fun i => d.orb i 230) 480 576 (by decide +kernel)
theorem orb_230_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 230 = true :=
  VSym.of_range' (f := fun i => d.orb i 230) 576 672 (by decide +kernel)
theorem orb_230_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 230 = true :=
  VSym.of_range' (f := fun i => d.orb i 230) 672 687 (by decide +kernel)
theorem orb_231_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 231 = true :=
  VSym.of_range' (f := fun i => d.orb i 231) 0 96 (by decide +kernel)
theorem orb_231_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 231 = true :=
  VSym.of_range' (f := fun i => d.orb i 231) 96 192 (by decide +kernel)
theorem orb_231_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 231 = true :=
  VSym.of_range' (f := fun i => d.orb i 231) 192 288 (by decide +kernel)
theorem orb_231_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 231 = true :=
  VSym.of_range' (f := fun i => d.orb i 231) 288 384 (by decide +kernel)
theorem orb_231_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 231 = true :=
  VSym.of_range' (f := fun i => d.orb i 231) 384 480 (by decide +kernel)
theorem orb_231_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 231 = true :=
  VSym.of_range' (f := fun i => d.orb i 231) 480 576 (by decide +kernel)
theorem orb_231_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 231 = true :=
  VSym.of_range' (f := fun i => d.orb i 231) 576 672 (by decide +kernel)
theorem orb_231_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 231 = true :=
  VSym.of_range' (f := fun i => d.orb i 231) 672 687 (by decide +kernel)
theorem orb_232_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 232 = true :=
  VSym.of_range' (f := fun i => d.orb i 232) 0 96 (by decide +kernel)
theorem orb_232_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 232 = true :=
  VSym.of_range' (f := fun i => d.orb i 232) 96 192 (by decide +kernel)
theorem orb_232_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 232 = true :=
  VSym.of_range' (f := fun i => d.orb i 232) 192 288 (by decide +kernel)
theorem orb_232_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 232 = true :=
  VSym.of_range' (f := fun i => d.orb i 232) 288 384 (by decide +kernel)
theorem orb_232_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 232 = true :=
  VSym.of_range' (f := fun i => d.orb i 232) 384 480 (by decide +kernel)
theorem orb_232_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 232 = true :=
  VSym.of_range' (f := fun i => d.orb i 232) 480 576 (by decide +kernel)
theorem orb_232_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 232 = true :=
  VSym.of_range' (f := fun i => d.orb i 232) 576 672 (by decide +kernel)
theorem orb_232_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 232 = true :=
  VSym.of_range' (f := fun i => d.orb i 232) 672 687 (by decide +kernel)
theorem orb_233_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 233 = true :=
  VSym.of_range' (f := fun i => d.orb i 233) 0 96 (by decide +kernel)
theorem orb_233_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 233 = true :=
  VSym.of_range' (f := fun i => d.orb i 233) 96 192 (by decide +kernel)
theorem orb_233_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 233 = true :=
  VSym.of_range' (f := fun i => d.orb i 233) 192 288 (by decide +kernel)
theorem orb_233_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 233 = true :=
  VSym.of_range' (f := fun i => d.orb i 233) 288 384 (by decide +kernel)
theorem orb_233_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 233 = true :=
  VSym.of_range' (f := fun i => d.orb i 233) 384 480 (by decide +kernel)
theorem orb_233_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 233 = true :=
  VSym.of_range' (f := fun i => d.orb i 233) 480 576 (by decide +kernel)
theorem orb_233_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 233 = true :=
  VSym.of_range' (f := fun i => d.orb i 233) 576 672 (by decide +kernel)
theorem orb_233_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 233 = true :=
  VSym.of_range' (f := fun i => d.orb i 233) 672 687 (by decide +kernel)
end VSym7
