import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 252..260. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_252_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 252 = true :=
  VSym.of_range' (f := fun i => d.orb i 252) 0 96 (by decide +kernel)
theorem orb_252_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 252 = true :=
  VSym.of_range' (f := fun i => d.orb i 252) 96 192 (by decide +kernel)
theorem orb_252_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 252 = true :=
  VSym.of_range' (f := fun i => d.orb i 252) 192 288 (by decide +kernel)
theorem orb_252_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 252 = true :=
  VSym.of_range' (f := fun i => d.orb i 252) 288 384 (by decide +kernel)
theorem orb_252_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 252 = true :=
  VSym.of_range' (f := fun i => d.orb i 252) 384 480 (by decide +kernel)
theorem orb_252_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 252 = true :=
  VSym.of_range' (f := fun i => d.orb i 252) 480 576 (by decide +kernel)
theorem orb_252_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 252 = true :=
  VSym.of_range' (f := fun i => d.orb i 252) 576 672 (by decide +kernel)
theorem orb_252_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 252 = true :=
  VSym.of_range' (f := fun i => d.orb i 252) 672 687 (by decide +kernel)
theorem orb_253_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 253 = true :=
  VSym.of_range' (f := fun i => d.orb i 253) 0 96 (by decide +kernel)
theorem orb_253_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 253 = true :=
  VSym.of_range' (f := fun i => d.orb i 253) 96 192 (by decide +kernel)
theorem orb_253_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 253 = true :=
  VSym.of_range' (f := fun i => d.orb i 253) 192 288 (by decide +kernel)
theorem orb_253_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 253 = true :=
  VSym.of_range' (f := fun i => d.orb i 253) 288 384 (by decide +kernel)
theorem orb_253_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 253 = true :=
  VSym.of_range' (f := fun i => d.orb i 253) 384 480 (by decide +kernel)
theorem orb_253_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 253 = true :=
  VSym.of_range' (f := fun i => d.orb i 253) 480 576 (by decide +kernel)
theorem orb_253_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 253 = true :=
  VSym.of_range' (f := fun i => d.orb i 253) 576 672 (by decide +kernel)
theorem orb_253_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 253 = true :=
  VSym.of_range' (f := fun i => d.orb i 253) 672 687 (by decide +kernel)
theorem orb_254_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 254 = true :=
  VSym.of_range' (f := fun i => d.orb i 254) 0 96 (by decide +kernel)
theorem orb_254_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 254 = true :=
  VSym.of_range' (f := fun i => d.orb i 254) 96 192 (by decide +kernel)
theorem orb_254_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 254 = true :=
  VSym.of_range' (f := fun i => d.orb i 254) 192 288 (by decide +kernel)
theorem orb_254_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 254 = true :=
  VSym.of_range' (f := fun i => d.orb i 254) 288 384 (by decide +kernel)
theorem orb_254_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 254 = true :=
  VSym.of_range' (f := fun i => d.orb i 254) 384 480 (by decide +kernel)
theorem orb_254_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 254 = true :=
  VSym.of_range' (f := fun i => d.orb i 254) 480 576 (by decide +kernel)
theorem orb_254_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 254 = true :=
  VSym.of_range' (f := fun i => d.orb i 254) 576 672 (by decide +kernel)
theorem orb_254_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 254 = true :=
  VSym.of_range' (f := fun i => d.orb i 254) 672 687 (by decide +kernel)
theorem orb_255_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 255 = true :=
  VSym.of_range' (f := fun i => d.orb i 255) 0 96 (by decide +kernel)
theorem orb_255_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 255 = true :=
  VSym.of_range' (f := fun i => d.orb i 255) 96 192 (by decide +kernel)
theorem orb_255_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 255 = true :=
  VSym.of_range' (f := fun i => d.orb i 255) 192 288 (by decide +kernel)
theorem orb_255_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 255 = true :=
  VSym.of_range' (f := fun i => d.orb i 255) 288 384 (by decide +kernel)
theorem orb_255_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 255 = true :=
  VSym.of_range' (f := fun i => d.orb i 255) 384 480 (by decide +kernel)
theorem orb_255_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 255 = true :=
  VSym.of_range' (f := fun i => d.orb i 255) 480 576 (by decide +kernel)
theorem orb_255_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 255 = true :=
  VSym.of_range' (f := fun i => d.orb i 255) 576 672 (by decide +kernel)
theorem orb_255_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 255 = true :=
  VSym.of_range' (f := fun i => d.orb i 255) 672 687 (by decide +kernel)
theorem orb_256_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 256 = true :=
  VSym.of_range' (f := fun i => d.orb i 256) 0 96 (by decide +kernel)
theorem orb_256_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 256 = true :=
  VSym.of_range' (f := fun i => d.orb i 256) 96 192 (by decide +kernel)
theorem orb_256_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 256 = true :=
  VSym.of_range' (f := fun i => d.orb i 256) 192 288 (by decide +kernel)
theorem orb_256_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 256 = true :=
  VSym.of_range' (f := fun i => d.orb i 256) 288 384 (by decide +kernel)
theorem orb_256_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 256 = true :=
  VSym.of_range' (f := fun i => d.orb i 256) 384 480 (by decide +kernel)
theorem orb_256_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 256 = true :=
  VSym.of_range' (f := fun i => d.orb i 256) 480 576 (by decide +kernel)
theorem orb_256_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 256 = true :=
  VSym.of_range' (f := fun i => d.orb i 256) 576 672 (by decide +kernel)
theorem orb_256_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 256 = true :=
  VSym.of_range' (f := fun i => d.orb i 256) 672 687 (by decide +kernel)
theorem orb_257_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 257 = true :=
  VSym.of_range' (f := fun i => d.orb i 257) 0 96 (by decide +kernel)
theorem orb_257_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 257 = true :=
  VSym.of_range' (f := fun i => d.orb i 257) 96 192 (by decide +kernel)
theorem orb_257_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 257 = true :=
  VSym.of_range' (f := fun i => d.orb i 257) 192 288 (by decide +kernel)
theorem orb_257_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 257 = true :=
  VSym.of_range' (f := fun i => d.orb i 257) 288 384 (by decide +kernel)
theorem orb_257_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 257 = true :=
  VSym.of_range' (f := fun i => d.orb i 257) 384 480 (by decide +kernel)
theorem orb_257_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 257 = true :=
  VSym.of_range' (f := fun i => d.orb i 257) 480 576 (by decide +kernel)
theorem orb_257_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 257 = true :=
  VSym.of_range' (f := fun i => d.orb i 257) 576 672 (by decide +kernel)
theorem orb_257_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 257 = true :=
  VSym.of_range' (f := fun i => d.orb i 257) 672 687 (by decide +kernel)
theorem orb_258_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 258 = true :=
  VSym.of_range' (f := fun i => d.orb i 258) 0 96 (by decide +kernel)
theorem orb_258_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 258 = true :=
  VSym.of_range' (f := fun i => d.orb i 258) 96 192 (by decide +kernel)
theorem orb_258_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 258 = true :=
  VSym.of_range' (f := fun i => d.orb i 258) 192 288 (by decide +kernel)
theorem orb_258_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 258 = true :=
  VSym.of_range' (f := fun i => d.orb i 258) 288 384 (by decide +kernel)
theorem orb_258_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 258 = true :=
  VSym.of_range' (f := fun i => d.orb i 258) 384 480 (by decide +kernel)
theorem orb_258_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 258 = true :=
  VSym.of_range' (f := fun i => d.orb i 258) 480 576 (by decide +kernel)
theorem orb_258_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 258 = true :=
  VSym.of_range' (f := fun i => d.orb i 258) 576 672 (by decide +kernel)
theorem orb_258_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 258 = true :=
  VSym.of_range' (f := fun i => d.orb i 258) 672 687 (by decide +kernel)
theorem orb_259_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 259 = true :=
  VSym.of_range' (f := fun i => d.orb i 259) 0 96 (by decide +kernel)
theorem orb_259_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 259 = true :=
  VSym.of_range' (f := fun i => d.orb i 259) 96 192 (by decide +kernel)
theorem orb_259_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 259 = true :=
  VSym.of_range' (f := fun i => d.orb i 259) 192 288 (by decide +kernel)
theorem orb_259_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 259 = true :=
  VSym.of_range' (f := fun i => d.orb i 259) 288 384 (by decide +kernel)
theorem orb_259_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 259 = true :=
  VSym.of_range' (f := fun i => d.orb i 259) 384 480 (by decide +kernel)
theorem orb_259_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 259 = true :=
  VSym.of_range' (f := fun i => d.orb i 259) 480 576 (by decide +kernel)
theorem orb_259_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 259 = true :=
  VSym.of_range' (f := fun i => d.orb i 259) 576 672 (by decide +kernel)
theorem orb_259_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 259 = true :=
  VSym.of_range' (f := fun i => d.orb i 259) 672 687 (by decide +kernel)
theorem orb_260_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 260 = true :=
  VSym.of_range' (f := fun i => d.orb i 260) 0 96 (by decide +kernel)
theorem orb_260_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 260 = true :=
  VSym.of_range' (f := fun i => d.orb i 260) 96 192 (by decide +kernel)
theorem orb_260_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 260 = true :=
  VSym.of_range' (f := fun i => d.orb i 260) 192 288 (by decide +kernel)
theorem orb_260_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 260 = true :=
  VSym.of_range' (f := fun i => d.orb i 260) 288 384 (by decide +kernel)
theorem orb_260_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 260 = true :=
  VSym.of_range' (f := fun i => d.orb i 260) 384 480 (by decide +kernel)
theorem orb_260_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 260 = true :=
  VSym.of_range' (f := fun i => d.orb i 260) 480 576 (by decide +kernel)
theorem orb_260_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 260 = true :=
  VSym.of_range' (f := fun i => d.orb i 260) 576 672 (by decide +kernel)
theorem orb_260_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 260 = true :=
  VSym.of_range' (f := fun i => d.orb i 260) 672 687 (by decide +kernel)
end VSym7
