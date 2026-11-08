import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 261..269. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_261_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 261 = true :=
  VSym.of_range' (f := fun i => d.orb i 261) 0 96 (by decide +kernel)
theorem orb_261_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 261 = true :=
  VSym.of_range' (f := fun i => d.orb i 261) 96 192 (by decide +kernel)
theorem orb_261_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 261 = true :=
  VSym.of_range' (f := fun i => d.orb i 261) 192 288 (by decide +kernel)
theorem orb_261_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 261 = true :=
  VSym.of_range' (f := fun i => d.orb i 261) 288 384 (by decide +kernel)
theorem orb_261_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 261 = true :=
  VSym.of_range' (f := fun i => d.orb i 261) 384 480 (by decide +kernel)
theorem orb_261_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 261 = true :=
  VSym.of_range' (f := fun i => d.orb i 261) 480 576 (by decide +kernel)
theorem orb_261_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 261 = true :=
  VSym.of_range' (f := fun i => d.orb i 261) 576 672 (by decide +kernel)
theorem orb_261_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 261 = true :=
  VSym.of_range' (f := fun i => d.orb i 261) 672 687 (by decide +kernel)
theorem orb_262_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 262 = true :=
  VSym.of_range' (f := fun i => d.orb i 262) 0 96 (by decide +kernel)
theorem orb_262_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 262 = true :=
  VSym.of_range' (f := fun i => d.orb i 262) 96 192 (by decide +kernel)
theorem orb_262_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 262 = true :=
  VSym.of_range' (f := fun i => d.orb i 262) 192 288 (by decide +kernel)
theorem orb_262_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 262 = true :=
  VSym.of_range' (f := fun i => d.orb i 262) 288 384 (by decide +kernel)
theorem orb_262_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 262 = true :=
  VSym.of_range' (f := fun i => d.orb i 262) 384 480 (by decide +kernel)
theorem orb_262_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 262 = true :=
  VSym.of_range' (f := fun i => d.orb i 262) 480 576 (by decide +kernel)
theorem orb_262_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 262 = true :=
  VSym.of_range' (f := fun i => d.orb i 262) 576 672 (by decide +kernel)
theorem orb_262_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 262 = true :=
  VSym.of_range' (f := fun i => d.orb i 262) 672 687 (by decide +kernel)
theorem orb_263_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 263 = true :=
  VSym.of_range' (f := fun i => d.orb i 263) 0 96 (by decide +kernel)
theorem orb_263_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 263 = true :=
  VSym.of_range' (f := fun i => d.orb i 263) 96 192 (by decide +kernel)
theorem orb_263_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 263 = true :=
  VSym.of_range' (f := fun i => d.orb i 263) 192 288 (by decide +kernel)
theorem orb_263_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 263 = true :=
  VSym.of_range' (f := fun i => d.orb i 263) 288 384 (by decide +kernel)
theorem orb_263_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 263 = true :=
  VSym.of_range' (f := fun i => d.orb i 263) 384 480 (by decide +kernel)
theorem orb_263_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 263 = true :=
  VSym.of_range' (f := fun i => d.orb i 263) 480 576 (by decide +kernel)
theorem orb_263_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 263 = true :=
  VSym.of_range' (f := fun i => d.orb i 263) 576 672 (by decide +kernel)
theorem orb_263_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 263 = true :=
  VSym.of_range' (f := fun i => d.orb i 263) 672 687 (by decide +kernel)
theorem orb_264_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 264 = true :=
  VSym.of_range' (f := fun i => d.orb i 264) 0 96 (by decide +kernel)
theorem orb_264_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 264 = true :=
  VSym.of_range' (f := fun i => d.orb i 264) 96 192 (by decide +kernel)
theorem orb_264_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 264 = true :=
  VSym.of_range' (f := fun i => d.orb i 264) 192 288 (by decide +kernel)
theorem orb_264_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 264 = true :=
  VSym.of_range' (f := fun i => d.orb i 264) 288 384 (by decide +kernel)
theorem orb_264_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 264 = true :=
  VSym.of_range' (f := fun i => d.orb i 264) 384 480 (by decide +kernel)
theorem orb_264_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 264 = true :=
  VSym.of_range' (f := fun i => d.orb i 264) 480 576 (by decide +kernel)
theorem orb_264_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 264 = true :=
  VSym.of_range' (f := fun i => d.orb i 264) 576 672 (by decide +kernel)
theorem orb_264_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 264 = true :=
  VSym.of_range' (f := fun i => d.orb i 264) 672 687 (by decide +kernel)
theorem orb_265_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 265 = true :=
  VSym.of_range' (f := fun i => d.orb i 265) 0 96 (by decide +kernel)
theorem orb_265_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 265 = true :=
  VSym.of_range' (f := fun i => d.orb i 265) 96 192 (by decide +kernel)
theorem orb_265_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 265 = true :=
  VSym.of_range' (f := fun i => d.orb i 265) 192 288 (by decide +kernel)
theorem orb_265_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 265 = true :=
  VSym.of_range' (f := fun i => d.orb i 265) 288 384 (by decide +kernel)
theorem orb_265_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 265 = true :=
  VSym.of_range' (f := fun i => d.orb i 265) 384 480 (by decide +kernel)
theorem orb_265_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 265 = true :=
  VSym.of_range' (f := fun i => d.orb i 265) 480 576 (by decide +kernel)
theorem orb_265_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 265 = true :=
  VSym.of_range' (f := fun i => d.orb i 265) 576 672 (by decide +kernel)
theorem orb_265_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 265 = true :=
  VSym.of_range' (f := fun i => d.orb i 265) 672 687 (by decide +kernel)
theorem orb_266_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 266 = true :=
  VSym.of_range' (f := fun i => d.orb i 266) 0 96 (by decide +kernel)
theorem orb_266_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 266 = true :=
  VSym.of_range' (f := fun i => d.orb i 266) 96 192 (by decide +kernel)
theorem orb_266_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 266 = true :=
  VSym.of_range' (f := fun i => d.orb i 266) 192 288 (by decide +kernel)
theorem orb_266_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 266 = true :=
  VSym.of_range' (f := fun i => d.orb i 266) 288 384 (by decide +kernel)
theorem orb_266_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 266 = true :=
  VSym.of_range' (f := fun i => d.orb i 266) 384 480 (by decide +kernel)
theorem orb_266_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 266 = true :=
  VSym.of_range' (f := fun i => d.orb i 266) 480 576 (by decide +kernel)
theorem orb_266_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 266 = true :=
  VSym.of_range' (f := fun i => d.orb i 266) 576 672 (by decide +kernel)
theorem orb_266_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 266 = true :=
  VSym.of_range' (f := fun i => d.orb i 266) 672 687 (by decide +kernel)
theorem orb_267_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 267 = true :=
  VSym.of_range' (f := fun i => d.orb i 267) 0 96 (by decide +kernel)
theorem orb_267_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 267 = true :=
  VSym.of_range' (f := fun i => d.orb i 267) 96 192 (by decide +kernel)
theorem orb_267_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 267 = true :=
  VSym.of_range' (f := fun i => d.orb i 267) 192 288 (by decide +kernel)
theorem orb_267_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 267 = true :=
  VSym.of_range' (f := fun i => d.orb i 267) 288 384 (by decide +kernel)
theorem orb_267_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 267 = true :=
  VSym.of_range' (f := fun i => d.orb i 267) 384 480 (by decide +kernel)
theorem orb_267_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 267 = true :=
  VSym.of_range' (f := fun i => d.orb i 267) 480 576 (by decide +kernel)
theorem orb_267_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 267 = true :=
  VSym.of_range' (f := fun i => d.orb i 267) 576 672 (by decide +kernel)
theorem orb_267_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 267 = true :=
  VSym.of_range' (f := fun i => d.orb i 267) 672 687 (by decide +kernel)
theorem orb_268_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 268 = true :=
  VSym.of_range' (f := fun i => d.orb i 268) 0 96 (by decide +kernel)
theorem orb_268_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 268 = true :=
  VSym.of_range' (f := fun i => d.orb i 268) 96 192 (by decide +kernel)
theorem orb_268_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 268 = true :=
  VSym.of_range' (f := fun i => d.orb i 268) 192 288 (by decide +kernel)
theorem orb_268_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 268 = true :=
  VSym.of_range' (f := fun i => d.orb i 268) 288 384 (by decide +kernel)
theorem orb_268_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 268 = true :=
  VSym.of_range' (f := fun i => d.orb i 268) 384 480 (by decide +kernel)
theorem orb_268_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 268 = true :=
  VSym.of_range' (f := fun i => d.orb i 268) 480 576 (by decide +kernel)
theorem orb_268_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 268 = true :=
  VSym.of_range' (f := fun i => d.orb i 268) 576 672 (by decide +kernel)
theorem orb_268_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 268 = true :=
  VSym.of_range' (f := fun i => d.orb i 268) 672 687 (by decide +kernel)
theorem orb_269_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 269 = true :=
  VSym.of_range' (f := fun i => d.orb i 269) 0 96 (by decide +kernel)
theorem orb_269_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 269 = true :=
  VSym.of_range' (f := fun i => d.orb i 269) 96 192 (by decide +kernel)
theorem orb_269_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 269 = true :=
  VSym.of_range' (f := fun i => d.orb i 269) 192 288 (by decide +kernel)
theorem orb_269_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 269 = true :=
  VSym.of_range' (f := fun i => d.orb i 269) 288 384 (by decide +kernel)
theorem orb_269_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 269 = true :=
  VSym.of_range' (f := fun i => d.orb i 269) 384 480 (by decide +kernel)
theorem orb_269_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 269 = true :=
  VSym.of_range' (f := fun i => d.orb i 269) 480 576 (by decide +kernel)
theorem orb_269_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 269 = true :=
  VSym.of_range' (f := fun i => d.orb i 269) 576 672 (by decide +kernel)
theorem orb_269_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 269 = true :=
  VSym.of_range' (f := fun i => d.orb i 269) 672 687 (by decide +kernel)
end VSym7
