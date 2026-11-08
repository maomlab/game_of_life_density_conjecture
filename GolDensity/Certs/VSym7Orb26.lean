import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 234..242. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_234_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 234 = true :=
  VSym.of_range' (f := fun i => d.orb i 234) 0 96 (by decide +kernel)
theorem orb_234_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 234 = true :=
  VSym.of_range' (f := fun i => d.orb i 234) 96 192 (by decide +kernel)
theorem orb_234_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 234 = true :=
  VSym.of_range' (f := fun i => d.orb i 234) 192 288 (by decide +kernel)
theorem orb_234_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 234 = true :=
  VSym.of_range' (f := fun i => d.orb i 234) 288 384 (by decide +kernel)
theorem orb_234_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 234 = true :=
  VSym.of_range' (f := fun i => d.orb i 234) 384 480 (by decide +kernel)
theorem orb_234_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 234 = true :=
  VSym.of_range' (f := fun i => d.orb i 234) 480 576 (by decide +kernel)
theorem orb_234_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 234 = true :=
  VSym.of_range' (f := fun i => d.orb i 234) 576 672 (by decide +kernel)
theorem orb_234_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 234 = true :=
  VSym.of_range' (f := fun i => d.orb i 234) 672 687 (by decide +kernel)
theorem orb_235_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 235 = true :=
  VSym.of_range' (f := fun i => d.orb i 235) 0 96 (by decide +kernel)
theorem orb_235_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 235 = true :=
  VSym.of_range' (f := fun i => d.orb i 235) 96 192 (by decide +kernel)
theorem orb_235_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 235 = true :=
  VSym.of_range' (f := fun i => d.orb i 235) 192 288 (by decide +kernel)
theorem orb_235_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 235 = true :=
  VSym.of_range' (f := fun i => d.orb i 235) 288 384 (by decide +kernel)
theorem orb_235_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 235 = true :=
  VSym.of_range' (f := fun i => d.orb i 235) 384 480 (by decide +kernel)
theorem orb_235_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 235 = true :=
  VSym.of_range' (f := fun i => d.orb i 235) 480 576 (by decide +kernel)
theorem orb_235_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 235 = true :=
  VSym.of_range' (f := fun i => d.orb i 235) 576 672 (by decide +kernel)
theorem orb_235_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 235 = true :=
  VSym.of_range' (f := fun i => d.orb i 235) 672 687 (by decide +kernel)
theorem orb_236_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 236 = true :=
  VSym.of_range' (f := fun i => d.orb i 236) 0 96 (by decide +kernel)
theorem orb_236_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 236 = true :=
  VSym.of_range' (f := fun i => d.orb i 236) 96 192 (by decide +kernel)
theorem orb_236_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 236 = true :=
  VSym.of_range' (f := fun i => d.orb i 236) 192 288 (by decide +kernel)
theorem orb_236_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 236 = true :=
  VSym.of_range' (f := fun i => d.orb i 236) 288 384 (by decide +kernel)
theorem orb_236_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 236 = true :=
  VSym.of_range' (f := fun i => d.orb i 236) 384 480 (by decide +kernel)
theorem orb_236_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 236 = true :=
  VSym.of_range' (f := fun i => d.orb i 236) 480 576 (by decide +kernel)
theorem orb_236_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 236 = true :=
  VSym.of_range' (f := fun i => d.orb i 236) 576 672 (by decide +kernel)
theorem orb_236_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 236 = true :=
  VSym.of_range' (f := fun i => d.orb i 236) 672 687 (by decide +kernel)
theorem orb_237_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 237 = true :=
  VSym.of_range' (f := fun i => d.orb i 237) 0 96 (by decide +kernel)
theorem orb_237_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 237 = true :=
  VSym.of_range' (f := fun i => d.orb i 237) 96 192 (by decide +kernel)
theorem orb_237_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 237 = true :=
  VSym.of_range' (f := fun i => d.orb i 237) 192 288 (by decide +kernel)
theorem orb_237_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 237 = true :=
  VSym.of_range' (f := fun i => d.orb i 237) 288 384 (by decide +kernel)
theorem orb_237_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 237 = true :=
  VSym.of_range' (f := fun i => d.orb i 237) 384 480 (by decide +kernel)
theorem orb_237_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 237 = true :=
  VSym.of_range' (f := fun i => d.orb i 237) 480 576 (by decide +kernel)
theorem orb_237_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 237 = true :=
  VSym.of_range' (f := fun i => d.orb i 237) 576 672 (by decide +kernel)
theorem orb_237_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 237 = true :=
  VSym.of_range' (f := fun i => d.orb i 237) 672 687 (by decide +kernel)
theorem orb_238_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 238 = true :=
  VSym.of_range' (f := fun i => d.orb i 238) 0 96 (by decide +kernel)
theorem orb_238_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 238 = true :=
  VSym.of_range' (f := fun i => d.orb i 238) 96 192 (by decide +kernel)
theorem orb_238_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 238 = true :=
  VSym.of_range' (f := fun i => d.orb i 238) 192 288 (by decide +kernel)
theorem orb_238_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 238 = true :=
  VSym.of_range' (f := fun i => d.orb i 238) 288 384 (by decide +kernel)
theorem orb_238_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 238 = true :=
  VSym.of_range' (f := fun i => d.orb i 238) 384 480 (by decide +kernel)
theorem orb_238_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 238 = true :=
  VSym.of_range' (f := fun i => d.orb i 238) 480 576 (by decide +kernel)
theorem orb_238_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 238 = true :=
  VSym.of_range' (f := fun i => d.orb i 238) 576 672 (by decide +kernel)
theorem orb_238_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 238 = true :=
  VSym.of_range' (f := fun i => d.orb i 238) 672 687 (by decide +kernel)
theorem orb_239_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 239 = true :=
  VSym.of_range' (f := fun i => d.orb i 239) 0 96 (by decide +kernel)
theorem orb_239_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 239 = true :=
  VSym.of_range' (f := fun i => d.orb i 239) 96 192 (by decide +kernel)
theorem orb_239_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 239 = true :=
  VSym.of_range' (f := fun i => d.orb i 239) 192 288 (by decide +kernel)
theorem orb_239_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 239 = true :=
  VSym.of_range' (f := fun i => d.orb i 239) 288 384 (by decide +kernel)
theorem orb_239_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 239 = true :=
  VSym.of_range' (f := fun i => d.orb i 239) 384 480 (by decide +kernel)
theorem orb_239_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 239 = true :=
  VSym.of_range' (f := fun i => d.orb i 239) 480 576 (by decide +kernel)
theorem orb_239_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 239 = true :=
  VSym.of_range' (f := fun i => d.orb i 239) 576 672 (by decide +kernel)
theorem orb_239_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 239 = true :=
  VSym.of_range' (f := fun i => d.orb i 239) 672 687 (by decide +kernel)
theorem orb_240_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 240 = true :=
  VSym.of_range' (f := fun i => d.orb i 240) 0 96 (by decide +kernel)
theorem orb_240_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 240 = true :=
  VSym.of_range' (f := fun i => d.orb i 240) 96 192 (by decide +kernel)
theorem orb_240_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 240 = true :=
  VSym.of_range' (f := fun i => d.orb i 240) 192 288 (by decide +kernel)
theorem orb_240_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 240 = true :=
  VSym.of_range' (f := fun i => d.orb i 240) 288 384 (by decide +kernel)
theorem orb_240_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 240 = true :=
  VSym.of_range' (f := fun i => d.orb i 240) 384 480 (by decide +kernel)
theorem orb_240_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 240 = true :=
  VSym.of_range' (f := fun i => d.orb i 240) 480 576 (by decide +kernel)
theorem orb_240_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 240 = true :=
  VSym.of_range' (f := fun i => d.orb i 240) 576 672 (by decide +kernel)
theorem orb_240_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 240 = true :=
  VSym.of_range' (f := fun i => d.orb i 240) 672 687 (by decide +kernel)
theorem orb_241_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 241 = true :=
  VSym.of_range' (f := fun i => d.orb i 241) 0 96 (by decide +kernel)
theorem orb_241_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 241 = true :=
  VSym.of_range' (f := fun i => d.orb i 241) 96 192 (by decide +kernel)
theorem orb_241_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 241 = true :=
  VSym.of_range' (f := fun i => d.orb i 241) 192 288 (by decide +kernel)
theorem orb_241_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 241 = true :=
  VSym.of_range' (f := fun i => d.orb i 241) 288 384 (by decide +kernel)
theorem orb_241_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 241 = true :=
  VSym.of_range' (f := fun i => d.orb i 241) 384 480 (by decide +kernel)
theorem orb_241_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 241 = true :=
  VSym.of_range' (f := fun i => d.orb i 241) 480 576 (by decide +kernel)
theorem orb_241_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 241 = true :=
  VSym.of_range' (f := fun i => d.orb i 241) 576 672 (by decide +kernel)
theorem orb_241_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 241 = true :=
  VSym.of_range' (f := fun i => d.orb i 241) 672 687 (by decide +kernel)
theorem orb_242_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 242 = true :=
  VSym.of_range' (f := fun i => d.orb i 242) 0 96 (by decide +kernel)
theorem orb_242_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 242 = true :=
  VSym.of_range' (f := fun i => d.orb i 242) 96 192 (by decide +kernel)
theorem orb_242_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 242 = true :=
  VSym.of_range' (f := fun i => d.orb i 242) 192 288 (by decide +kernel)
theorem orb_242_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 242 = true :=
  VSym.of_range' (f := fun i => d.orb i 242) 288 384 (by decide +kernel)
theorem orb_242_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 242 = true :=
  VSym.of_range' (f := fun i => d.orb i 242) 384 480 (by decide +kernel)
theorem orb_242_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 242 = true :=
  VSym.of_range' (f := fun i => d.orb i 242) 480 576 (by decide +kernel)
theorem orb_242_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 242 = true :=
  VSym.of_range' (f := fun i => d.orb i 242) 576 672 (by decide +kernel)
theorem orb_242_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 242 = true :=
  VSym.of_range' (f := fun i => d.orb i 242) 672 687 (by decide +kernel)
end VSym7
