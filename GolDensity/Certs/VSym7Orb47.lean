import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 423..431. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_423_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 423 = true :=
  VSym.of_range' (f := fun i => d.orb i 423) 0 96 (by decide +kernel)
theorem orb_423_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 423 = true :=
  VSym.of_range' (f := fun i => d.orb i 423) 96 192 (by decide +kernel)
theorem orb_423_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 423 = true :=
  VSym.of_range' (f := fun i => d.orb i 423) 192 288 (by decide +kernel)
theorem orb_423_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 423 = true :=
  VSym.of_range' (f := fun i => d.orb i 423) 288 384 (by decide +kernel)
theorem orb_423_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 423 = true :=
  VSym.of_range' (f := fun i => d.orb i 423) 384 480 (by decide +kernel)
theorem orb_423_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 423 = true :=
  VSym.of_range' (f := fun i => d.orb i 423) 480 576 (by decide +kernel)
theorem orb_423_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 423 = true :=
  VSym.of_range' (f := fun i => d.orb i 423) 576 672 (by decide +kernel)
theorem orb_423_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 423 = true :=
  VSym.of_range' (f := fun i => d.orb i 423) 672 687 (by decide +kernel)
theorem orb_424_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 424 = true :=
  VSym.of_range' (f := fun i => d.orb i 424) 0 96 (by decide +kernel)
theorem orb_424_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 424 = true :=
  VSym.of_range' (f := fun i => d.orb i 424) 96 192 (by decide +kernel)
theorem orb_424_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 424 = true :=
  VSym.of_range' (f := fun i => d.orb i 424) 192 288 (by decide +kernel)
theorem orb_424_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 424 = true :=
  VSym.of_range' (f := fun i => d.orb i 424) 288 384 (by decide +kernel)
theorem orb_424_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 424 = true :=
  VSym.of_range' (f := fun i => d.orb i 424) 384 480 (by decide +kernel)
theorem orb_424_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 424 = true :=
  VSym.of_range' (f := fun i => d.orb i 424) 480 576 (by decide +kernel)
theorem orb_424_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 424 = true :=
  VSym.of_range' (f := fun i => d.orb i 424) 576 672 (by decide +kernel)
theorem orb_424_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 424 = true :=
  VSym.of_range' (f := fun i => d.orb i 424) 672 687 (by decide +kernel)
theorem orb_425_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 425 = true :=
  VSym.of_range' (f := fun i => d.orb i 425) 0 96 (by decide +kernel)
theorem orb_425_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 425 = true :=
  VSym.of_range' (f := fun i => d.orb i 425) 96 192 (by decide +kernel)
theorem orb_425_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 425 = true :=
  VSym.of_range' (f := fun i => d.orb i 425) 192 288 (by decide +kernel)
theorem orb_425_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 425 = true :=
  VSym.of_range' (f := fun i => d.orb i 425) 288 384 (by decide +kernel)
theorem orb_425_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 425 = true :=
  VSym.of_range' (f := fun i => d.orb i 425) 384 480 (by decide +kernel)
theorem orb_425_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 425 = true :=
  VSym.of_range' (f := fun i => d.orb i 425) 480 576 (by decide +kernel)
theorem orb_425_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 425 = true :=
  VSym.of_range' (f := fun i => d.orb i 425) 576 672 (by decide +kernel)
theorem orb_425_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 425 = true :=
  VSym.of_range' (f := fun i => d.orb i 425) 672 687 (by decide +kernel)
theorem orb_426_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 426 = true :=
  VSym.of_range' (f := fun i => d.orb i 426) 0 96 (by decide +kernel)
theorem orb_426_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 426 = true :=
  VSym.of_range' (f := fun i => d.orb i 426) 96 192 (by decide +kernel)
theorem orb_426_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 426 = true :=
  VSym.of_range' (f := fun i => d.orb i 426) 192 288 (by decide +kernel)
theorem orb_426_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 426 = true :=
  VSym.of_range' (f := fun i => d.orb i 426) 288 384 (by decide +kernel)
theorem orb_426_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 426 = true :=
  VSym.of_range' (f := fun i => d.orb i 426) 384 480 (by decide +kernel)
theorem orb_426_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 426 = true :=
  VSym.of_range' (f := fun i => d.orb i 426) 480 576 (by decide +kernel)
theorem orb_426_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 426 = true :=
  VSym.of_range' (f := fun i => d.orb i 426) 576 672 (by decide +kernel)
theorem orb_426_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 426 = true :=
  VSym.of_range' (f := fun i => d.orb i 426) 672 687 (by decide +kernel)
theorem orb_427_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 427 = true :=
  VSym.of_range' (f := fun i => d.orb i 427) 0 96 (by decide +kernel)
theorem orb_427_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 427 = true :=
  VSym.of_range' (f := fun i => d.orb i 427) 96 192 (by decide +kernel)
theorem orb_427_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 427 = true :=
  VSym.of_range' (f := fun i => d.orb i 427) 192 288 (by decide +kernel)
theorem orb_427_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 427 = true :=
  VSym.of_range' (f := fun i => d.orb i 427) 288 384 (by decide +kernel)
theorem orb_427_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 427 = true :=
  VSym.of_range' (f := fun i => d.orb i 427) 384 480 (by decide +kernel)
theorem orb_427_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 427 = true :=
  VSym.of_range' (f := fun i => d.orb i 427) 480 576 (by decide +kernel)
theorem orb_427_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 427 = true :=
  VSym.of_range' (f := fun i => d.orb i 427) 576 672 (by decide +kernel)
theorem orb_427_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 427 = true :=
  VSym.of_range' (f := fun i => d.orb i 427) 672 687 (by decide +kernel)
theorem orb_428_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 428 = true :=
  VSym.of_range' (f := fun i => d.orb i 428) 0 96 (by decide +kernel)
theorem orb_428_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 428 = true :=
  VSym.of_range' (f := fun i => d.orb i 428) 96 192 (by decide +kernel)
theorem orb_428_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 428 = true :=
  VSym.of_range' (f := fun i => d.orb i 428) 192 288 (by decide +kernel)
theorem orb_428_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 428 = true :=
  VSym.of_range' (f := fun i => d.orb i 428) 288 384 (by decide +kernel)
theorem orb_428_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 428 = true :=
  VSym.of_range' (f := fun i => d.orb i 428) 384 480 (by decide +kernel)
theorem orb_428_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 428 = true :=
  VSym.of_range' (f := fun i => d.orb i 428) 480 576 (by decide +kernel)
theorem orb_428_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 428 = true :=
  VSym.of_range' (f := fun i => d.orb i 428) 576 672 (by decide +kernel)
theorem orb_428_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 428 = true :=
  VSym.of_range' (f := fun i => d.orb i 428) 672 687 (by decide +kernel)
theorem orb_429_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 429 = true :=
  VSym.of_range' (f := fun i => d.orb i 429) 0 96 (by decide +kernel)
theorem orb_429_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 429 = true :=
  VSym.of_range' (f := fun i => d.orb i 429) 96 192 (by decide +kernel)
theorem orb_429_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 429 = true :=
  VSym.of_range' (f := fun i => d.orb i 429) 192 288 (by decide +kernel)
theorem orb_429_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 429 = true :=
  VSym.of_range' (f := fun i => d.orb i 429) 288 384 (by decide +kernel)
theorem orb_429_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 429 = true :=
  VSym.of_range' (f := fun i => d.orb i 429) 384 480 (by decide +kernel)
theorem orb_429_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 429 = true :=
  VSym.of_range' (f := fun i => d.orb i 429) 480 576 (by decide +kernel)
theorem orb_429_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 429 = true :=
  VSym.of_range' (f := fun i => d.orb i 429) 576 672 (by decide +kernel)
theorem orb_429_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 429 = true :=
  VSym.of_range' (f := fun i => d.orb i 429) 672 687 (by decide +kernel)
theorem orb_430_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 430 = true :=
  VSym.of_range' (f := fun i => d.orb i 430) 0 96 (by decide +kernel)
theorem orb_430_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 430 = true :=
  VSym.of_range' (f := fun i => d.orb i 430) 96 192 (by decide +kernel)
theorem orb_430_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 430 = true :=
  VSym.of_range' (f := fun i => d.orb i 430) 192 288 (by decide +kernel)
theorem orb_430_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 430 = true :=
  VSym.of_range' (f := fun i => d.orb i 430) 288 384 (by decide +kernel)
theorem orb_430_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 430 = true :=
  VSym.of_range' (f := fun i => d.orb i 430) 384 480 (by decide +kernel)
theorem orb_430_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 430 = true :=
  VSym.of_range' (f := fun i => d.orb i 430) 480 576 (by decide +kernel)
theorem orb_430_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 430 = true :=
  VSym.of_range' (f := fun i => d.orb i 430) 576 672 (by decide +kernel)
theorem orb_430_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 430 = true :=
  VSym.of_range' (f := fun i => d.orb i 430) 672 687 (by decide +kernel)
theorem orb_431_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 431 = true :=
  VSym.of_range' (f := fun i => d.orb i 431) 0 96 (by decide +kernel)
theorem orb_431_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 431 = true :=
  VSym.of_range' (f := fun i => d.orb i 431) 96 192 (by decide +kernel)
theorem orb_431_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 431 = true :=
  VSym.of_range' (f := fun i => d.orb i 431) 192 288 (by decide +kernel)
theorem orb_431_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 431 = true :=
  VSym.of_range' (f := fun i => d.orb i 431) 288 384 (by decide +kernel)
theorem orb_431_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 431 = true :=
  VSym.of_range' (f := fun i => d.orb i 431) 384 480 (by decide +kernel)
theorem orb_431_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 431 = true :=
  VSym.of_range' (f := fun i => d.orb i 431) 480 576 (by decide +kernel)
theorem orb_431_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 431 = true :=
  VSym.of_range' (f := fun i => d.orb i 431) 576 672 (by decide +kernel)
theorem orb_431_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 431 = true :=
  VSym.of_range' (f := fun i => d.orb i 431) 672 687 (by decide +kernel)
end VSym7
