import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 414..422. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_414_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 414 = true :=
  VSym.of_range' (f := fun i => d.orb i 414) 0 96 (by decide +kernel)
theorem orb_414_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 414 = true :=
  VSym.of_range' (f := fun i => d.orb i 414) 96 192 (by decide +kernel)
theorem orb_414_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 414 = true :=
  VSym.of_range' (f := fun i => d.orb i 414) 192 288 (by decide +kernel)
theorem orb_414_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 414 = true :=
  VSym.of_range' (f := fun i => d.orb i 414) 288 384 (by decide +kernel)
theorem orb_414_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 414 = true :=
  VSym.of_range' (f := fun i => d.orb i 414) 384 480 (by decide +kernel)
theorem orb_414_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 414 = true :=
  VSym.of_range' (f := fun i => d.orb i 414) 480 576 (by decide +kernel)
theorem orb_414_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 414 = true :=
  VSym.of_range' (f := fun i => d.orb i 414) 576 672 (by decide +kernel)
theorem orb_414_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 414 = true :=
  VSym.of_range' (f := fun i => d.orb i 414) 672 687 (by decide +kernel)
theorem orb_415_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 415 = true :=
  VSym.of_range' (f := fun i => d.orb i 415) 0 96 (by decide +kernel)
theorem orb_415_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 415 = true :=
  VSym.of_range' (f := fun i => d.orb i 415) 96 192 (by decide +kernel)
theorem orb_415_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 415 = true :=
  VSym.of_range' (f := fun i => d.orb i 415) 192 288 (by decide +kernel)
theorem orb_415_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 415 = true :=
  VSym.of_range' (f := fun i => d.orb i 415) 288 384 (by decide +kernel)
theorem orb_415_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 415 = true :=
  VSym.of_range' (f := fun i => d.orb i 415) 384 480 (by decide +kernel)
theorem orb_415_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 415 = true :=
  VSym.of_range' (f := fun i => d.orb i 415) 480 576 (by decide +kernel)
theorem orb_415_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 415 = true :=
  VSym.of_range' (f := fun i => d.orb i 415) 576 672 (by decide +kernel)
theorem orb_415_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 415 = true :=
  VSym.of_range' (f := fun i => d.orb i 415) 672 687 (by decide +kernel)
theorem orb_416_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 416 = true :=
  VSym.of_range' (f := fun i => d.orb i 416) 0 96 (by decide +kernel)
theorem orb_416_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 416 = true :=
  VSym.of_range' (f := fun i => d.orb i 416) 96 192 (by decide +kernel)
theorem orb_416_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 416 = true :=
  VSym.of_range' (f := fun i => d.orb i 416) 192 288 (by decide +kernel)
theorem orb_416_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 416 = true :=
  VSym.of_range' (f := fun i => d.orb i 416) 288 384 (by decide +kernel)
theorem orb_416_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 416 = true :=
  VSym.of_range' (f := fun i => d.orb i 416) 384 480 (by decide +kernel)
theorem orb_416_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 416 = true :=
  VSym.of_range' (f := fun i => d.orb i 416) 480 576 (by decide +kernel)
theorem orb_416_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 416 = true :=
  VSym.of_range' (f := fun i => d.orb i 416) 576 672 (by decide +kernel)
theorem orb_416_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 416 = true :=
  VSym.of_range' (f := fun i => d.orb i 416) 672 687 (by decide +kernel)
theorem orb_417_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 417 = true :=
  VSym.of_range' (f := fun i => d.orb i 417) 0 96 (by decide +kernel)
theorem orb_417_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 417 = true :=
  VSym.of_range' (f := fun i => d.orb i 417) 96 192 (by decide +kernel)
theorem orb_417_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 417 = true :=
  VSym.of_range' (f := fun i => d.orb i 417) 192 288 (by decide +kernel)
theorem orb_417_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 417 = true :=
  VSym.of_range' (f := fun i => d.orb i 417) 288 384 (by decide +kernel)
theorem orb_417_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 417 = true :=
  VSym.of_range' (f := fun i => d.orb i 417) 384 480 (by decide +kernel)
theorem orb_417_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 417 = true :=
  VSym.of_range' (f := fun i => d.orb i 417) 480 576 (by decide +kernel)
theorem orb_417_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 417 = true :=
  VSym.of_range' (f := fun i => d.orb i 417) 576 672 (by decide +kernel)
theorem orb_417_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 417 = true :=
  VSym.of_range' (f := fun i => d.orb i 417) 672 687 (by decide +kernel)
theorem orb_418_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 418 = true :=
  VSym.of_range' (f := fun i => d.orb i 418) 0 96 (by decide +kernel)
theorem orb_418_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 418 = true :=
  VSym.of_range' (f := fun i => d.orb i 418) 96 192 (by decide +kernel)
theorem orb_418_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 418 = true :=
  VSym.of_range' (f := fun i => d.orb i 418) 192 288 (by decide +kernel)
theorem orb_418_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 418 = true :=
  VSym.of_range' (f := fun i => d.orb i 418) 288 384 (by decide +kernel)
theorem orb_418_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 418 = true :=
  VSym.of_range' (f := fun i => d.orb i 418) 384 480 (by decide +kernel)
theorem orb_418_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 418 = true :=
  VSym.of_range' (f := fun i => d.orb i 418) 480 576 (by decide +kernel)
theorem orb_418_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 418 = true :=
  VSym.of_range' (f := fun i => d.orb i 418) 576 672 (by decide +kernel)
theorem orb_418_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 418 = true :=
  VSym.of_range' (f := fun i => d.orb i 418) 672 687 (by decide +kernel)
theorem orb_419_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 419 = true :=
  VSym.of_range' (f := fun i => d.orb i 419) 0 96 (by decide +kernel)
theorem orb_419_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 419 = true :=
  VSym.of_range' (f := fun i => d.orb i 419) 96 192 (by decide +kernel)
theorem orb_419_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 419 = true :=
  VSym.of_range' (f := fun i => d.orb i 419) 192 288 (by decide +kernel)
theorem orb_419_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 419 = true :=
  VSym.of_range' (f := fun i => d.orb i 419) 288 384 (by decide +kernel)
theorem orb_419_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 419 = true :=
  VSym.of_range' (f := fun i => d.orb i 419) 384 480 (by decide +kernel)
theorem orb_419_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 419 = true :=
  VSym.of_range' (f := fun i => d.orb i 419) 480 576 (by decide +kernel)
theorem orb_419_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 419 = true :=
  VSym.of_range' (f := fun i => d.orb i 419) 576 672 (by decide +kernel)
theorem orb_419_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 419 = true :=
  VSym.of_range' (f := fun i => d.orb i 419) 672 687 (by decide +kernel)
theorem orb_420_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 420 = true :=
  VSym.of_range' (f := fun i => d.orb i 420) 0 96 (by decide +kernel)
theorem orb_420_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 420 = true :=
  VSym.of_range' (f := fun i => d.orb i 420) 96 192 (by decide +kernel)
theorem orb_420_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 420 = true :=
  VSym.of_range' (f := fun i => d.orb i 420) 192 288 (by decide +kernel)
theorem orb_420_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 420 = true :=
  VSym.of_range' (f := fun i => d.orb i 420) 288 384 (by decide +kernel)
theorem orb_420_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 420 = true :=
  VSym.of_range' (f := fun i => d.orb i 420) 384 480 (by decide +kernel)
theorem orb_420_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 420 = true :=
  VSym.of_range' (f := fun i => d.orb i 420) 480 576 (by decide +kernel)
theorem orb_420_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 420 = true :=
  VSym.of_range' (f := fun i => d.orb i 420) 576 672 (by decide +kernel)
theorem orb_420_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 420 = true :=
  VSym.of_range' (f := fun i => d.orb i 420) 672 687 (by decide +kernel)
theorem orb_421_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 421 = true :=
  VSym.of_range' (f := fun i => d.orb i 421) 0 96 (by decide +kernel)
theorem orb_421_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 421 = true :=
  VSym.of_range' (f := fun i => d.orb i 421) 96 192 (by decide +kernel)
theorem orb_421_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 421 = true :=
  VSym.of_range' (f := fun i => d.orb i 421) 192 288 (by decide +kernel)
theorem orb_421_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 421 = true :=
  VSym.of_range' (f := fun i => d.orb i 421) 288 384 (by decide +kernel)
theorem orb_421_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 421 = true :=
  VSym.of_range' (f := fun i => d.orb i 421) 384 480 (by decide +kernel)
theorem orb_421_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 421 = true :=
  VSym.of_range' (f := fun i => d.orb i 421) 480 576 (by decide +kernel)
theorem orb_421_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 421 = true :=
  VSym.of_range' (f := fun i => d.orb i 421) 576 672 (by decide +kernel)
theorem orb_421_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 421 = true :=
  VSym.of_range' (f := fun i => d.orb i 421) 672 687 (by decide +kernel)
theorem orb_422_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 422 = true :=
  VSym.of_range' (f := fun i => d.orb i 422) 0 96 (by decide +kernel)
theorem orb_422_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 422 = true :=
  VSym.of_range' (f := fun i => d.orb i 422) 96 192 (by decide +kernel)
theorem orb_422_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 422 = true :=
  VSym.of_range' (f := fun i => d.orb i 422) 192 288 (by decide +kernel)
theorem orb_422_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 422 = true :=
  VSym.of_range' (f := fun i => d.orb i 422) 288 384 (by decide +kernel)
theorem orb_422_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 422 = true :=
  VSym.of_range' (f := fun i => d.orb i 422) 384 480 (by decide +kernel)
theorem orb_422_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 422 = true :=
  VSym.of_range' (f := fun i => d.orb i 422) 480 576 (by decide +kernel)
theorem orb_422_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 422 = true :=
  VSym.of_range' (f := fun i => d.orb i 422) 576 672 (by decide +kernel)
theorem orb_422_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 422 = true :=
  VSym.of_range' (f := fun i => d.orb i 422) 672 687 (by decide +kernel)
end VSym7
