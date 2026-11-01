# Task: Prove and formalize the Game of Life oscillator density conjecture in Lean 4

## Goal
Produce a Lean 4 + Mathlib proof, with no `sorry` and no non-standard axioms, of the
theorem `oscillator_density` stated below. In words: for every period p ≥ 1, every
Game of Life configuration on ℤ² that returns to itself after p steps has density at
most 1/2, averaged over its p phases and measured uniformly over all large boxes
(upper Banach density). If the full theorem is out of reach, complete as many
milestones as possible and report exactly what was proved.

## Background (verify before starting)
- p = 1 (still lifes) is proved: N. D. Elkies, "The still-Life density problem and its
  generalizations", arXiv:math/9905194. He proves more: if every live cell has at most
  3 live neighbours, the density is at most 1/2.
- General p is open. Reported upper bounds: 8/13 (1992), 17/28 (Dec 2023),
  1176/2087 ≈ 0.5634 (K. Amling, Jan 2024).
  Sources: LifeWiki "Problem" page; ConwayLife forum thread "Unproven conjectures".
- The bound is sharp: the vertical stripes {(i, j) : i even} are a still life of density 1/2.
- Individual phases can exceed 1/2 (Elkies gives a period-6 oscillator with phases of
  density 3/4), so averaging over phases is essential.
- Finite oscillators trivially have density → 0; the content is in infinite configurations.

FIRST: check the sources above for progress after January 2024. Report the current best
bound, its author and its proof method before starting any work.

## Fixed definitions (do not modify)
```lean
import Mathlib

/-- A Game of Life configuration on ℤ²; `true` = live. -/
abbrev Config := ℤ × ℤ → Bool

/-- The eight Moore-neighbourhood offsets. -/
def offsets : Finset (ℤ × ℤ) :=
  (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).erase (0, 0)

/-- Number of live neighbours of `v`. -/
def liveNeighbors (x : Config) (v : ℤ × ℤ) : ℕ :=
  (offsets.filter (fun d => x (v + d) = true)).card

/-- One step of Conway's Game of Life, rule B3/S23. -/
def life (x : Config) : Config := fun v =>
  let k := liveNeighbors x v
  if x v then (k == 2 || k == 3) else k == 3

/-- The n × n box with lower-left corner `v`. -/
def box (v : ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico v.1 (v.1 + (n : ℤ)) ×ˢ Finset.Ico v.2 (v.2 + (n : ℤ))

/-- Number of live cells of `x` in `S`. -/
def liveCount (x : Config) (S : Finset (ℤ × ℤ)) : ℕ :=
  (S.filter (fun v => x v = true)).card

/-- Density of live cells in `box v n`, averaged over the phases
    `x, life x, …, life^[p-1] x`. -/
noncomputable def phaseAvgDensity (x : Config) (p : ℕ) (v : ℤ × ℤ) (n : ℕ) : ℝ :=
  (∑ t ∈ Finset.range p, (liveCount (life^[t] x) (box v n) : ℝ)) / ((p : ℝ) * (n : ℝ) ^ 2)
```

## Target theorem (statement must not be modified)
```lean
theorem oscillator_density (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε
```

Auxiliary definitions and reformulations are allowed. If you use a reformulation,
prove its equivalence to the target in Lean. If you believe a fixed definition is wrong
(it does not implement B3/S23, or does not capture the intended density), stop and
report it. Never change a definition silently.

## Milestones and acceptance criteria
M0. Sanity checks. All definitions compile, and you prove:
    - `life stripes = stripes`, where `stripes v = (v.1 % 2 == 0)`.
    - `phaseAvgDensity stripes 1 (0, 0) (2 * m) = 1 / 2` for every m ≥ 1.
    - A horizontal 3-cell blinker `b` satisfies `life (life b) = b ∧ life b ≠ b`.

M1. Elkies' theorem, then the p = 1 case of `oscillator_density` as a corollary:
```lean
theorem elkies_density (x : Config)
    (hx : ∀ v, x v = true → liveNeighbors x v ≤ 3) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 + ε
```

M2. The certificate framework below, with its soundness theorem proved once,
    generically, for every certificate.

M3. A Lean-checked certificate reproducing a known bound (c ≤ 8/13). Then attempt to
    match or beat the current record.

M4. A certificate with c = 1/2, hence `oscillator_density`. Any other complete Lean
    proof is equally acceptable.

M5 (optional; status unknown, check the literature). For p = 2, does each phase
    separately have density ≤ 1/2? (Question posed by Elkies.)

Proving the theorem for finitely many specific p, or only for spatially periodic x,
is a partial result. Label it as such.

## Suggested method: local weighting certificates
Space-time lift. For x with life^[p] x = x, define y : ℤ² × ℤ → Bool by
y(v, t) = (life^[t mod p] x) v. Then y(·, t+1) = life(y(·, t)) for all t ∈ ℤ, and
p · n² · phaseAvgDensity x p v n = #{live points of y in box v n × [0, p)}.

Admissible patterns. Fix a window W = [0,a)² × [0,T). A pattern P : W → Bool is
admissible if P(u, s+1) agrees with the B3/S23 rule applied to layer s of P, at every
(u, s) where u's 3×3 neighbourhood × {s} and (u, s+1) both lie in W. Every translate of
every such y, restricted to W, is admissible.

Certificate. It consists of:
- a rational c;
- a sub-window W' with W' + e_i ⊆ W for e_1 = (1,0,0), e_2 = (0,1,0), e_3 = (0,0,1);
- functions h_1, h_2, h_3 : (W' → Bool) → ℚ;

such that for every admissible P on W:

    P(0) + Σ_{i=1}^{3} [ h_i(w ↦ P(w + e_i) on W') − h_i(P|_{W'}) ] ≤ c.

Soundness (to prove in Lean). Sum this inequality over all window positions in
box v n × [0, p):
- the h_1 and h_2 terms telescope along lines, leaving boundary terms;
- the h_3 terms cancel exactly, because y is p-periodic in time.

Hence phaseAvgDensity x p v n ≤ c + 4M/n, where M = max |h_1|, |h_2|. This holds
uniformly in p, x and v. You may generalize the framework (several windows, other
weightings) as long as soundness is proved in Lean.

Finding and checking certificates.
- Finding: enumerate admissible patterns, reduced by the symmetries of the square, and
  solve the LP in (c, h_1, h_2, h_3) with an exact rational LP solver, or solve in
  floating point and then rationalize and re-verify.
- Checking: implement a checker in Lean, prove it correct, and run it on the certificate
  data by proof by reflection.
- Size: the admissible-pattern count grows roughly like 2^(a²T), so keep W' small and
  consider column-by-column (transfer-matrix style) checking.

Caveats you must account for:
(a) A certificate proves a STRONGER statement. It bounds the space-time density of every
    bi-infinite orbit, not only periodic ones; periodicity is used only to cancel the
    time boundary terms. If that stronger statement fails at 1/2, no certificate with
    c = 1/2 exists, and a proof must use periodicity non-locally. If the LP values
    level off above 1/2, look for an explicit bi-infinite orbit with density > 1/2 and
    report it.
(b) A sequence of certificates with c → 1/2 is not a proof. It becomes one only if the
    certificates come from a uniform construction that is itself proved in Lean.

## Rules
- Lean 4 with a recent Mathlib release. Record the exact versions (lean-toolchain,
  lake-manifest). `lake build` must succeed from a clean checkout.
- No `sorry`, `admit`, or new `axiom`. `#print axioms oscillator_density` must list
  only `propext`, `Classical.choice` and `Quot.sound`.
- Avoid `native_decide`, which adds `Lean.ofReduceBool` and trusts the compiler. Use
  reflection with a verified checker evaluated by the kernel. If kernel evaluation is
  truly infeasible, `native_decide` may be used in one isolated, clearly marked lemma,
  and the result must be reported as conditional on it.
- External tools (Python, LP or SAT solvers) may be used for search only. Their outputs
  enter Lean as data and are checked there.
- Never claim the conjecture is proved unless `oscillator_density` compiles under these
  rules. State partial results exactly.

## Final report
1. Literature status found: best prior bound, author, date, method, links.
2. Milestones completed, with the exact Lean statements proved and the
   `#print axioms` output for each.
3. Best certified constant c, window sizes, number of admissible patterns, and
   checking time.
4. If stuck above 1/2: a table of LP values against window size, and any evidence
   about caveat (a).
5. Repository layout and build instructions.
