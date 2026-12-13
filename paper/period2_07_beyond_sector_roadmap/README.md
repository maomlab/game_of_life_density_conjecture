
# Beyond the sector — roadmap summary (12 Dec 2026)

## Prompt with Opus 5.5 Extra Effort

Ok I've taken the above guidance an used it to develop and progress a new ROADMAP captured in (https://github.com/maomlab/game_of_life_density_conjecture).
Based on this guidance, the main LLM agent has optimized the sector theorems to be more efficient, and have been able to prove the A3 sector theorem. The plan was that once this was achieved, then since these classes were in some sense hard/obstructions, that the rest may be more easily handled. The above roadmap suggested some strategies to try. However the main LLM may have tried some of these ideas gathered evidence as to the nature of the rest of the classes not covered in the A3 sector theorem, and has so far found them not as easy to handle. 

Given the recent progress, can you please provide guidance on directions to include on the roadmap? Are there ways to continue to generalize the strategies for the A3 sector theorem to handle larger and larger sets? Are there theoretical approaches to try to bound and handle the remaining classes that hasn't yet been tried? Or new theoretical and practical ideas to consider?

Again, please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.

############################

Written against maomlab/game_of_life_density_conjecture at commit efee692. The full manuscript (22 pp.) was delivered in chat as `period2_beyond_sector_roadmap.pdf/.tex`.

## Status it starts from
- **A3 certificate:** A3 (162 classes) is exact at depth 4 × AC{5555, aaaa}.
  - K = 3.66M states; 1.49e9 product edges.
  - Solved by eps3 on one H200 in 2.3 h.
- **Y⋆:** Y⋆ (165 classes = A3 + 09d4e + 019ad, 02699, 08fa3) is exact. Its Lean chain (units 104–107) is running.
- **Spectrum inside Y⋆:**
  - 134 ground-state classes have κ = 0.
  - 31 classes have κ > 0.
  - κ_69(09d4e) = 1/2, two-sided.
- **Outside classes one at a time:** each of the 2,938 outside classes has frequency 0 next to Y⋆. The depth-3 filter counts are 468, 13, 4, 0.
- **Outside classes together:** defects cooperate.
  - 239 outside classes stay on cycles at depth 2.
  - The joint skeleton grows 35k → 1.37M states from depth 1 to depth 2.
  - The 239 alone have no wide strips.
  - There are 26 minimal families at depth 3.
  - 0064b+0385c is genuine but costly.

## Main proposals
1. **Sieve, with rigorous statements.**
   - Classes off the cycles of a sound product occur at most M times per row and per column.
   - The iterated core has a bound B per row and column.
   - Core-reduction theorem: a certificate for a superset of the core proves the whole sector.
   - This gives the one-defect theorem (Y⋆ ∪ {c} for every outside c) and a k-defect hierarchy as milestones.
2. **Two-tier certificates with a frozen sector tier.**
   - The reset skeleton restarts at the start state where the sector extension fails, times a localized pruning tier.
   - The excursion decomposition theorem: the full certificate exists iff the excursion LP (h0 and φ0 fixed on the sector part) is feasible.
   - The LP splits for separated families.
   - Peierls form via a bonus.
3. **Symmetrization of the dual.**
   - Certifying χ + Σ_g(ψ_g − ψ_g∘g) for g ∈ {90° rotation, horizontal reflection} is sound.
   - The dual admits only fakes with window statistics invariant under rotation and reflection.
   - It targets the "vertical" fakes (0caed, 03512) that needed depth 5.
   - Cost: one LP column per window.
4. **Theory.**
   - Peierls condition for period two: density ≤ 1/2 − (κ/2)·f_{not ground-state} with κ > 0.
   - Thinness lemma: an acyclic defect-only product implies no thick defect blocks.
   - HB on vertical strips equals the open-strip bound λ(w) = 1.
   - Context from Pirogov–Sinai (finitely many ground states) vs Bricmont–Slawny (dominant ground states).
   - 2D shift-of-finite-type complexity (Hochman–Meyerovitch; Gayral–Sablik–Taati; Barbieri et al.) means progress rests on the structure found here.

## Task IDs
- **R.1:** window-statistics asymmetry of the decoded fakes (free).
- **P.1:** submit units 111 and 112.
- **G.1:** full-set core at depths 1 and 2 (bigmem).
- **R.2 / R.3:** symmetrized LP tests.
- **T.1:** two-tier pilot.
- **P.3:** family taxonomy.
- **T.2:** family-by-family excursion LPs.
- **P.2:** two-sided κ.
- **G.2 / L.1:** Lean sieve, gluing and symmetrized strip bound.
- **P.4:** falsification searches.

## Conjectures
- Peierls condition for period two.
- Ground-state alphabet = the 134 classes.
- Thin defects: the depth-2 product of core_2(W) \ Y⋆ is acyclic.
- Frozen-sector feasibility for the 26 families.
- Symmetrization replaces depth: 69+0caed and 69+03512 at depth 4; the 69 at depth (3,3).

## References added
- Peierls (1936).
- Bricmont–Kuroda–Lebowitz (J. Stat. Phys. 1983).
- Bricmont–Slawny (J. Stat. Phys. 1989).
- Hochman–Meyerovitch (Ann. Math. 2010).
- Gayral–Sablik–Taati (Nonlinearity 2025).
- Barbieri–Bissacot–Dalle Vedove–Thieullen (Adv. Math. 2024).
- Chazottes–Hochman (CMP 2010).
- Benders (1962).
