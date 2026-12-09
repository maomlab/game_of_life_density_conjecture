# From sectors to the plane — roadmap summary (8 Dec 2026)

## Prompting Opus 5.5
Ok I've taken the above guidance an used it to develop and progress a new ROADMAP captured in (https://github.com/maomlab/game_of_life_density_conjecture).

I believe some of the suggested ideas have been explored or implemented, but it is not clear to me that all of them have. Can you please check if they have been fully considered?

The big progress is that it has been able to certify and lean prove not the S69 sector density 1/2 theorem, and while the full A3 theorem is not yet proven, it has made progress in incrementally adding additional classes (currently up to  134)  towards the full A3 set. It seems that in the current approach adding certain combinations of classes greatly increases the number of skeletons beyond 100k and the LP takes quite a while, and the exact rounding can sometimes get stuck. Different warm starting approaches help, and this has made it feasible to continue to make progress. While it looks like there are not any identified obstructions to obtaining the full A3 theorem, without additional optimizations the computational cost may be difficult given the current resources.

Additionally, there has been substantial progress on M.3, where currently "Pair-band search: at period 90; two more genuine bands raise coverage to 38,228 of 41,684 tight edges."

What I would like to explore here is
 1) if there are opportunities make the computation more efficient on the current efforts towards the sector theorem and M.3
 2) provide better context for where we are in the proof, in the above roadmap, the explation for the max-plus formulation and M.3. are too condensed for me to follow, so please elaborate with clearer more elementry exposition. Please include clear examples and figures where it makes sense. Further, clarify what remains to be shown? Is there a strategy for finding how to add additional candidate sectors, and will this converge to a proof if the theorem is true? or will it be clear that it is not progressing to a proof?
 3) Are there new theoretical insights that can guide the proof strategy?

Again, please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.


##################

Written against maomlab/game_of_life_density_conjecture at commit 8395b4a. The full manuscript (32 pp., `period2_sectors_roadmap.pdf/.tex`) was delivered in chat. This doc records what it concluded.

## Status
- Sector theorems are proved in Lean for 69, 111, 123, 128 and 134 classes. All use exact regular certificates on the depth-4 extension skeleton E4↑×E4↓.
- A3 has 162 classes, so 28 remain. 0db6d is the only class with a fake at depth 4, with slack 5.0e-4. Its fake mixes non-genuine period-5 and period-8 bands.
- M.3: at depth 4 there are 40 "dislocation" bands. Each is tight on the whole optimal face but not genuine. At depth 5 all 40 are strictly slack. Genuine bands at period 90 cover 38,228 of the 41,684 tight edges (91.7%). The rest is about 3,500 edges in some 128 detours, in four symmetric copies.

## Audit of the 5 Dec [CR] recommendations
- Done: G.0, G.2, G.3 (extended to 134 classes), G.4, M.2 (no gain, dropped).
- Partial: G.1 (carry-over φ used instead), M.1 (unit 87 gave no result), M.3 (91.7%), L.1 (exact depth-1 automaton only).
- Not started: L.2 (column generation), L.3–L.6, P.4.

## Efficiency recommendations (priority order)
1. H.1: move skeleton builds, centre LPs and Lean blocks to the cluster CPU side. These are memory-bound jobs that currently run on the laptop. Lean blocks can be built in parallel.
2. Repair the carried-over φ instead of re-solving. Use Kelley cutting planes in φ-space, with an exact rational LP (SoPlex exact) and an exact cycle-mean oracle. This needs no centre LP and no rounding. Evidence that repairs are local: union F moved 0 of 46,001 potentials; B2 moved 354 of 80,661.
3. Seed T̂ from the old tight set plus the bands of harvested ground states.
4. Keep the skeleton small:
   - Moore-minimize the up×down product;
   - split pruning from memory (S = M × A);
   - add targeted depth-5 pruning for 0db6d.
5. GPU PDHG only for floating screening of large unions.

## New results proved in the note
- Lemma (onT):
  - optimal fakes are exactly the balanced circulations on the tight set T;
  - every genuine ground state's band cycles lie in T.
- Corollary: the genuineness search can be restricted to T̂ ⊇ T. Its cost is governed by the spectral radius ρ_T.
- Stability inequality: the edge slacks give a Peierls-type bound, so leaving T costs density.
- Monotonicity: truth is monotone in the window set, but the extension-skeleton η* is not.
- Completeness theorem: block skeletons give bounds converging to η_true. Exact attainment is equivalent to the finite-state conjecture and implies bounded strip excess.

## Convergence answer
- A3 is finite work. Each group of classes added has a decidable outcome:
  - carry-over succeeds;
  - a new LP certificate is found;
  - a decoded fake is tested for genuineness.
- The bounds provably converge, but a proof needs η = 0 exactly, which is the finite-state conjecture.
- Table 4 of the note lists the signals of non-convergence. The key one is fakes that keep growing, as opposed to skeleton sizes that keep growing.

## Theory for beyond A3 (3,103 classes)
- Depth versus memory: defects along a row need depth; defects that cross the rows need memory.
- Tight set as a contact locus, in the sense of ergodic optimization.
- Two-tier / reset skeleton.
- Defect cost κ_A(c) and the defect spectrum.
- Peierls-condition conjecture for period two.

## Plan IDs used in the note
- H.1–H.2: hardware.
- S.1–S.6: sector computation.
- T.1–T.4: tight set / M.3.
- F.1–F.3: full set, starting with the defect spectrum of the 2,941 non-A3 classes.

## Key references added
- Garibaldi–Lopes–Thieullen (separating sub-actions).
- Jenkinson (ergodic optimization survey).
- Holsztynski–Slawny (Peierls condition).
- Pirogov–Sinai.
- Güler–Ye (strict complementarity at the analytic centre).
- Kelley (cutting planes).
- Gleixner et al. / SCIP 9 (exact SoPlex).
- Moore and Hopcroft (DFA minimization).
- Berger and Robinson (aperiodicity).
