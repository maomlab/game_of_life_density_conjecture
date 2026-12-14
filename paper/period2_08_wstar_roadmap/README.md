# Cutting, gluing, and building big — summary (13 Dec 2026, repo commit a6ccd3b)

## Prompt to Opus 5.5 Extra Effort

Ok I've taken the above guidance an used it to develop and progress a new ROADMAP captured in (https://github.com/maomlab/game_of_life_density_conjecture).
Based on this guidance, the main LLM agent has optimized the sector theorems to be more efficient, and have been able to prove the A3 sector theorem. The plan was that once this was achieved, then since these classes were in some sense hard/obstructions, that the rest may be more easily handled. The above roadmap suggested some strategies to try. However the main LLM may have tried some of these ideas gathered evidence as to the nature of the rest of the classes not covered in the A3 sector theorem, and has so far found them not as easy to handle. 

Given the recent progress, can you please provide guidance on directions to include on the roadmap? Are there ways to continue to generalize the strategies for the A3 sector theorem to handle larger and larger sets? Are there theoretical approaches to try to bound and handle the remaining classes that hasn't yet been tried? Or new theoretical and practical ideas to consider?

Again, please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.


##########################

A guidance note that assesses the gauge (cut-and-glue) strategy and gives a memory-lean route to the final-core certificate W*. Full note: `period2_wstar_roadmap.{pdf,tex}`, 27 pp.

## Verdict on the gauge strategy
- **The triple-product condition is the exact price of a row-dependent cut** (Prop. 3.1). It is free at depths 1–3 and costs about 0.00096 at depth 4.
- **Phase lemma (3.2):**
  - On a periodic row, runs that enter the same skeleton cycle accumulate only a bounded mismatch ("phase multiplicity" is harmless).
  - Drift needs *phase splitting*: runs from different residues mod p that settle into different cycles.
  - Conjecture 3.3: the depth-4 gauge gap (0.00096) and the restart fake (0.00104) have this common cause. Test it by decomposing both optimal duals into cycles.
- **Repairs:**
  - Phase-aligned cuts, with all cuts aligned to one residue class mod p in periodic regions (Cor. 3.4).
  - Synchronization on non-periodic rows (Conj. 3.7: the depth-4 skeleton synchronizes on ground-state rows).
  - Cuts on a common grid, where only a weaker synchronized interface condition is needed for horizontal interfaces (Prop. 3.8).
- **The gauge strategy does not solve the memory problem.**
  - The triple product is about 100× the plain product.
  - Even with free cuts, outside slabs must be about 4rη_W/μ ≈ 28 rows thick to pay for their boundaries (Prop. 3.9). Thinner slabs of every phase force a joint certificate anyway.
- **Keep the gauge strategy as a fallback.** Pursue it only if the measured *proximity spectrum* is short, i.e. few outside classes can come within about 30 rows of Y⋆.

## Main line: one certificate on W*
- **Memory model (Table 1):**
  - Today eps3 uses about 1.9e5 B per skeleton state.
  - An implicit product (tables, h, a minimal perfect hash index, SCC labels) needs about 2.5e3 B per state.
  - That moves the 900 GB cap from K ≈ 4.7e6 to K ≈ 3.6e8.
- **Algorithms:**
  - Block-triangular structure by skeleton strongly connected components (Prop. 5.2), which allows out-of-core processing.
  - Streaming exact integer Bellman–Ford check (5.3).
  - Oracle row generation with Howard max-mean-cycle pricing, replacing eps3 phase 1 (Procedure 5.4).
  - Dantzig–Wolfe cycle generation (Prop. 5.5).
  - Space-efficient and parallel SCC algorithms (Pearce; FW-BW; Multistep).
  - For Lean at scale: sharded `decide`, or a verified external checker on the cake_lpr model.
- **Mathematical reductions:**
  - Deeper core rounds, which need SCC only. Sandwich: Gen ⊆ W*_∞ ⊆ Occ (Prop. 4.3).
  - Conj. 6.1: coupled depth 3 plus a word factor in place of depth 4.
  - Conj. 6.2: lift a depth-3 certificate and add a sparse correction.
  - Observation 6.3: depth cannot be lowered locally by skeleton design (tiers and resets create restart fakes).
- **Dichotomy:** tight W* (growth ≤ 5× per depth) is feasible with the lean pipeline. Loose W* (25–30× per depth) needs the mathematical reductions.

## Plan (decision tree, Fig. 1)
- W.1: unit 121 measures K(W*, d).
  - K ≤ 4.5e6: run unit 122 as is.
  - K ≤ ~3e8: E.1–E.5, the implicit pipeline.
  - Larger: W.2–W.5, then re-measure.
  - Still too large: C.4 gluing fallback.
- **Now:**
  - Let 121 finish and hold 122.
  - Finish the gauge at depth 5 (C.1) and run the dual classification (C.2).
  - Start E.1–E.2 on unit 103's data.
  - Run W.3 and W.4 on the 69.
- **Data point:** the genuine-class sweep snapshot is 1,920 of 3,103 classes, so W* ⊇ 1,920 classes.
