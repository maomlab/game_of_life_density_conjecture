# Code the potentials, not the rows: what compression and learning can still do for the all-period strip program

## Prompt Opus 5.6 Extra Effort

Ok I've taken the above guidance and used it to develop and progress a new ROADMAP captured in (https://github.com/maomlab/game_of_life_density_conjecture, across multiple branches). The goal is the all periods density theorem, where the key obstruction is the table size, estimated to be 32–44 billion rows from the all-window tables. About 20 billion fit on a V100 card and few more more on a larger gpu. To get to this size, the main LLM has developed a wide range of algorithmic tricks to reduce memory and increase performance. Are there more theoretical or clever strategies that could be used to push it farther? Perhaps instead of using a standard compression approaches we use neural compression with bits-back-encoding to make it lossless?

Again, please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.

############

Guidance note, 31 December 2026 (18 pp., PDF + LaTeX delivered in chat). Written against commit `bc30e9a` of `state-splitting-bnd5`. No linear program about Life was solved for it. Statements "proved here" have paper proofs, not reviewed, not in Lean.

## State it starts from
- All windows: value 0.00109 at 1.29e10 rows, 0.00081 at 1.99e10 (settled on the near rows, no bounds). Unit 296 runs on a 40 GB A100 slice, 2.3e10 rows after its first round, limit 5e10.
- Targets are no longer stored, marks take 2 bits. Main memory about 1.25 bytes a row and 40 bytes a vertex (25 rows a vertex), so vertices now cost more than rows.
- Card: 10.75 bytes a working row, 40 a working vertex; 5.8e8 rows (2.9 % of the table) on 16 GB.

## Answers
1. **Neural compression with bits-back for rows: no.** Rows are determined by the vertices (Prop 4.1), vertices by the state table. Conditional entropy 0. Neural codecs are also far too slow, and stack order does not give random access.
2. **Order of vertices** is worth 28 bits each; sorting already returns them. Keys can be coded in at most 14.2 bits instead of 64 (Prop 4.3).
3. **Potentials are where the idea fits.** A proof needs some valid potential, not a particular one; its price is -log2 of the model's probability of validity (Prop 5.1). In practice: predict, round, store exceptions. Anything within half the margin is itself valid (Thm 5.2). Rounding 32 -> 16 bits brings most; a learned model perhaps 4-6 bits more.
4. **Card:** 16-bit corrections (iterative refinement, Prop 6.1), multipliers only where nonzero, short targets: about 19.6 -> 10-11 bytes per working row all in, so roughly twice the rows on a V100 (estimate).
5. **Learned choice of memory** (Prop 7.1, Procedure 7.2): a classifier that tells upper from lower readings shows which past letters the table should remember. LP, exact stage, check and Lean stay exact. The only learned idea that could make the table smaller.
6. **Separated certificates** (Prop 7.3): sum instead of product of rows, but expected to lose most of the value (kept 3-20 % of the gain on small random examples; agrees with I.4 and S.7).

## Estimates at 4.4e10 rows
| | 31 Dec | proposed |
|---|---|---|
| main memory of the solver | 160 GB | 60-110 GB |
| card, passes | 18 GB | 11 GB |
| card, iteration (2.9 % / 5 % of rows) | 28 / 46 GB | 16-18 / 25-28 GB |
| independent check | 280 GB | 40 GB |
| Lean time | 14,000 core-h | 9,000 after shrinking by a third |

Unit 296 needs none of this to reach the forecast size (3.2-4.4e10), but its card will be nearly full.

## Plan N
- **N.1** one-pass check from given vertices, potentials and block weights (first; no card)
- **N.2** census of margins and of how additive the potentials are (first; no card)
- N.3 potentials in 2 bytes; N.4 new card layout; N.5 learned choice of the working set
- **N.6** learned memory on 53,660 and 61,871 windows (go on if 15 % fewer rows than 17.1 M)
- N.7 no letters or keys in memory (only beyond 5e10 rows or for V100 nodes); N.8 separated form, one test; N.9 shrink before Lean

## Not recommended
Neural or general codecs for rows, letters, targets, keys; a neural network in place of phi or the ties; bits-back coding of potentials by random samples; more compression on disk.

## Correction to an earlier note
"Shards and contracts" (30 Dec), reference [10] (D-PDLP): the third author is Huikang Liu, so "H. Liu", not "T. Liu".