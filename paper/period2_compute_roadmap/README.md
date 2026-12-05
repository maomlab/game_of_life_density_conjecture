
# Guidance for the compute optimization of the Period 2 Open Strips Effort

## Prompting Opus 5.5
Ok I've taken the above guidance an used it to develop and progress a new ROADMAP captured in (https://github.com/maomlab/game_of_life_density_conjecture).

The current computational resources I have available is a MacBook Pro laptop and a HPC with a machine with 4xH200s. The current local runs for S69 and A3 seem to be progressing slowly through a combination of LPs and SAT solves. 

I'd like to explore if there are ways to more intelligently use the computational resources to make progress on the roadmap. Perhaps there is a way to use and develop advances in deep-learning to compress and solve these problems faster.

Are there any other ideas that are worth adjusting or adding to the current roadmap?

Again, please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.


##################
# Search warm, verify cold — compute and learning roadmap (5 Dec 2026)

Guidance note written against repo commit `c57d931`. Full manuscript: `period2_compute_roadmap.tex` / `.pdf` (32 pp., delivered in chat on 2026-12-05). This file summarizes it.

## Diagnosis (from repo logs)
- In refinement loops the LP takes >99% of each iteration (e.g. A3 iteration 6: 5274 s LP vs 7 s build+scoring). Every iteration re-solves from scratch with an interior-point method.
- Exact verification of the 69-class depth-4 certificate took ~2.5 h in Python, about as long as the LP.
- Unit 12 (thin 3×13; already bracketed in [0.501002, 0.501292]) holds 4 H200s + 900 GB and blocks the node, while strip LPs run on a laptop CPU.
- Skeleton fakes are diffuse (hundreds of bands, each with weight < 1e-3; the same families recur), so exact-sequence factor automata generalize poorly.
- Extension depth is the strongest lever: on the 69-class sector, η goes 1/77 → ≈1/179 → 0 at d = 2, 3, 4.
- The exact η = 0 certificate is blocked by degeneracy (rounding leaves the optimal face), not by precision.

## Main results proved in the note
- **Elimination** (Prop 5.2): η*(S) = min_φ Λ_S(φ), where Λ is the maximum cycle mean of the product graph. A certificate is determined by φ alone, and exact verification is an integer cycle-mean computation (Howard's algorithm plus a Bellman–Ford confirmation).
- **Lifting** (Lemma 5.5): refinements lift certificates and push fakes forward, so each solve can be warm-started from the previous one.
- **Column generation** (Prop 5.6): columns are bands (fakes); pricing is a maximum-cycle-mean computation; both bounds are rigorous at every step.
- **Exact rounding** (Prop 5.8): round onto the tight affine subspace A_T (T = union of the supports of optimal fakes), not onto a grid.
- **Pressure smoothing** (Thm 6.2): Λ ≤ P_β ≤ Λ + h_top/β; P_β is convex, its gradient is the marginal discrepancy of a Gibbs measure, and its minimax dual is a maximum-entropy fake (Cor 6.3).
- **Skeletons are discriminators** (§8.1): a feature helps only if it separates top from bottom rows of every optimal fake; it can never separate genuine configurations. Learning cannot break soundness.
- **Learned pruning soundness** (Prop 8.3): soundness is a finite BFS check, a simulation by the witness automaton (compatible with Lean `alive_of_simulation`).
- **Max-plus potentials** (Prop 8.5): deterministic potentials cannot express the queue max(0, Σα − 1). The note gives an LP for max-plus skeletons with a fixed intertwiner (Prop 8.7) and notes a limit (Remark 8.8).

## Priorities
1. G.0: hold or cancel unit 12; cancel 85; move the HB units to a CPU partition.
2. G.1: warm-start refinements and run them with GPU PDHG. Estimated 15–60× per LP iteration; this is an estimate, not a measurement.
3. G.2: C/CUDA exact verifier.
4. G.3: exact η = 0 certificate on the 69-class sector, then Lean (L3). This would be the first all-width regular certificate of density exactly 1/2 on a sector.
5. G.4 + M.1: compact product builder and matrix-free operators; A3 extension-depth sweep d = 2..5. This is the likeliest route to the A3 sector theorem.
6. L.1: minimal separating pruning automata (SAT / RPNI + witness check), first on the full window set at depth 1.
7. L.2–L.6: column generation with pool scoring; annealed pressure minimization; LLM program search for features (FunSearch-style); neural discriminators with discrete bottlenecks (go/no-go); tropical tensor-network fits.

## New conjectures and questions
- Conj 10.1: A3 reaches η = 0 at some extension depth d ≤ 5 (possibly with finitely many extra features).
- Conj 10.2: at the depth-4 optimum on the 69-class sector, the tight set equals the union of band cycles of genuine density-1/2 doubly periodic configurations.
- Q 10.3: full-set compression (a 1-sound automaton with ≤ 5000 states).
- Q 10.4: uniform max-plus rank of the exact strip potentials.
- Q 10.5: zero-temperature entropy of fakes.
- Q 10.6: feature generality.

## Corrections to the 3 Dec note
- OS prop:size is vacuous for Life.
- OS heur:coulomb is wrong about growth (the field stays bounded), but its conclusion survives because capacity is exceeded.
- The Myhill–Nerode diagnostic does not discriminate.
- The 0.4 orientation-SAT encoding failed its control.
