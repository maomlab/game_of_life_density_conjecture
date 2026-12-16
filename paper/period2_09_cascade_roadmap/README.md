# Information, not pruning — summary (16 Dec 2026, repo commit b2fc225)

## Prompt to Opus 5.5 Extra High Effort

Ok I've taken the above guidance an used it to develop and progress a new ROADMAP captured in (https://github.com/maomlab/game_of_life_density_conjecture).
Based on this guidance, the main LLM agent has developed a cascade strategy. My understanding of the idea is to identify a core set of classes (e.g. the S69 set, G134, etc.), and an outside set, that is a subset of all 3,103 the classes disjoint from the core. Then at a depth (e.g. 2, 3, or 4), show that incrementally extending the core by adding members of the outside class and restarting allows the LP eta to converge to 0 so as to produce a certificate. The challenge is that size of the problem, k, is roughly the size of the core set squared, while the eta gap comes between interactions between the core and outside set. By varing the core and outside sets, and the depth the goal is to be able to find a core set and depth that allows the rate problem to converge efficiently for the full set given the computational constraints of the hpc. The current strategy is to consider a secondary cascade.

Please assess the evidence supporting this strategy that has been gathered so far and what strategies should be persued that give useful information and intellegenetly work towards the overall objectives. Clarify the reasoning and develop algorithmic and/or theoretical approaches that make progress.

Again, please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.


########################
Guidance note assessing the cascade strategy (core set + nested total-restart extension skeleton, read on all windows; class addition; secondary cascade). Full note: `period2_cascade_roadmap.{pdf,tex}`, 24 pp.

## Theory (proved in the note)
- **Two monotonicities.** Enlarging the base window set never lowers η (Prop. 3.2). Adding a factor never raises η (Prop. 3.3), so a secondary cascade can only help. Replacing the core is not a refinement, so class addition is not guaranteed to help.
- **Vertical gluing theorem (Thm 3.5).** If a fake's top and bottom row-pair processes are equal, it is the marginal of a translation-invariant measure on period-2 configurations. So every positive fake is separated by some finite word statistic, unless the conjecture fails (Cor. 3.7).
- **Asymptotic exactness (Thm 3.8).** With memory of the last n letters, η(Σ⊗L_n) decreases to the true value. Finite closure is the finite-state conjecture. This is the marginal-problem view of Chazottes–Gambaudo–Hochman–Ugalde.
- **Killing and screening fakes.** Word factors kill fakes separated by a word (Prop. 3.9). Restricting the dual to a fake's lifted support gives cheap lower bounds ("lift screening", Prop. 3.10).

## Assessment
- **Supported:** the cascade backbone. It is total and sound, exact on its own windows at depth 4, and coupling is necessary on all windows.
- **Not supported:** "choose core and depth so η converges".
  - On all windows the floor is flat in depth (0.0207/0.0178/0.0171), falls ~0.001 per doubling of k, and is collective.
  - Efficiency frontier: every move buys ≤ ~0.0012 per doubling of K, and decays. Closing from depth 4 needs 0.0045 (eps3 cap ~2.5e6 runs) or 0.0021 (implicit pipeline ~4e7) per doubling.
- **Diagnosis (Conj. 4.3, thin slabs).** The fake lives on thin core slabs next to non-core windows, where the cascade restarts and has no depth. Class addition converges to joint extension on all windows, which is W* again.
- **Secondary cascade (unit 175).** Principled, but it adds depth *inside* outside classes, not *across* interfaces. Pre-registered thresholds on the G+X207 proxy at depth 1 (69 cascade alone 0.0207, own 2/145):
  - ≤ 0.0172: proceed to the all-window depth-2 job.
  - ≤ 0.0190: screen the residual fake.
  - otherwise: close class-based cascades as a route.

## Plan
- **D.1–D.5 diagnostics** (local, on existing duals): depth profile; one/two-row extension test of fake cycles; separation profile sep_n; lift screening of candidate factors; brackets (warm-started certified upper bounds, exact restricted fakes as lower bounds).
- **I.1–I.6 information factors**, each screened and bracketed before building:
  - forbidden-factor automata D_w (sound pruning on all windows);
  - separating-word memory;
  - recency counters and scars across deaths;
  - secondary cascades chosen by screening;
  - abstraction-refined joint extension (CEGAR);
  - a CEGAR loop with efficiency accounting.
- **Y.1–Y.3 theory tests:** monitor separation orders; domino coupling in tall strips (soundness proved); dual of the Peierls condition on the proxy.
- **V.1–V.3 verified-bounds ladder:** unit 176's 0.50743 to Lean (against 0.50825); certify every new best point; clear the write-up debt.
- **Cluster:** no new core-growth units at depths 3–4; let 175 run against its thresholds; finish 176 and its export.
