# Mini-batches of strips: guidance note, 29 December 2026 (summary)

## Prompt Opus 5.6 Extra Effort


Ok I've taken the above guidance and used it to develop and progress a new ROADMAP captured in (https://github.com/maomlab/game_of_life_density_conjecture). Now the goal is the all-period proof. Develop exciting new algorithmic and/or theoretical approaches. 

The key challenge appears to be the compute and memory constraints on the solve strategy. Are there ideas from stochastic optimization that would be more memory efficient? For instance doing stochastic gradient descent with mini batches of constraints? 

Again, please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.

#######################

Written against commit `c4c2c99`, branch `state-splitting-bnd5`. Full note: `strip_batches_roadmap.pdf/.tex` (23 pp., delivered in chat). New plan letter: G. Z.1/Z.2 (regenerate rows) are carried over from [AP].

## Question
Can stochastic gradient descent with mini-batches of constraints save memory in the all-period linear program?

## State it starts from
- Period 2: density <= 1/2 is a Lean theorem (27 Dec).
- Every oscillator: density <= 0.501534157, exact and independently checked (round 30), not in Lean. Best Lean bound 0.504732072.
- Growth loop on all 94,592 windows: 0.0028 at 2.9e9 rows, falling like rows^-0.29. 53,660 windows closed exactly (Lean), 61,871 in floating point.
- Rows with a multiplier: 0.24-0.26 % at three table sizes, so the support grows with the table.

## Answers
1. **Random rows: no.** At least 410 times too noisy at round 30; a certificate needs every row; variance reduction gains at most a factor of about 3 in arithmetic and no memory. The present working-set solver is the good form of the idea.
2. **Random strips: yes, for forecasting and choosing memory, not for proof.** Gradient of the pressure = imbalance of readings of a random strip. Sample bound without rows or vertices in it (Thm 6.1): error <= 2 |u0-u*|_p sqrt(m d / M). Estimated about 7 GB for a table with 1e11 rows. Main risk: low temperature (about 1e-3), so the importance function must be corrected at visited vertices.
3. **Pooled vertices** (deterministic): the potential h may be constant on groups of vertices where rows have slack; phi stays fine. Sound (Prop 7.1); the loss can be read off a solved table in one pass (Prop 7.2). Expected factor 7-20 for main memory, exact check and Lean; not for the card.
4. **Limit theory**: v_n(Theta) <= v_inf(Theta) + 12(1+osc Theta)/(n+1) (Thm 4.1); value <= v_inf + 84(1+osc Theta) * d-bar distance between the laws of upper and lower row pair (Thm 4.2). Values tending to 0 already prove the conjecture. A certificate on all windows bounds the long-time average density of every orbit, not only of oscillators (Remark 4.4).
5. **Memory alone is weak**: under the power law ten times the rows halve the value. Period 2 looked equally flat (exponent about 0.3) before it bent at about 1/30 of its closing size. Rough guess for closing: 1e10 to 1e12 rows, low confidence.

## Conjectures
- 10.1 One-generation inequality: a Theta on 3x3 windows with mean of x + F(x) - 1 + Theta(x,Fx) - Theta(Fx,FFx) <= 0 for every configuration.
- 10.2 Finite closing on all windows.

## Plan (tests and stop rules in Table 4)
- Hours: G.1 which vertices matter; G.2 pooling bound on the closed 53,660-window table (go if loss <= 1e-5 with at most 1/5 of the rows); G.7 split by gain eps(sqrt p+ - sqrt p-)^2 from round 22 (adopt below 0.00347 at 1.30e9 rows).
- Days: G.4 strip sampler against exact flows; G.5 blind test, predict round 30 from round 20; G.6 forecast at 1e10-1e12 rows.
- If the curve bends: Z.1/Z.2 regenerate rows, G.3 growth with pooled vertices.
- In parallel: G.8 sparse ties from patterns; G.9 stacked strips as annealing starts; G.10 limit theorems in Lean.
- Start with G.2, G.4, G.8. Units 296 and 300 fit the plan as they are.

## Status
Paper proofs, not reviewed, not in Lean. Memory and time figures are estimates. No linear program was solved and nothing was run on Life; two propositions and the gain formula were checked on small random graphs only.