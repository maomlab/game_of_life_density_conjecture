# The sea and the gas: period-2 guidance note, 21 December 2026 (summary)

## Prompt Opus 5.6 Extra Effort
Ok I've taken the above guidance and used it to develop and progress a new ROADMAP captured in (https://github.com/maomlab/game_of_life_density_conjecture). Develop algorithmic and/or theoretical approaches to prove the period-2 density conjecture. 

Again, please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.


############################################

Written against repository commit `3d067c2` (20 Dec 2026). Suggested label: [SG]. Full note: `period2_sea_gas_roadmap.pdf/.tex` (29 pp., delivered in chat). Plan letters Q, N, U, O are new; V continues.

## State it starts from
- Lean: density <= 0.506330520. Certified, not in Lean: 0.505905658 (depth 3).
- The 69's cascade: eta = 0 on its own windows at depth 4 (unit 161). Best all-window value ~0.0089 (depth 3, D_6, memory 6:1:none, unit 193).
- Depth 4: units 163, 167, 180, 181, 187 found no eta = 0 point; no value known (unit 194 will give one on G's windows).
- All-window value at depth 3 (D_6) = 0.0032 own + 0.0023 G mixing + 0.0044 outside. Memory acts only on G mixing.
- Efficiency test of [CA] is now passed when measured in product rows. Pruning adds states (does not multiply): D_5 ~10.5k, D_6 ~62k, D_7 ~316k at every depth.
- Refuted from [CA]: thin slabs, lift screening, word separation as diagnostics.

## Main statements
Proved in the note (paper proofs, not Lean):
1. **Sea value**: value of fakes that read only core windows inside a larger product. Memory across restarts cannot change it; D_w only by making state pairs unreachable. Existing data bound it by ~0.0040 at depth 3; at depth 4 untested.
2. **Defect slope** Lambda = max (excess / number of outside windows). Finite if the sea closes; is an LP of the same size; gives density <= 1/2 + (lambda/2)*(fraction outside); conjecture at a skeleton <=> Lambda <= 0. Today ~ +0.05 at depth 3 (D_5); genuine tori show it cannot go below -0.05.
3. Under a strict Peierls inequality, only dilute fakes survive as skeletons grow.
4. **Finite gluing**: equal top/bottom statistics on n-words bounds excess only by lambda(n-2)/(n-2) (~1/n).
5. **Column labels** (vertical counters, "burst within r rows" flags) never lower eta.
6. **Additive certificates**: chi = sum c_i with separate certificates from separate relaxations; costs add; value lies between product and minimum.
7. Active-set screening from the old certificate gives a rigorous one-sided rejection test for factors.

Conjectured: sea closes at depth <= 5; strict Peierls for G+; finite closure (outline, gap: mass escaping vertically).

## Plan
- **Q.1** sea value of the 69 inside G's product (depth 3, then 4). **Q.2** G's own cascade at depth 4 (unit 168, fixed driver). **Q.3** slope LP. **Q.4** defect frequency for saved duals.
- **N.1** longest-live-suffix restarts with one spare. **N.2** look-ahead counter (nondeterministic skeletons are sound). **N.3** burst-tolerant extension, count states first. **N.4** lazy forbidden words, only if unit 198 says so.
- **U.1** test saved duals against four-row strips (3x4 vs 4x3 blocks). **U.2** add violated cuts. **U.3** X207 cascade as a summand. **U.4** pool of cuts.
- **O.1** best genuine slope on tori. **O.2** finite closure proof. **V.1** units 196 -> 200 (~0.5043 in Lean).
- Queue rules: 194 <= 1e-5 -> submit 199; 1e-5..1e-3 -> compare with sea; > 1e-3 -> change core. Cancel 195. 198: <= 0.0070 keep widening, > 0.0085 stop.
- No all-window depth-4 run until the sea of G+ closes and the depth-3 slope has fallen well below 0.05.
