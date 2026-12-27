# Every period at once: guidance note, 27 December 2026 (summary)

Written against commit `a454d7c`, branch `state-splitting-bnd5`. Full note: `all_periods_roadmap.pdf/.tex` (22 pp., delivered in chat). Plan letters A, J, L, P, Z are new.

## State it starts from
- **Period 2**: exact certificate at eta = 0 on all 44,919 windows (558 M rows), confirmed by the independent checker. Lean check ready (units 288a-288f), not run. Best Lean bound 0.501071453.
- **Every period** (pairs (x, F(x)), 94,592 windows, tie in time): density <= 0.504732072 in Lean, <= 0.502770960 certified. Sectors of 9,066 and 13,881 windows closed exactly (11 M / 529 M rows). 18,899 windows: about 0.001 at 583 M rows.
- Late in the 13,881 loop, 0.00046 of the value 0.00049 came from period-2 windows alone: memory is spent on proving period 2 again.
- [SG] scoreboard: sea closed at depth 4 (not the obstruction); additive cascades 2 % (closed); live-suffix and look-ahead dropped; splitting states replaced cascades.

## Main statements (paper proofs, not Lean, not reviewed)
1. **Thin in space, long in time**: three rows with n generations converge to the true constant c* as n grows. Two generations converge to v_2, which may be larger. Open question: is v_2 = 0?
2. **Third generation = marks**: z = x xor d, d = 1 where F(F(x)) != x (39,876 of the 94,592 windows). This is the existing marked strip with another mark set.
3. **Ties on pairs** Theta(x,y) - Theta(y,z), Theta symmetric, vanish where there is no defect, so the period-2 certificate stays valid there.
4. **Definite tables** (state = function of the last L letters) have no separate sea. Checked on stored tables: L = 18 (9,066 windows), L = 31 (13,881). X's period-2 table: inconclusive.
5. **Price theorem**: density <= 1/2 + (C/2) * (frequency of time defects) for every oscillator, C finite.
6. **Peierls in time** (conjecture): defects cost density. Known in Lean for period 3 (beta = 1/200).
7. **Pressure**: log spectral radius at temperature epsilon replaces the maximum cycle mean; two numbers per vertex, every iterate a certificate, canonical dual.
8. **Memory**: rows can be regenerated (perfect hash for targets). Estimate for the 4.65e9-row table: 89 GB -> 14-22 GB; one 141 GB card 3-5e10 rows instead of 0.7e10. Not measured.

## Size of the full problem (analogy, not forecast)
About 1e10 rows if growth flattens as in period 2, about 5e11 if not.

## Plan
- **L.1** run 288a-288f. **L.2** 0.502771 in Lean. **L.3** checker folded by the vertical flip.
- **A.1** defects of the 1,911,264 torus cycles. **A.2** two-generation value on cylinders of circumference 7, 8. **A.3** is the closed period-2 table definite? **A.4** its rows on all windows.
- **P.1-P.2** defect marks (at most two per block) + pair tie on near90, m99; go on if m99 closes under 2.6e8 rows. **P.3** price lambda in the loop. **P.4** Lean.
- **Z.1-Z.2** regenerate targets, ROWGEN without stored rows. **Z.3** quadratic row-free phase. **Z.4** pressure solver.
- **J.1** merging with the canonical dual. **J.2** two tiers. **J.3** rotated 3x4 blocks for every period. **J.4** order-preserving splits.
- Unit 292 is useful as a measurement, not as a way to zero.