# Research log

Dated entries, newest first; those since 2026-12-27 are at the end, oldest first. Each entry says what was done, what came out, and where the evidence
is. The strategy is in [`ROADMAP.md`](../ROADMAP.md); the log of 2026-10-30 to 2026-11-09 is in
[`archive/`](archive/ROADMAP_2026-10-30_to_2026-11-09.md).

Conventions: LP values are *verified bounds* (certificate evaluated on every row) unless marked
otherwise; "exact" means rational or integer arithmetic on every word; "Lean" means kernel-checked
with standard axioms.

## 2026-12-14: the hybrid on its own windows; G's skeleton is small

**Restart edges let fakes back in (the 69's own windows, uncoupled).** The hybrid keeps the edges on
which a run dies and restarts; the restart product drops them (`search/logs/strip_hybrid_own.log`).

| depth | plain | restart product | hybrid |
|---|---|---|---|
| 2 | 1/77 | 1/77 | 1/77 (IPM) |
| 3 | 1/179 | 1/179 | not converged (2.1 M rows; IPM 2 h, PDHG starved) |
| 4 | 0 | 0.00104 | **≈ 0.0154** (torch PDHG, KKT 9·10⁻⁵: primal 0.01536, dual 0.01546) |
| 5 | 0 | 0 (exact) | open (unit `158`; local PDLP did not converge in 8 h on 10.4 M rows) |

- So at depth 4 the hybrid is 15× the restart product and above its own depth-2 value. The hybrid is
  not monotone in depth: a deeper run dies more often, and every death is a free restart.
- The depth-2 fake decodes (`search/strip_hybrid_decode.py`) to a single periodic strip of 154 columns
  whose top and bottom keys balance on their own, with no death. Re-run at depth 4 it no longer balances.
- **Fixed φ does not transfer** (`search/strip_hybrid_fixcheck.py`): the exact depth-5 restart
  certificate's φ, kept fixed on the hybrid, leaves positive cycles at once (keys free in the restart
  product sit at ±1000 on restart cycles).
- **A death credit is sound but too weak.** Between two deaths of a row pair's run the stream has no
  sector extension, so a non-sector window lies in the box above (or below) that segment. Segments
  are disjoint, so deaths ≤ C·(non-sector windows) with C ≈ 4(2d + 3), even though the automaton has
  unbounded memory. A credit π per death and a debit Cπ per non-sector window are therefore sound.
  But the fakes gain ≈ 0.015 per column between deaths, and the outside pays at most ≈ 1/43 per window,
  so π would have to be about 100× what the debit allows.

**Rigorous: the hybrid has restart fakes.** `search/strip_hybrid_fakelp.py` solves the dual LP restricted
to the support of the PDHG dual (with every cycle edge among the vertices it touches), then re-solves the
basic solution in exact rationals and checks it: nonnegative, a circulation, top and bottom keys balanced,
mass 1. At depth 4 on the 69's own windows that gives a fake on 30 649 edges with mean χ =
**0.0154699021** (`search/logs/strip_hybrid_fakelp_own_d4.log`), so the hybrid's η ≥ 0.01547 there, against
0.00104 for the restart product.

**The cascade removes them (on the sector's own windows, provably).** Strip r reads the row pairs
(r−1, r) and (r, r+1). The depth-j upward extension of the bottom pair checks the windows centred at rows
r, r−1, …, r−j+1 (`strips.extension_skeleton`). Row r's windows are the strip's own; the others are
exactly what the top pair's depth-(j−1) upward extension checks. So if the strip's windows lie in the sector
and the top's depth-(j−1) component has been alive since before the bottom's depth-j restart, the
bottom's depth-j upward part cannot die. Downward deaths of the top are symmetric.
- **The cascade** runs the sector's joint up × down skeleton at every depth 1..d, each with total restart,
  and nested (a restart at depth j restarts every deeper component). It is deterministic per row, so φ
  telescopes. The constraint above then holds on every walk of the product: no edge needs dropping.
- **Induction on own windows.** Whether a component dies is a function of the key (run, letter), so key
  balance makes top and bottom death frequencies equal at each depth. Depth-1 bottom-up and top-down
  deaths are impossible, so no depth-1 component restarts in a fake. A depth-j death then needs a depth-(j−1)
  restart on its cycle, which has no mass. So **no fake has a death**: it lives on death-free cycles,
  which project to the restart product's cycles, and **η(cascade) ≤ η(restart product)** (0 at depth 5
  for the 69).
- On larger window sets, deaths are tied to a non-sector window in a strip at most d rows away, through
  the chain. The LP decides whether that suffices.
- **Cost.** The nested cascade on the 69's own windows has 0.07 M / 1.1 M / 10.8 M vertices at depths 2–4
  (56 M edges at 4; the hybrid: 0.05 M / 0.43 M / 1.15 M). The 559-class set has 0.2 M / 2.3 M at depths
  2–3 (28 M edges at 3). G on all 3 103 classes has 1.5 M vertices and 33 M edges at depth 2. Growth
  ×10–13 a level puts G on all windows at depth 5 near 10¹⁰–10¹¹ edges, out of reach. Depth 4 would need
  the cascade to close the desynchronized fakes (the restart product's 0.00104) one depth early: unit `159`
  tests that on the 69's own windows (56 M rows on a GPU).
- `search/strip_cascade.py` (standalone, with the explicit cause flags, which drop nothing),
  `search/strip_cascade_skel.py` (`CASCADE=1` in `strip_coupled_eta.py`). The depth-2 cascade on own
  windows gives 1/77, as the theory says.

**Unit `159`: the cascade closes at depth 4 (69, own windows).** The nested cascade of the 69 at depth 4
(213 122 runs, 10.8 M vertices, 56 M cycle rows) has PDHG **η = 3.1·10⁻⁸ at KKT 4.9·10⁻⁸** (42 560
iterations, 1.7 h on one H200; `runs/strip-cascade-S69-d4/`), against 0.00104 for the restart product and an
exact fake of 0.0154699 for the hybrid at the same depth. So carrying every shallower depth removes the
desynchronized fakes one level early: the cascade loses nothing against the plain depth-4 skeleton on the
sector's own windows, while it stays sound on any window set. Unit `161` makes it exact (strip-union with
`cascade_classes`; `strip_group_cert.py` `CASCADE_CLASSES`). The dual's mass sits on 68 of the 69
classes, as for the plain certificate's genuine bands.
- **The induction checks out on the optimal dual** (`search/strip_cascade_deaths.py`,
  `search/logs/strip_cascade_deaths.log`): of the 67.0 M product edges, 36.0 M restart a component of
  the top or the bottom run (8.0 M / 9.0 M / 6.1 M / 1.8 M by the shallowest depth that dies), and
  unit 159's dual puts **mass 0 on every one of them**.
- **The 69's cascade is about 4× smaller than G's** on every window set: on G's windows 0.11 M / 1.55 M
  vertices (0.69 M / 10 M cycle rows) at depths 2 / 3, on the 165 1.6 M / 11 M at depth 3, on all 3 103
  classes 0.34 M / 3.5 M vertices and 7.4 M / 81 M cycle rows at depths 2 / 3 (×10 a level). So if the
  69's skeleton suffices (it covers 68 of G's 134 classes; the others restart it), the certificate for the
  whole conjecture is the 69's cascade on all windows at depth 4, about 8.5·10⁸ rows: unit 112's scale.
  Unit `162` tests the ladder (own d3, all d3, G d4, all d4).
- **An all-window cascade certificate must be coupled.** The cascade restarts at once on windows outside
  its sector, so it gives no depth there; on the outside classes alone the uncoupled strip LP is +1/13
  at depth 0 and only the coupling (rot, flip) brings it to −1/43 (the no-G bound). So the uncoupled
  cascade on all windows has a floor near the outside-only value at every depth. The local uncoupled run
  (69's cascade, all windows, depth 2) reached primal 0.0536 / dual 0.0543 at KKT 3·10⁻³ before it was
  stopped, about 4× its own-window 1/77.
  Unit `162` was changed before submission to run the all-window and G jobs coupled. Since any fixed g
  is sound (`CHI_ADJ`), an exact coupled certificate can be an uncoupled one with χ adjusted per window,
  which the strip-union pipeline handles once χ may carry a per-window integer weight.
- **Outside the 69, no depth is needed (exact).** The coupled depth-0 strip LP on the 3 034 classes outside
  the 69 (`hpc/units/data/not69_3034_classes.json`; G's other 66 classes, the 31 charged, the 2 938
  outside) has **η = 0 exactly**: centre LP 78 s, |T̂| = 72, D = 2²⁴, round 0; in-pipeline potential check
  PASS; independent `strip_coupled_check.py` fixed point after 25 sweeps on all 90 473 step edges
  (`results/local/not69_depth0_coupled_eta0_exact.npz`, `search/logs/strip_coupled_not69.log`). So **every
  period-2 configuration with no window in the 69 classes has density ≤ ½**. (G's other 66 classes alone:
  0 coupled, 1/17 uncoupled.) The 69's sector is the only place that needs depth, and there the cascade
  closes at depth 4. What is left for the conjecture is the mixed configurations, which is exactly what
  the coupled 69-cascade on all windows (unit `162`) measures.
  **In Lean** (2026-12-14): `period2_density_Not69_of_no_classes` (`GolDensity/StripY69Classes.lean`, 19
  generated modules `StripNot69*`, `StripY69*`), standard axioms only.
- **Unit 159, coupled:** the 69's cascade on its own windows at depth 4 with the coupling (rot, flip) gives
  η = 5.7·10⁻⁸ (KKT 8.6·10⁻⁸, 90 048 iterations, 3.9 h), so coupling neither helps nor is needed there.
- **Mixing costs at depth 1 (coupled).** The 69's cascade at depth 1 on all 3 103 classes, coupled:
  η ≈ 0.02068 (primal 0.020683, dual 0.020686; 961 229 rows, 153 484 columns; local PDHG). On its own
  windows the coupled value is 2/145 ≈ 0.0138, and outside the 69 alone it is 0 (exact). So at depth 1
  the mixed configurations add about 0.007 on top of the 69's own fakes. Unit `162` follows this to
  depths 3 and 4.
- **Ground states mix the 69 with G's other classes.** Of the 126 explicit density-½ witnesses of the
  ground-state classes (`results/local/A3x3_ground_witnesses.json`), 82 contain windows of both the 69
  and G's other 66 classes, 37 only the 69, 7 only the other 66 (`search/ground_witness_mixing.py`,
  `search/logs/ground_witness_mixing.log`). So the 69's cascade restarts inside genuine ground states,
  and near those restarts it has no depth. Whether that lets shallow fakes back in is the question of
  unit `162`'s G job (the 69's cascade on G's windows at depth 4); locally the same at depth 2. If it
  does, the skeleton has to be G's, which on all windows is about 10× larger (≈ 6.6·10⁸ cycle rows at
  depth 3 and ≈ 9·10⁹ at depth 4, from G on the 165 at depth 3 and the all/165 ratio at depth 2).
- **A fixed coupling does not transfer.** Keeping the not-69 certificate's g fixed (`CHI_ADJ`) on the 69's
  cascade at depth 1 on all windows did not converge (after 14 k PDHG iterations the value was in the
  hundreds): that g sits at or near the box (median |g| 950, 30 % at 1000), so on mixed strips its
  adjustments of up to ±4000 per window are not cancelled. The all-window certificate needs g free.
- **C-b, first step: the coupled exact pipeline with the cascade and a first-order solve.**
  `search/strip_coupled_exact.py` takes `CENTRE_METHOD=eps3` (the PDHG-only solve of the strip-union
  pipeline, with g as free columns) and saves the skeleton's definition (`skel_classes`, `cascade`,
  `nested`); `search/strip_coupled_check.py` rebuilds the cascade from it. Test: the 69's coupled cascade
  on its own windows at depth 1, `ETA=2/145`: eps3 in 17 s (|T̂| = 684), exact in round 0 (D ≈ 2³¹),
  independent check CERTIFIED (49 sweeps). So 2/145 is that LP's exact value. Negative control
  `ETA=1/73`: eps3 does not converge and no certificate is written. The C checker `csrc/implicit_bf.c`
  now takes per-window integer weights (`IMPLICIT_WX`, D·χ − D·η + Σ_T g_T(Tw) − g_T(w), built by
  `search/strip_bf_implicit.py` from the certificate): the same certificate is CERTIFIED in 26 sweeps,
  and the claims η = 1/73 and one g shifted by D/3 both fail. Still missing for the cluster scale: the
  SYM folding of the g columns.
- **Soundness needs no extension lemma.** The cascade never rejects, so the Lean hypothesis `Sound`
  (`GolDensity/StripAlive.lean`) holds for it by the induction of `sound_const`; the simulation
  certificates (`SimCert`, `ProdCert`) are not needed. The causality argument only explains why η is
  low.
- The hybrid at depth 5 (local PDHG, KKT 2·10⁻⁵): η = 0.01768, above depth 4. The restricted dual LP on
  the support of its dual gives 0.0176914 (HiGHS simplex), but its float solution has no exact counterpart
  on its own support (it meets the equations only to HiGHS's 10⁻⁷ tolerance); an exact fake would need
  the simplex basis (highspy). Not pursued: depth 4's exact fake already closes the hybrid.
- G's cascade on G's own windows at depth 2: η = 0.0096575 (KKT 8·10⁻⁸; 2.0 M rows). G's cascade has
  871 005 runs at depth 4. The question for a full proof is now whether reading every window costs
  anything beyond G's own fakes: local at depth 2 (32 M rows; stopped, see below), unit `160` at depth 3, together with
  G's own windows at depth 4.
- **Reading G's other 66 classes costs the 69's cascade almost nothing at depth 2.** The 69's cascade on
  G's windows, coupled, depth 2: η = 0.0109463 (KKT 9.8·10⁻⁸, primal 0.0109463, dual 0.0109462; 691 371
  rows, 151 855 columns; dual mass on 121 classes; `search/strip_coupled_eta.py`, local PDHG 2.1 h).
  On the 69's own windows the coupled value is 0.0109409. So the restarts inside mixed ground states cost
  5·10⁻⁶ here (0.05 %), where reading all 3 103 classes cost 0.007 at depth 1. Uncoupled, the same LP is
  η = 0.0539621 (KKT 8.5·10⁻⁸; dual mass on 12 classes, 07239 of the 69 and 11 of G's other classes:
  0e472, 2db6d, 1cee7, 0da6d, 15aad, ...), against 1/77 on the 69's own windows and ≈ 0.054 on all 3 103
  classes. So the uncoupled all-window floor at depth 2 comes already from G's other 66 classes, and the
  coupling removes it there almost entirely. Coupling is needed inside G, not only outside it. Unit
  `162`'s G job asks the same at depth 4, where the own value is 0.
- **Unit `161`: the 69's cascade is exact at depth 4 on the 69's own windows.** The eps3 pipeline (SYM,
  56.2 M cycle rows folded to 14.1 M; phase 1 + 2 in 92 s on an H200) and the exact rounding (145 147
  tight edges, 139 136 h and 17 622 φ unknowns, rank 119 895, D = 2²⁵) give η = 0 exactly, certified by
  `cycle_mean` in round 0; 308 s in all. So the cascade loses nothing against the plain depth-4 skeleton
  there, while it stays sound on every window set. The certificate is `results/local/S69_cascade_d4_exact.npz`
  (5.9 MB). Independent check (`implicit_bf`, the cascade rebuilt from its definition; 10 815 049
  vertices, 56 180 134 step edges, every step edge, not only those on cycles): CERTIFIED after 151 sweeps
  (481 s locally; `search/logs/check_S69_cascade_d4.log`).
- **Unit `162`, first jobs.** The 69's cascade on its own windows at depth 3: η = 0.0055866 uncoupled
  (= 1/179, the plain value), ≈ 0.003297 coupled (KKT 7·10⁻⁷, still running at the sync).
- **The coupling in the folded exact pipeline (C-b at scale).** By D4 averaging, the coupling terms
  Σ_T g_T(Tw) − g_T(w) range over exactly the window functions c with zero sum on every D4 orbit. The
  SYM folding (generation swap, vertical flip) keeps the LP invariant when c is constant on the orbits
  of ⟨swap, vflip⟩, and averaging keeps the zero sums. So c is parametrized by one unknown per ⟨swap,
  vflip⟩ orbit except one base orbit per class (`search/strip_cpl.py`; integer coefficients 1, −1, −2,
  −4; 161 unknowns for the 69, 321 for G, 8 409 for all 3 103 classes). `strip_group_cert.py COUPLE_C=1`
  adds them to the LP (unfolded, SYM, and LEAN_FOLD with eps3) and `strip_g3_exact.py` solves them
  exactly with φ (the integer check adds D·c per edge). `implicit_bf` checks such certificates with its
  own D4 orbit-sum test (rot90 and the reflection, not the basis). Tests: not-69 at depth 0 (uncoupled
  +1/13, eps3 finds no point) exact η = 0 by the lean path in 6 s; G minus 69 at depths 2 and 4, all
  three paths; with its own cascade at depth 3; all CERTIFIED by `implicit_bf`. Controls: without the
  coupling, with one basis entry changed (orbit sums fail) and with one u shifted by D/3, the check fails.
  Units `163` (the 69's coupled cascade on all classes at depth 4, exact) and `164` (its check) are written.
- **Unit `159` finished** (ingested; the third job cancelled on the cluster once its value had settled).
  The 69's cascade on its own windows at depth 4: η = 3.1·10⁻⁸ uncoupled (KKT 4.9·10⁻⁸), 5.7·10⁻⁸
  coupled. On the 559-class set (the 69, the 468 and the 29 phase classes) at depth 3, uncoupled:
  η ≈ 0.011409 (primal 0.011409329, dual 0.011409217 at KKT 5.9·10⁻⁷; 22.3 M rows), against 1/179 on
  the 69's own windows. The 559 set contains non-G classes, so this mixes the uncoupled outside floor
  with the cost of restarts; unit `162`'s coupled all-window job at depth 3 supersedes it. A resumed
  `strip-coupled-eta` unit now keeps its finished jobs in the outcome and re-parses old `eta` records.
- **Unit `108` (`strip-ext-core402-d2`) timed out twice** in its depth-2 LP (50 M vertices, 367 M edges,
  24 h each). Depth 1 is certified: exact slack 167360667/10737418240 ≈ 0.0155867 (density ≤ 0.50779).
  Not resubmitted: the extension skeleton on the 402-class core is superseded by the cascade.

**The skeleton of G (the 134 ground-state classes) is far smaller than the 165's**
(`search/logs/strip_hybrid_size.log`). Plain product skeleton K at depths 2/3: the 69 3 058 / 14 312;
G 8 693 / 39 993; the 165 47 620 / 563 252. The 31 charged classes (vacuum among them) make most of
the 165's skeleton.

**Read on all 3 103 classes, the hybrid stays near sector size** (`search/strip_hybrid_size.py`). The
top and bottom runs restart independently, but the run pairs stay far below K²:

| skeleton | depth | K | vertices | step edges (restart) | run pairs / K |
|---|---|---|---|---|---|
| the 69 | 1 / 2 / 3 | 916 / 3 057 / 14 311 | 0.054 M / 0.21 M / 1.24 M | 1.0 M / 4.7 M / 28 M (80–87 %) | 33 / 50 / 72 |
| G | 1 / 2 / 3 | 2 355 / 8 692 / 39 992 | 0.13 M / 0.75 M / 5.7 M | 2.5 M / 16.7 M / 134 M (80–84 %) | 41 / 73 / 128 |

Growth is ×6–8 per level, so G at depth 4 would be unit-112 scale (~10⁹ edges) and depth 5 ~10¹⁰.
That is moot unless restart fakes close at depth 5 (unit `158`, on its own windows first).

## 2026-12-13 (late): restart fakes close at depth 5; the hybrid route reopens

**The restart-on-death product of the 69 has an exact η = 0 certificate at depth 5.**
- K 79 339, 2 633 997 vertices; 5 245 375 restart edges dropped, 756 631 cycle rows.
- PDLP gives η = 2.5·10⁻¹³ in 6 min. The IPM had not finished in 10 h.
- `strip_coupled_exact.py` with `CENTRE_METHOD=highspy-pdlp`: round 0, 94 268 tight rows, D = 2²⁵,
  certified. `strip_coupled_check.py`, which rebuilds the restart skeleton itself, certifies after 376
  sweeps (`results/local/S69_restart_depth5_eta0_exact.npz`, `search/logs/strip_restart_S69_d5.log`).
- At depth 4 the same product has η = 0.00104 (0.00055 coupled). So the desynchronized restarts of
  [WS obs:adaptive](b), adjacent row pairs that restarted at different columns, no longer make fakes
  one level deeper.

**Why it matters.** [WS obs:adaptive] concluded that depth cannot be lowered locally by skeleton design,
for two reasons: (a) a skeleton that reads long sector stretches must reject what the sector rejects,
and (b) restart fakes. (b) is gone at depth 5 on the 69. (a) says the skeleton must be the whole
sector's (the 165's), not a sub-sector's.
- The hybrid is then the 165's depth-5 extension skeleton made total (restart on death, restart edges
  kept) and read on all windows. It never dies, so `period2_density_of_regular_cert` applies with no
  core rounds and no block lemma.
- Its size is the sector's, not W*'s. Outside windows only restart the runs, so most outside-only
  vertices sit at the start state.
- The 165's up automaton has 1 104 / 5 584 / 52 247 states at depths 1–3 (the 69: 483 / 1 078 / 3 464
  / 12 701 / 25 945 at depths 1–5).

**Words do not replace the depth step here**: the 69's restart product at depth 4 × AC{5555, aaaa} has
η = 0.0010434 (K 35 482, 326 382 rows, PDLP), the same as at depth 4 without words. So the hybrid needs
a true depth-5 skeleton. Gen's depth-2 up automaton did not finish within 2 h (the proxy's took 9 s).

**Open, in order** (unit `158`, and locally):
1. The hybrid on the 69's own windows at depth 5. Its cycles include rows whose extension dies once per
   period, which the restart product excludes.
2. The same skeleton on the 559-class set (69 + 468 + 29 phases, no other class of the 165), which the
   W* chain certified through core160.
3. The 165's restart product at depth 5.
4. The full hybrid.

## 2026-12-13 (night): the W* note [WS]; an implicit pipeline (E.1–E.3); depth-reduction tests

**[WS] evaluated** (ROADMAP section 4d). The main line is one plain certificate on the final core W*
(block lemma, in Lean); gluing is the fallback. Two corrections to our side:
- Phase-aligned cut delays need only alignment mod p ([WS lem:phase]).
- The common-cause conjecture is automatic for the gauge half: co-cyclic triple cycles carry zero
  mismatch, so their gauge rows never bind.

**E.1–E.2: implicit product and streaming check** (`csrc/implicit_bf.c`, `search/strip_bf_implicit.py`).
- The reachable product vertices live in a hash table, and edges are regenerated from the window
  bitmap and the skeleton table on every sweep. In-place integer Bellman–Ford with OpenMP.
- On the κ₆₉(09d4e) = ½ certificate (depth 5, bonus scale 2), it is CERTIFIED after 139 sweeps (the
  numpy check needs 277). It sees the same 1 021 534 step edges; the check itself takes 20 s on
  4 threads. With bonus scale 1 it does not certify.
- Unit `154` runs it on unit 112's certificate.

**E.3: core rounds on an implicit product** (`csrc/implicit_core.c`, `search/strip_core_implicit.py`).
- Iterative Pearce SCC over generated successors. A row pair's state is the pair (up, down) of
  extension-automaton states (C tables from `ext_automaton2`), so no joint skeleton table and no edge
  list are built.
- Identical cores to `strip_cycle_core.py`: the 69 at depth 2, and all 4 rounds of the 655-class set
  at depth 1 (465, 448, 446, 446; vertex counts equal up to the terminal vertex). 9× faster.

**Unit 112's log** confirms the [WS] memory diagnosis. The Python skeleton with words took 740 s
(K = 3.76 M). Phase 1 ran over all 504 M folded rows (2.0·10⁹ nonzeros) only to select 3.37 M candidate
rows. Phase 2 then certified after adding 36 053, 7 334 and 353 rows in three rounds.

**W.3 (coupled depth 3 plus words, on the 69).**
- The coupled (3,3) LP gives η = 0.0037957 (the known value). Its interior dual puts mass on 01bbd
  0.100, 07278 0.079, 0dbe9 0.072 and 03532 0.047: the same classes as the depth-4 restart and gauge
  fakes.
- Top and bottom word frequencies of the fake agree to 10⁻⁹ up to length 3. At length 4 they differ
  slightly (cc51 against cca2, L1 7.8·10⁻⁴).
- One-sided words appear at length 5 (235c8 on top rows only, its flip 4ca31 on bottom rows only) and
  at length 7 (d5570f5 / eaab0fa).
- Round 1 uses AC(F₁), F₁ = the 12 words of their closure under reversal, generation swap and
  vertical flip; K 14 312 → 14 514.

- Round 1 gives η = 0.0033030 (−13 %). The new fake has one-sided words at lengths 4 (8a2a / 4515), 5
  (13544, 4c511, 8ca23) and 7 (80f0e8a, 20f0b2a, a0f0b2a, a0f0e8a, the "0f0" family).
- Round 2, AC(F₂) with 52 words: η = 0.0029928 (−9 %).
- Two rounds without halving η: the [WS] stop rule is met, and **W.3 is negative**. The fake's classes
  are unchanged. Removing one set of one-sided words exposes others of similar length, so the
  imbalance is vertical, and depth 4 stays necessary for the sector.

**E.4, row generation (prototype `search/strip_rowgen.py`, oracle `csrc/pos_cycles.c`)**: negative in its
cutting-plane form.
- On the 69 at depth 4 (joint run K 60 537, 417 858 cycle edges), warm-started from the lifted depth-3
  table, a boxstep with Howard pricing and near-tight rows makes no serious step in 150 rounds. The max
  cycle mean stays at 5.59·10⁻³, and the row set grows to 16 %.
- The LP is degenerate and its cycles are long.
- eps3's phase 1 is the robust way to pick candidates, so the target is its storage.

**E.4, LEAN_FOLD** (`search/strip_lean_fold.py`). The SYM-folded rows are built straight from the
product arrays: edge orbits come from vertex offsets plus letter-mask popcounts, and nothing uses the
full matrix A.
- Equal to `A[rep] @ P` on the 69 at depths 3 and 4 × words (`strip_lean_fold_test.py`).
- End to end the same exact certificate (φD identical), certified independently by `implicit_bf`.

**E.3 on the full window set, locally.** Round 1 at depth 1 keeps 2 590 of the 3 103 classes. The
product has 5.37·10⁸ vertices, 5.73·10⁹ edges (5.00·10⁹ on cycles) and 5.98·10⁷ components; the up
automaton has 112 525 states. 26 GB, 20 min (unit 110's job, which was sized at 660 GB).

**Restart at depth 5**: no result within 10 h (killed); the route is closed by [WS obs:adaptive](b)
anyway.

**LEAN_FOLD memory, the 69 at depth 5** (`/usr/bin/time -l`, SYM + EPS3, group 01bbd): lean 1.62 GB peak
against 1.86 GB full, identical φD, 266 s against 263 s. At this size the fold is not the peak; unit
`156` measures it at K = 3.76 M, where the full A dominated (728 GB).

**W.1/W.2 on the full set and on the 655-class proxy.**
- Full set, round 2 at depth 1 does not fit locally. With 2 590 classes the up automaton has 167 860
  states, *more* than the 112 525 of all 3 103 classes: removing windows removes the merges of the
  minimal automaton. The product exceeds a 2³⁰-slot table (6.4·10⁸ vertices at load 0.6). Unit `155`
  continues on bigmem.
- **Sandwich check**: Gen (1 920 genuine torus classes) lies entirely in the full set's round-1 core.
- 655 proxy (the 165, 468 depth-0 neighbours, 29 phase classes): depth-1 fixpoint 446, then (2,1)
  rounds 446 → 444 (fixpoint; product 1.07·10⁷ vertices, 47 s, 6.5 GB). Of the 444, 434 are genuine
  tori classes, and the 165's two non-genuine charged classes (08bba, 017f4) are out. So the class set
  is tight already at depth 1–2: depth does not shrink a mixed core much.
- What grows is the automaton: the 446 core has 4 884 / 145 673 / 4 475 326 up states at depths 1–3
  (×30 per level), against 483 / 1 078 / 3 464 for the 69. **Gen itself has 122 040 up states at
  depth 1** (all admissible windows: 112 525). At ×30 per level a depth-4 skeleton on W* ⊇ Gen has
  10⁹–10¹⁰ states, beyond the implicit memory model's cap (≈ 3.6·10⁸ states on 900 GB).
- The (2,2) rounds go on to 444 → 435 → 433 (fixpoint; 7.0·10⁷ vertices, 13.5 GB, 6 min). Of the 433, 425
  are genuine. **[WS conj:tight] fails there**: U₁, U₂, U₃ = 4 541 / 139 858 / 4 346 236, growth ×31
  per level on the proxy's own W*₂ (conjectured ≤ 5). Final cores are loose, so K(W*₄, 4) ~ 10⁹–10¹⁰.
- **Gen is a fixpoint**: one implicit round at depth 1 keeps all 1 920 classes (5.76·10⁸ vertices,
  6.2·10⁹ edges, 25 min, 26 GB), as the sandwich predicts.
- **Unit `154`**: unit 112's certificate is CERTIFIED by `implicit_bf` (98 sweeps over 1.28·10⁹ step
  edges regenerated per sweep; 12.9 GB table; 650 s on 32 threads). The memory model holds.
- **Depth cannot be confined to SCCs of the skeleton.** Refining to depth 4 only inside chosen SCCs of
  the depth-1 automaton (restart at entry, which lies on no cycle, so no restart fakes) needs a
  non-trivial SCC structure. Gen's depth-1 up automaton is one giant SCC (121 408 of 122 040 states).

**C.5: the outside bound relative to G.** The 31 charged classes of the 165 (vacuum among them) never
occur at density ½ (unit 112). Adding them to the 2 938 outside classes leaves the coupled depth-0 LP at
**η = −1/43 exactly**: the same value, same 5 828-vertex invariant
(`results/local/noG2969_depth0_coupled_eta-1_43_exact.npz`; in-pipeline check PASS, independent
Bellman–Ford 28 sweeps; control −2/43 not certified; `search/logs/strip_coupled_noG.log`). So **a
period-2 configuration with no window in G (134 classes) has density ≤ ½ − 1/86**. The split is now
G | everything else, and a glued proof needs the proximity to G only (W.6 with TARGET=G). Lean modules
`StripNoG*`, `StripG134`, `StripG134Classes` are generated by the same three exporters as Out₀.
**In Lean**: `period2_density_NoG_of_no_classes` (hypothesis `¬ InG134 (winCode x j i)` everywhere ⇒
density ≤ 21/43), standard axioms only. 19 modules built one at a time in 1.2 h; the eight
admissibility shards peak at 13.3 GB each.

## 2026-12-13 (late night): the Peierls condition inside the sector; gauge conditions for cuts

- **Unit `112`: the sector's ground-state set is G = 134, rigorously** (job 28324243, 2.3 h on one H200;
  `runs/strip-kappa-A3x3-charged31/`). Unit 103's LP (the 165 at depth 4 × AC{5555, aaaa}) with
  excess χ + (1/1000)·1[window in the 31 classes outside G] (27 static/complementary fillers of `base`,
  09d4e, 019ad, 02699, 08fa3; bonus on 476 197 087 of 1 279 951 798 window edges).
  - eps3: phase 2 converges in 4 rounds of row generation (C 3.37 → 3.41 M rows); exact rounding in
    round 0, |T̂| = 101 261 (the same count as unit 103), rank 65 616, denominator 2²⁶, **exact slack 0
    on all 1 065 019 872 cycle edges**.
  - So every configuration with windows in the 165 has density ≤ ½ − f/2000, f the frequency of the
    31 classes' windows. With the 134 explicit oscillators: **the classes that occur at density ½ in
    the sector are exactly the 134** ([BS conj:peierls] with zero set G, inside the sector).
  - Independent check: unit `153` (new kind `strip-bf-check`, `search/strip_bf_check.py` on the
    cluster); tested locally on the κ₆₉(09d4e) = ½ certificate (277 sweeps, 1.02 M step edges).
  - **Memory: 728 GB MaxRSS** (2 h 17 min). At K = 3.76 M that is about 190 KB per skeleton state, so
    the eps3 pipeline on one 900 GB node is capped near K ≈ 4.5 M. Unit `111` (165 + 0064b + 0385c,
    K = 7.06 M) would need about 1.4 TB and is cancelled. Unit `152` fits only if unit `151`'s
    depth-4 core stays under that cap.
- **The restart fake is a balance defect, not a restart cycle.** The restart product of the 69 at
  depth 4 (η = 0.00104) puts 95 % of its optimal dual mass on edges leaving plain-product vertices,
  and 5 % on vertices that only restarts reach. Restart-only vertices form their own strongly connected
  components, so the fake is a combination of plain cycles that is unbalanced in its φ usage (top
  role against bottom role) and a little restart-only mass that rebalances it. The plain LP has no such
  rebalancing, hence η = 0 there.
- **Gauge conditions for cuts** (`search/strip_gauge_lp.py`). A cut restarts row pair u at a
  row-dependent column. In strip row (u, u+1) the plain LP applies from the later cut, so u is read by
  two runs started at different columns: V1 (top role) and V2 (bottom role). The strip sums then
  telescope up to Σ φ(V2) − Σ φ(V1), with this sign. After transients, V1 uses top-role cycle pairs and
  V2 bottom-role ones, so the cost is bounded iff every cycle of that restricted pair product has
  φ(V2) − φ(V1) sum ≤ 0. Equivalently, ψ on pairs with φ(k2, g) − φ(k1, g) ≤ ψ(p) − ψ(p′) (one-sided;
  `GAUGE=eq` asks for equalities). Pairs are those reachable from (k, start) and (start, k) for every
  state k, a superset of what occurs.
  - Phase-split cycles are common. The 69's skeleton has 26 556 off-diagonal pairs on cycles at
    depth 4, in 758 components, touching half of the bulk states (`search/strip_gauge_pairs.py`).
  - On the 69: free at depths 1 and 2 (1/68, 1/77, plain values). Depth 3: 0.006452 one-sided,
    0.006471 two-sided, against the plain 1/179 = 0.005587. **Depth 4: 0.0018 two-sided** (plain 0).
    So this pair condition is not free. It is, however, stronger than needed.
- **The exact gauge condition is free** (`search/strip_gauge_triple.py`). The pair condition fails for
  two reasons.
  - Not every pair cycle is realizable. V1 must be the top run of a path of strip row (u, u+1), and V2
    the bottom run of a path of strip row (u − 1, u), on the same letters of u.
  - It ignores the slack. Over a box, Σχ = Σ over strips of (η + telescoping − s_e) with
    s_e ≥ 0, so row pair u's mismatch can be paid by half the slack of each strip row it lies in.

  The exact condition lives on the **triple product**. Its vertices are pairs (v2, v1) of strip-product
  vertices (v2 in strip row (u − 1, u), v1 in (u, u + 1)), and its edges are pairs of edges reading the
  same letter of u. The condition is ψ on its vertices with
  φ(kk(e2), g) − φ(k(e1), g) − s(e2)/2 − s(e1)/2 ≤ ψ(q) − ψ(q′) on every edge of a strongly connected
  component. Components where the two runs of u agree are automatic: equal states stay equal, and
  s ≥ 0.
  - On the 69: depth 1, 1/68 (130 gauge rows); depth 2, 1/77 (825 599 triple vertices, 5 982 rows);
    **depth 3: η = 1/179, the plain value** (5.9·10⁶ triple vertices, 123 030 rows in 2 588
    components, 22 min). Depth 4: 1.74·10⁷ triple vertices, 623 240 rows in 30 442 components; solving.
  - Meaning: if the plain η is kept with the exact condition, a sector certificate can be cut at
    row-dependent columns (each row pair restarted where its band leaves the sector) at a bounded cost
    per cut, with no synchronization. What it does not settle: the columns where only one of u's two
    strip rows is in the sector are read by another certificate, so a slanted interface needs the same
    condition between two different certificates (interface tension, B.12).
  - **Depth 4: η ≈ 0.00096** (PDLP, 1.74·10⁷ triple vertices, 623 240 gauge rows in 30 442 components;
    25 min). Control: PDLP on the plain depth-4 LP gives −8·10⁻¹², so the value is real. The word
    factor AC{5555, aaaa} gives the identical value (the triple product barely changes). The 69's exact
    depth-4 certificate as found violates the condition (Bellman–Ford on the triple edges finds positive
    cycles; `CERT=` mode).
  - **Decode (`DUAL=1`): it is the restart fake.** 94 % of the dual mass is on strip rows, on the same
    classes as the restart product's fake (η 0.00104): 01bbd 0.09, 07278 0.08, 0dbe9 0.07, 03532,
    0523d, 03d98, 28fc7, 02e99, 08bf5, … The other 6 % is on gauge rows, in phase-split components
    that come in pairs exchanged by the generation swap (letters of u 5 ↔ a). The rows of u there are
    short periodic words dominated by letter 5 (resp. a), a row pair with still live cells in one row,
    on cycles of 50–100 edges. So the restart and gauge obstructions are one phenomenon, on short
    periodic rows. That is where a delayed restart can put the later run in the earlier run's phase.

## 2026-12-13 (night): the 160-class proxy is certified; a sector skeleton read on every window

- **The 160-class proxy core has an exact certificate with η = 0 at depth 4**
  (`results/local/S69p468ph_core160_d4_exact.npz`; `search/logs/strip_bf_check_proxy160_d4.log`).
  - The set: the iterated depth-1…4 core of the 69, the 468 depth-0 neighbours of the 165, and the 29
    classes of the four SAT outside phases (`search/logs/strip_joint_core_69p468ph.log`,
    `search/strip_cycle_core.py`). It keeps all 69 sector classes and 91 outside classes, all 29 phase classes among them.
  - The certificate: K 184 360 product states, 1.49·10⁶ cycle edges, and a tight set of 141 309 edges.
    The 69's own φ does not carry over (exact η = 0 fails after 1 690 s). The centre LP (SYM, SCC_ONLY)
    gives round 0: rank 110 361, common denominator 2²⁵.
  - Checked independently: a numpy integer Bellman–Ford over all 3.51·10⁶ step edges (no SCC restriction)
    reaches a fixed point after 157 sweeps.
  - **Consequence (B.13, computer-assisted):** every period-2 configuration whose windows all lie in
    the 69 + 468 + 29 classes (559 admissible classes) has density ≤ ½. The proof is core rounds by
    rank functions, then the block lemma with this certificate. It is the first certified set that
    mixes the sector, its walls and outside phases. The Lean form needs the rank tables of the 19
    rounds and a numbered certificate of 1.6·10⁶ vertices, which is beyond one kernel `decide` (the 69's
    depth-4 one has 1.6·10⁵).
- **A sector skeleton read on every window** (`SKEL_CLASSES` in `search/strip_coupled_eta.py`).
  - Construction: take a sector's up × down extension skeleton and make it total. On death it
    restarts from the start state, and if that dies too it stays at the start state. It never
    dies, so it is locally sound for every window set. Read it on all admissible windows: then no
    core rounds and no block lemma are needed, only `period2_density_of_regular_cert` with
    `alive = True`.
  - On the 69's own windows it reproduces the plain η at depths 1 and 2 (1/68, 1/77). Adding the 29
    phase classes changes nothing: 1/68 and 1/77, with dual mass only on sector classes.
  - Viability hinges on the restart fakes. The restart-on-death product of the 69 has η = 0.00104 at
    depth 4, against 0 plain. The coupled version is running, and so is the uncoupled one at depth 5.
  - **Read on all 44 919 admissible windows at depth 1, the hybrid has η = 1/18** (53 920 vertices,
    961 229 cycle rows, 9 min), against the 69's own 1/68. The optimal fake lies **entirely in the 165** (half of its mass on the 69, half on
    165 classes outside the 69: 0e472, 1cee7, 0da6d, 15aad, 03a1d, 0d66b, all in the 165). So it is the
    sector read through a smaller sector's skeleton with restarts, not an interface with the outside.
    (Corrected the same day: these six were first misread as outside classes.) For comparison, the full set at depth 0 is 1/11 uncoupled and 1/31 coupled.
  - **Coupled, the hybrid at depth 1 gives η = 0.0207** (961 229 rows, 84 min), against the 69's own
    2/145 = 0.0138 coupled and the full set's 1/31 = 0.032 at depth 0 coupled. Coupling takes the
    interface gap from a factor 3.8 (1/18 against 1/68) to 1.5. The fake is spread over 281 classes, but
    of the top 40 classes' mass 0.72 is on the 69, 0.15 on the rest of the 165 and 0.013 outside the
    165 (026f0, 052fc). It is a sector fake. The comparison that matters is therefore the hybrid
    with **the 165's** skeleton against the 165's own depth-1 values (0.0149 uncoupled, 0.0134 coupled);
    running (5.9·10⁶ cycle rows).
  - **Hybrids are not monotone in depth.** The 69's skeleton at depth 2 on all windows (uncoupled,
    4.6·10⁶ cycle rows, IPM 2.1 h) gives η = 0.0591, *above* depth 1's 1/18 = 0.0556. Its fake lies
    entirely in the 165 again (0.55 of the mass on the 69, 0.45 on the rest: 0e472, 1cee7, 0da6d, 15aad,
    03a1d, 0743a, 0d66b, 03c1e). A deeper skeleton rejects more, so it restarts more, and the restart
    fakes grow with it. Depth is not a reliable lever for a hybrid whose sector is smaller than the
    sector of the windows it reads.
  - **One CEGAR step** (those six classes added to the skeleton, 75 classes, K 978): η = 0.0368
    (≈ 1/27), 1 064 499 cycle rows, 13 min. The new fake is diffuse: dual mass on 305 classes, the
    largest 0.06 (01bfc, 01bbd, 0cf69, …); of the top 40 classes' mass, 0.26 is on the 69, 0.15 on the
    rest of the 165 and 0.26 outside the 165. Class-by-class growth of the skeleton converges slowly, and
    its limit is the full set's own depth-1 η, which is at least the 165's (0.0149 uncoupled).
  - The hybrid × the four generation-relaxed depth-1 automata of all windows (139 states each) is too
    large: the product build passed 13 GB at depth 1 and was stopped.
  - **The restart fakes bound every hybrid.** Inside the 69, the restart product at depth 4 has
    η = 0.00104 against 0 plain, and any hybrid on a larger window set contains it. Restart fakes are
    row-pair words of sector windows that cannot be extended inside the sector, so in a real
    configuration they sit next to a defect in the extension rows. The LP must charge them to that
    defect through φ, i.e. the defect costs κ. Running: restart at depth 5, restart coupled at depth 4.
  - **Coupled restart at depth 4 on the 69: η = 0.00055** (326 368 rows, 253 485 columns, IPM 2.9 h),
    against 0.00104 uncoupled and 0 plain. Coupling halves the restart fakes but leaves them, so a
    total-restart hybrid cannot certify at depth 4 even coupled. Depth 5 uncoupled is still running.
  - **What the restart fakes are, and a constraint on any fix.** A product vertex carries two runs,
    k on the upper and kk on the lower row pair of a strip row. φ telescopes vertically only if the
    run on a row pair is a function of that row pair's word alone: φ(kk, bot c) in strip row i must cancel
    φ(k, top c) in strip row i + 1, which reads the same row pair. So restarts must be per row pair.
    Synchronized restarts (both runs restart when either dies) would break the telescoping and are
    unsound; a variant was written and withdrawn the same hour. With per-row-pair restarts, the runs
    of two adjacent row pairs restart at different columns. The restart fakes live on such
    desynchronized pairs (k, kk), which the plain product never reaches. More memory after a restart
    (restarting on the last r letters) keeps each run a function of its own word, so it stays sound. It
    does not remove the desynchronization, since a run restarted at column j is the plain run started
    at j. Remaining levers: depth (5 running), coupling (halves them at 4), or a skeleton deep enough
    that the defect causing a death is seen by both row pairs.
- **Coupled certificates are in Lean (B.10)** (`GolDensity/StripCoupled.lean`,
  `GolDensity/StripCoupledCert.lean`; standard axioms).
  - *Averaging* (`period2_density_of_coupled_strips`). Each of the eight images `x ∘ σ` (σ a signed
    permutation, `lmap`) gets strip potentials for its excess plus the coupling term
    `cplAt G y u = Σ_T G_T(W(y ∘ τ_T, τ_T⁻¹ u)) − G_T(W(y, u))`, on the box σ maps onto Q. Summed over
    σ, the coupling terms cancel (`sum_cpl_images`: σ ↦ σ τ_T permutes the group). The level C may be
    negative, so certificates with η < 0 give density ≤ ½ + η/2.
  - *Window-valued excess* (`CertW`, `EdgesW`, `word_boundW`) and *the numbered checker*
    `TabCert2C`: `TabCert2` plus a table `cpl a b d` that enters every window edge.
  - *Windows under the symmetries.* `mv3 s` moves a letter triple through `wbit` (`W3_lmap`: the window
    of `y ∘ lmap s` at q is `mv3 s` of the window of y at `lmap s q`). `closedOK` checks the lists are
    closed under all eight, and `cplOK` checks `cpl = G_R∘R − G_R + G_F∘F − G_F` window by window.
  - `TabCert2C.density`: with these checks and a sound skeleton, every configuration with windows in
    the lists has density ≤ ½ + η/2.
  - Exporter: `search/strip_lean_export_coupled.py`, depth 0 for now. It checks that Lean's `mv3` for
    R and F equals `pairwin.rot90_table` and the flip table on every window.
  - First instance: the outside bound (2 938 classes, η = −1/43), module `GolDensity/StripOut0*`.
    5 828 vertices; the data module builds in 98 s, and the vertex and window checks are building.
  - **Kernel memory.** The kernel's caches live for one declaration. Checking closure under all eight
    symmetries for one first letter (~670 windows) costs 36 s and 5.7 GB, so eight first letters in one
    theorem peaked at 48 GB. Fixes: one theorem per first letter (`all_range_of_forall`), and closure
    checked under the generators only (`closedGenRow`). The other six are words in `mulR`, `mulF`
    (`winOK_lmap_gen`), so the check is 4× cheaper.
  - **From windows to period-2 configurations** (`GolDensity/StripSplit.lean`, `winOK_of_split`):
    every admissible window lies in the 165 (`StripY165`, 1 769 windows) or in Out0's lists (43 150).
    This takes 64 kernel evaluations of `admList` (one per first letter, ~80 s and ~13 GB each,
    `StripOut0Adm*`). Then `period2_density_Out0_of_no_Y165`: a period-2 configuration with no window
    in the 165 has density ≤ 21/43 = ½ − 1/86 (`search/strip_lean_export_split.py`).
  - **Done (2026-12-13): B.2 is a Lean theorem.** `Out0_density` and `period2_density_Out0_of_no_Y165`
    compile with the standard axioms only. The checks took 25 min (vertex blocks 5 min, window checks
    17 min) and the split 40 min (~35 s per first letter).
- **Sliding-window potentials** (`LETTER_PHI=n`: φ on the last n letters) on the 69 at depth 4:
  η = 3/49 (n = 1), 1/27 (n = 2), 1/73 (n = 3), against 0 with the skeleton state. The gap shrinks
  about 2.5× per letter, so letter windows cannot stand in for the skeleton state at practical n.

## 2026-12-13 (evening): W* is large; potentials depend on the skeleton state

- **A lower bound for the final core W*** (`search/genuine_classes.py`, `results/local/genuine_classes.json`,
  `search/logs/genuine_classes.log`).
  - *Why it holds.* Every class of a doubly periodic period-2 configuration lies in every round's
    core. Its row-pair words are periodic, the deterministic skeleton enters a cycle on each of
    them, and that cycle reads every window of the word. Local soundness keeps the run alive,
    by induction over the rounds.
  - *Method.* One incremental SAT solver per torus lattice (R × C, shear s; all Hermite normal
    forms of area ≤ 48, then R × C up to 10 × 12). Each class not yet seen is asked for as the
    window at the origin (18 unit assumptions), and a solution marks every class it contains.
  - *Result so far:* **1 388 classes**, 161 of the 165 and about 1 225 outside them. So W* has at
    least 1 388 classes, against 160–402 in the proxies of B.13.
  - The depth-0 core of all admissible windows keeps 3 079 of 3 103 classes. At depth 0,
    2 729 of the 3 034 classes outside the 69 are removable one at a time.
- **Skeleton growth per depth** (up automaton states, depths 1, 2, 3):
  - the 160-class depth-4 proxy core: 1 821, 6 684, 18 010;
  - the 402-class depth-2 core: 3 959, 101 807, 3 007 779 (×26, then ×30);
  - the full window set at depth 1: 112 526.

  Cores that are already tight grow slowly; looser sets grow 25–30× per depth. So a plain depth-4
  certificate on W* (unit `122`) is in reach only if W* behaves like the 160 core. Unit `121`
  now stops at `max_up` 3·10⁶ (`MAX_UP` in `search/strip_cycle_core.py`) and records the size.
- **Gauge tests for gluing** (B.11, B.12; `search/strip_gauge_pi.py`, `LETTER_PHI` in
  `search/strip_coupled_eta.py`).
  - *Ground-state rows synchronize.* On the 69 row-pair words of the genuine density-½ witnesses
    that the 69's depth-4 skeleton reads, runs from every rotation (cuts at every column) enter
    cycles with the same φ per letter. Likewise for all 47 live primitive words of period ≤ 5.
    So the non-synchronizing walks of B.11 are not genuine rows, and moving cuts on genuine rows
    cost O(1).
  - *Potentials need the skeleton state.* With φ(k, g) = α_g (letters only; the skeleton only
    prunes, the vertex potentials h stay free), the 69's η is 1/15, 1/15, 0.0634 and 3/49 at depths
    1–4. The plain value at depth 4 is 0.
  - On the ground-state words, the certificate's φ per letter is not affine in the letter
    frequencies (best fit off by 0.13; values ±0.5, ±0.2, 0).

  So certificates with different skeletons cannot share potentials. A switch between them at a
  row pair u costs about M·Δπ(u) per block, which is the B.11 estimate of 1–3 per unit length.

## 2026-12-13 (later): the block lemma: plain certificates suffice for the plane (B.13)

- **Restart-tolerant LPs fail at depth 4, for a structural reason** (`search/strip_restart_only.py`).
  Plain vertices are closed under genuine steps, so restart-only vertices form their own components:
  20 at depth 2, 302 at depth 3, 3 334 at depth 4, with 476, 24 780 and 105 424 cycle edges. On
  99.2 % of these edges both the top state and the bottom state lie on plain cycles; only the pair
  is new. The cause: on a periodic word the skeleton's orbit can have a multiple of the word's
  period (the extension contexts carry a phase), so runs started at different columns sit in
  different phases. Restarts at row-specific columns therefore create every relative phase, and at
  depth 4 a balanced circulation uses them (η 0.00104 where plain is 0, 98 min). The exact
  cut-and-restart product (all admissible windows, `search/strip_cut_product.py`) agrees with plain
  at depths 1–3 (1/68, 1/77, 1/179; all 69 classes on cycles).
- **Block lemma.** Let W* be a window set, and d, the skeleton, η, h, φ an LP certificate on the
  **plain** product of W* (coupled or not). Suppose every strip (three consecutive rows, any width)
  of a configuration x contains at most B windows outside W*. Then the density of x is at most
  ½ + η.
  - *Proof.* Take an n × n box and a block width M; restart every row pair's run from the start
    state at columns 0, M, 2M, … (all rows at the same columns).
  - In a block, row pair u's run can die only if the (2d + 2)-row band around u has a window
    outside W* in the block's columns or the column just before. Otherwise the actual rows extend u
    inside W*, as the skeleton requires. So each outside window breaks at most 2(2d + 2) (row pair,
    block) incidences, and there are at most 4(d + 1)·B·n breaks in the box.
  - Call a row pair broken in a block if its run dies there, or if a strip containing it reads a
    window outside W* there. Within a block, a maximal vertical chain of unbroken row pairs gives
    plain-product paths from the start vertex for each of its strips. Each path has ≤ #SCC
    non-cycle edges, so Σ(χ − η) ≤ C′ + Σφ(lower run) − Σφ(upper run) per strip, with C′ fixed by
    max|h|, max|φ| and #SCC. Summed down the chain, the φ terms telescope to two row sums of at
    most M·max|φ| each.
  - Strips touching a broken row pair are bounded directly: |χ| ≤ 1 per cell, and the coupling
    terms g by max|g| per window, so their g terms still cancel over the D4 orbit. That is O(M)
    per break.
  - Total: Σχ ≤ ηn² + n²C′/M + O(M·n) + O(n·M·max|φ|). So the density is
    ≤ ½ + η/2 + C′/(2M) + O(M/n). Let n → ∞, then M → ∞.
  - The existing `period2_density_of_regular_cert` is the case B = 0 (no breaks; it is stated
    with block width w + 1).
  - **In Lean** (`GolDensity/StripDefects.lean`, standard axioms). `box_excess_le_defects`: a bad
    (strip, row) pair costs w + 2M, since its telescoping step is skipped. With at most K bad strips
    per row, `period2_density_of_strip_potential_defects` gives the L1 bound unchanged, and
    `period2_density_of_regular_cert_defects` the L2 bound. A pair is `Good` when its windows are
    valid and the two skeleton runs it reads stay alive. `period2_density_le_half_of_regular_cert_defects`:
    η = 0 plus a K for every width gives density ≤ ½. The Lean version averages over all strip
    offsets, as L1 does, instead of a single grid; the bad pairs per row are then those within w + 3
    columns of an outside window in the band, which is still ≤ K.
  - **Coded form with local soundness** (`GolDensity/StripDefectsCode.lean`, standard axioms).
    `LSound`/`LSound2`: an extension skeleton of depth d stays alive on the row pair (i − 1, i) for n
    letters from column a − 1 when the windows centred at rows i − d … i + d − 1, columns a … a + n,
    are valid. `SimCert.lsound` and `ProdCert.lsound` derive it from the **same checks** as
    `SimCert.sound` and `ProdCert.sound`, so existing and future skeleton checks give it with no new
    data. `TabCert2.density_half_of_lsound_sparse`: a numbered certificate with η = 0 and a locally
    sound skeleton bounds by ½ the density of every configuration with at most Bw invalid windows in
    each row (a bad strip needs an invalid window in a (w + 4) × (2d + 1) box, so each row has at most
    (2d + 1)·Bw·(w + 4) bad strips).
  - **The counting in Lean** (`GolDensity/StripCount.lean`, standard axioms). `RankOK`: a rank on
    an invariant of the plain product that never decreases along an edge, rises on windows outside
    the next set, and is bounded by R. `rank_path`: one segment read from the start state has at most
    R dropped windows. `row_count`: one round, B_{t+1} ≤ 7(2d + 1)B_t + ((2d + 1)B_t + 1)R. The
    segments are the groups with equal numbers of bad columns below them, and elements within 3
    columns of a bad column are counted separately. `rows_count_chain`: T rounds from B₀ = 0.
  - **`period2_density_half_of_core_chain`: the whole reduction in Lean.** Assume:
    - every window of x lies in `vls 0`;
    - rounds t < T carry `RankOK` on skeletons with `LSound2`;
    - a numbered certificate (`TabCert2`) with η = 0 and a locally sound skeleton certifies `vls T`.

    Then x has density ≤ ½. The rank checker is `RankTab` (`GolDensity/StripRank.lean`). It numbers
    the product vertices (a, b, k, kk) by key, each with its rank and its successors by number,
    plus a table of the vertices after the first two letters. `RankTab.rankOK` derives `RankOK` from
    the vertex checks and the start checks. The vertices after two and after three or more letters
    are merged, which is harmless: they have the same successors. What is left is computation and
    data: `vls 0` (the admissible windows,
    containing every window of a period-2 oscillator), a Bool table checker that implies `RankOK`
    (like `TabCert2.vertOK`), the export of each round, and the certificates (units `110`, `121`,
    `122`).
  - **The start set in Lean** (`GolDensity/StripAdm.lean`, standard axioms). `admOK a b c` mirrors
    `pairwin.admissible_table` cell by cell: for each of the 9 cells and both directions of time,
    some count e ≤ (neighbours outside the window) of hidden live cells makes B3/S23 give the
    other phase. It equals the Python table as a set (44 919 windows; checked by a mirror in
    Python). `winIn_admList`: every window of a period-2 configuration is admissible (e is the
    actual number of hidden live neighbours). `period2_density_half_of_core_chain_p2`: core rounds
    from `admList` with rank tables, local soundness, and a final η = 0 certificate imply that
    every period-2 configuration has density ≤ ½. **In Lean the conjecture now reduces to finite,
    decidable data.** The size of that data is the open question: unit `103` has 1.5·10⁹ edges.
  - **The chain on real data** (`GolDensity/StripS69D0.lean`, `GolDensity/StripS69Chain.lean`,
    standard axioms). The setup: the 69 classes plus a set S of outside classes, read at depth 0
    (letter-pair graph, no skeleton, so local soundness is trivial).
    - 2 729 of the 3 034 outside classes have no window on a cycle there.
    - Greedy in class order, a joint S of 1 692 classes keeps all of its 24 537 windows off cycles.
    - The ranks are longest paths in the condensation (R = 74, 3 653 strong components).
    - `search/strip_lean_rank0.py` exports them as a `RankTab`: keys, successors and the first table
      are formulas, ranks and the windows of S are tables. Its 4 096 vertex checks take 55 s in the
      kernel.
    - With `S69d4T` (η = 0) and `S69a_lsound2` (local soundness of its skeleton from the existing
      `SimCert`/`ProdCert` checks), `S69D0_density_half`: every configuration whose windows lie in
      these 1 761 classes has density ≤ ½.

    This is the first kernel-checked bound that admits windows outside an η = 0 sector: they occur
    boundedly often per row, and the block lemma absorbs them.
- **Counting (why B is finite).** Let W₀ be all admissible windows, and W_{t+1} the windows on
  genuine cycles of the free product of W_t at depth d_t. Here runs restart on death, cuts are
  made at windows outside W_t, and the free product is the set of vertices reachable through
  steps, restarts and cuts.
  - Between consecutive restarts or cuts, a strip's path meets ≤ #SCC non-cycle edges.
  - Restarts of u need an outside-W_t window within d_t rows.
  - So B_{t+1} ≤ B_t + (2(2d_t + 2)B_t + 1)·#SCC_t.
  - By the simulation lemma (start simulates every state, checked per round:
    `search/strip_start_simulates.py`), W_{t+1} equals the cycle windows of the plain product.
    So `search/strip_cycle_core.py` and units `110` and `121` compute the rigorous rounds, and
    the depth may grow between rounds.
- **The counting is simpler than that: plain products suffice** (found while planning the Lean
  form). Cut each row at the *bad columns*, where a window centred within d + 1 rows is outside W_t.
  On each segment between bad columns, read the strip from the start state. Local soundness of the
  extension skeleton keeps both runs alive, since the band's windows are in W_t there, so the segment
  is a path of the **plain** product of W_t.
  - Let r be a rank on the plain product: the topological index of the strongly connected components.
    It does not decrease along edges and rises on every edge off a cycle. A window outside W_{t+1}
    lies on no cycle, so it occurs at most R_t = max r times per segment.
  - There are at most (2d + 3)·B_t + 1 segments; windows within 2 columns of a bad column are
    counted separately. So B_{t+1} ≤ (2d + 3)·B_t·(R_t + 5) + R_t, with B₀ = 0 (every window of a
    period-2 oscillator is admissible).
  - No restart runs, no free product and no simulation lemma are needed. The simulation checks above
    remain true but are moot.
  - A round is certified by a rank function on the plain product, checked edge by edge:
    r(dst) ≥ r(src), with strict inequality on windows outside W_{t+1}. In Lean this is the same
    kind of object as the existing shard checks. The other new Lean piece is local soundness: the
    extension skeleton stays alive where the band's windows are valid (`SimCert.sound` assumes all
    windows valid).
- **Consequence.** For every period-2 oscillator, the density is ≤ ½ as soon as the plain coupled
  LP on the final core W* (a fixed point of the rounds) has η ≤ 0 at some depth. No gluing (B.11),
  wall costs (B.6) or interface tension (B.12) are needed for that. They only matter if W* is too
  large to certify jointly. Restart-tolerant LPs (B.13's first form) are not needed, and the
  depth-4 fake above is moot. **The open problem is now one number: the size of W* and its LP.**

## 2026-12-13: sparse and fixed coupling; the cheapest defects on tori; gluing estimate (B.3, B.9, B.11)

- **Coupling is sparse** (`search/strip_coupled_sparse.py`: the coupled LP at fixed η, minimizing Σ|g|;
  `search/logs/strip_coupled_sparse.log`). On the 69 at depth 1, at η = 2/145, only 16 of 835 window
  codes carry g, all for rot (flip unused). They lie in five classes: 0dbe9 (9 codes), 28fc7 (4),
  07038, 0ad13, 07278. 69 + 0caed at depth 4 is running.
- **Fixed coupling** (`CHI_ADJ=` in `search/strip_coupled_eta.py`). Any fixed g is sound, by the D4
  averaging. So g found on a small problem can be carried to a larger one as a per-window excess
  adjustment χ + Σ_T [g_T(Tw) − g_T(w)], and then solved with the uncoupled pipeline unchanged. On the
  69 at depth 1, the 16 sparse g values give η = 2/145 uncoupled, the coupled optimum.
  - For the cluster this is the cheap route to coupled certificates. The adjustment enters
    `strip_group_cert` like `BONUS_CLASSES`. It must first be symmetrized under the fold's group (vertical
    flip, generation swap); the symmetrized terms are again of the form f(Tw) − f(w) with T in D4 × swap,
    so they stay sound.
  - Use: when a κ unit (B.6) fails, decode it; if the fake is vertical, rerun with fixed coupling.
- **The cheapest defect on small tori** (B.9; `search/sector_avoiding_sat.py` with `DEFECT=1`: the densest
  period-2 configuration with at least one window outside the 165; `search/logs/sector_defect_sat.log`):

  | torus | Σχ (= live − cells) | windows outside the 165 |
  |---|---|---|
  | 4 × 4 | −2 | 14 |
  | 4 × 6 | −2 | 16 |
  | 5 × 5 | −1 | 8 |
  | 5 × 6 | −2 | 12 |
  | 6 × 6 | −4 (the 4/9 outside phase) | 30 |
  | 6 × 8 | −2 | 40 |

  - No configuration with a defect reaches density ½ on these tori (conj:alphabet holds there).
  - The SAT time limit was only checked between solver calls, and 8 × 8 ran 3.5 h. PySAT's CaDiCaL
    cannot be interrupted, so every improvement is now printed as it is found and each torus runs
    under an outer 1 h timeout.
- **Generation-relaxed pruning on the outside set.** The 2 938 outside classes at depth 0 × the (up,
  gen 0) automaton: 1.14·10⁶ cycle edges, η = 0.01304 uncoupled (1/13 without the automaton) and
  **−0.03141 coupled** (−0.02372 without; 98 min). So the margin μ rises from 1/43 to about 1/32
  (floating; density ≤ ½ − 0.0157), a modest gain: the true margin is at most 1/10 (the 9/20 phase
  below).
- **Denser outside phases** (`search/logs/sector_avoiding_sat.log`; 1 h a torus, every improvement
  printed): 6 × 10 gives 52/120 = 13/30 (optimal); 8 × 10 gives at least 72/160 = 9/20, with
  24 rotor cells and 9 classes, none in the 165 (checked independently: period 2 under B3/S23, and
  the classes):

  ```
  Y.XS..SX.Y
  .SX.YY.XS.
  Y.S.SS.S.Y
  S.S.XX.S.S
  X.YS..SY.X
  .SY.XX.YS.
  X.S.SS.S.X
  S.S.YY.S.S
  ```
  (S stator, X alive in generation 0 only, Y in generation 1 only.) So the outside phases lie in
  [9/20, ½ − 1/86], and the exact margin 1/43 in χ is within a factor 4.3 of the best possible (1/10).
- **The depth-4 fake of 69 + 0caed is spread over the whole core.** Its dual (uncoupled, DUAL_CLASSES)
  puts mass on all 69 classes, the largest 01bbd 9 %, 07278 8 %, 0dbe9 6 %. No cycle edge reads a
  0caed window, as with 0db6d (2026-12-11): 0caed only lets these 69-class rows extend four rows deep.
  Coupling closes it (η = 0 exact, above). Whether g on the five classes of the depth-1 sparse g
  suffices is running (G_SUPPORT).
- **Gluing, crude form (B.11).**
  - In each of the eight orientations, a row is cut into runs, each handled by one certificate:
    - deep sector cells: the sector certificate;
    - cells within distance r of an outside window: the full-set certificate, η_W;
    - outside cells: the outside certificate, margin μ.
  - Each cell uses one coupled certificate in all eight orientations, so its g terms cancel.
  - The run ends cost the open-strip terms C. So outside regions of thickness at least
    T* ≈ 2(2rη_W + C)/μ pay for themselves: about 120 today, with r = 5, η_W = 1/31, μ = 1/43, C ≈ 1.
  - The thin ones are the walls, and need κ (B.6), or larger μ and smaller η_W.
- **Units `113`–`120`** (B.6): κ units for the 8 distinct survivor sets among the first 10 families of
  `109`, generated from the partial sync. Submit after `111` returns exact.
- **Depth (4, 3) on the 69**: 0.0036023 uncoupled, 0.0016599 coupled. The 69 needs (4, 4) either way.
- **The cost of a moving cut** (B.11; `search/strip_sync_test.py`, `search/logs/strip_sync_test.log`).
  - The open-strip bound λ(w) ≤ ηw + C telescopes P = Σ_j φ(k_j, u_j) + ψ from row to row, and that
    needs the same column set in every row. In a glued configuration the cuts move with the defect
    boundary. Then each row pair is evaluated on two column sets, and the cost is the difference of
    the two P values. It comes from the skeleton runs started at the two cut positions, until they
    agree.
  - Measured on the 69, restarting the skeleton at a random column of a random cycle walk, the
    letters until the restarted state equals the walk's own state:

    | depth | median | 90 % | max | never (> 400 letters) |
    |---|---|---|---|---|
    | 1 | 3 | 5 | 7 | 0 of 300 |
    | 2 | 5 | 8 | 21 | 0 |
    | 3 | 6 | 15 | 47 | 1 |
    | 4 | 10 | 20 | 46 | 5 |

  - The cost itself, measured with φ of the exact depth-4 certificate: Σ_t φ(k_restart, g_t) −
    φ(k_walk, g_t) over the letters before synchronization.
    - The certificate is cycle-only, so φ off the cycles is unconstrained and sits at the box bound
      ±1000. Those entries dominate the raw numbers (90 % 2.3, max 7 000).
    - With them set to 0, the synchronizing walks cost median 0.002, mean 0.69, 90 % 1.4, max 2.9. So a
      cut moving on a synchronizing row costs about 1–3: B.11's C ≈ 1 is the right order, and
      T* ≈ 200.
    - **On the walks that never synchronize the cost grows with the run**: −29 and −48 after 400
      letters on two of the five (about 0.1 a letter), small on the other three. There the restarted
      run follows another periodic phase of the skeleton with a different φ-sum per period.
  - **Consequences.**
    - Walls still cannot pay a cut. They pay κ · thickness ≈ 0.05–0.1 per unit length against 1–3
      per crossing. So walls, junctions and the sector between nearby walls must be read through by
      one automaton, in joint certificates on 165 ∪ U.
    - Cuts inside thick outside phases are affordable only with a gauge condition: equal φ-sums per
      period for any two runs of the skeleton on the same periodic word (cycles of the pair product
      of the skeleton). That is an extra LP condition, not yet tested.
    - The decisive number is the size of the depth-4 joint core of 165 ∪ (all `109` survivors).

- **The joint core shrinks with depth, on a proxy** (`search/logs/strip_joint_core_69p239.log`).
  - Setup: the 69 plus the 239 outside classes of the depth-2 joint core of the 165, put through the
    iterated cycle core at depths 1 to 5, each depth starting from the previous core.
  - Rounds after the first measure size, not proof, since the extension skeleton depends on the set.
  - All 69 classes stay at every depth. The outside classes and the fixpoint product:

    | depth | outside classes | K | edges | K of the 69 alone |
    |---|---|---|---|---|
    | 1 | 122 | 6 387 | 1.8·10⁵ | 917 |
    | 2 | 79 | 21 755 | 4.5·10⁵ | 3 058 |
    | 3 | 64 | 62 125 | 1.6·10⁶ | 14 312 |
    | 4 | 55 | 155 416 | 4.2·10⁶ | 35 473 |
    | 5 | 41 | 237 347 | 5.3·10⁶ | |

  - The 41 at depth 5 include the known family classes: 03512, 05ae9, 0389c, 0d56a, 03b1c, 09d6e,
    05aad, 08b75, 0d86e.
  - The joint skeleton stays at 3–7× the sector's, and the outside part loses 15–35 % a depth level.
    If the 165 behaves the same, a joint certificate on 165 ∪ core at depth 4 is about 5–10·10⁹
    product edges: heavy for one H200, but not out of reach (multi-GPU, or matrix-free).
  - The proxy contains no outside phases: the 239 alone have η = −1. Phases enter with classes outside
    the 468 (7 of the 9 classes of the 9/20 phase), so the real object is larger. Measuring it starts
    with unit `110`, core₁(W).
- **Restart-tolerant certificates: towards a rigorous iterated core** (B.13; `search/strip_restart_product.py`,
  `search/strip_free_product.py`, `search/logs/strip_restart_product.log`).
  - **Why.** The iterated core at depth ≥ 1 is only a size estimate: dropped classes still occur
    (boundedly often per row), and next to them the smaller set's extension skeleton dies. The cure is
    one canonical run per row pair: the restart-on-death skeleton R(k, g) = step(k, g) if alive,
    otherwise step(start, g). Both transitions that read a row pair then use the same run, so the
    vertical telescoping survives any cut positions. Restarts and cuts happen boundedly often per row,
    so each may cost any finite constant. What must hold is that every cycle of genuine edges (window
    in the set, no restart) over all vertices reachable through restarts and cuts has mean ≤ η.
  - **Why it should cost nothing.** The extension skeleton is a subset construction: a state is the
    set of extensions still possible, and the start state is the least constrained. A periodic word
    that dies from the start dies from every state. So restarts and cuts create no new letter cycles,
    only new state labelings of the same ones, and the cycle means in χ are unchanged. η can move only
    through the extra freedom the new labelings give the LP's fakes.
    Checked (`search/strip_start_simulates.py`): on the 69, the start state simulates every state of
    the up, down and product skeletons at depths 1–3. Over the pairs (state, run from start) on common
    letters, no letter kills the run from start but not the other.
  - **Measured on the 69, uncoupled**:

    | depth | plain cycle edges | restart-on-death | free product (cuts mix top and bottom states) | η plain | η restart | η free |
    |---|---|---|---|---|---|---|
    | 1 | 6 490 | 6 490 | 6 495 | 1/68 | 1/68 | 1/68 |
    | 2 | 24 714 | 25 190 | 25 198 | 1/77 | 1/77 | 1/77 |
    | 3 | 102 822 | 127 602 | 131 747 | 1/179 | 1/179 | 1/179 |
    | 4 | 220 942 | 326 368 | | 0 | **0.00104** | |

  - **The free product reads the same classes on cycles as the plain product**
    (`CLASSES_ON_CYCLES=1`): on the 191-class depth-1 core of 69 + 239 at depth 2, both have 169. The
    free closure has 7.1·10⁶ vertices and 2.8·10⁵ cycle edges, against 2.6·10⁵ plain. Simulation holds
    there too (0 violations; also the 160-class proxy core at depth 3, K 67 437). So iterated core
    rounds computed with plain products are rigorous for restart-tolerant certificates, and the depth
    may grow from round to round.
  - **At depth 4 restarts open a fake: η = 0.00104 uncoupled on the restart-on-death product (98
    min), where the plain product is exactly 0.** The extra state labelings (a run that restarted and
    then follows a periodic word in another phase of the skeleton) let a circulation balance its
    top and bottom statistics, which the plain product forbids. Coupled, with the fake's classes, is
    running.
  - **The exact object.** Cuts let both runs continue through a window outside the set, so post-cut
    state pairs come from histories that read outside windows. The free-product closure, which mixes
    states found on cycle vertices, is only an approximation. Exact: the restart product built over
    *all* admissible windows (`search/strip_cut_product.py`), with only genuine edges (window in the
    set, no restart) allowed on cycles.

    | depth | vertices | step edges (restart / cut) | genuine cycle edges | η |
    |---|---|---|---|---|
    | 1 | 53 920 | 1.02·10⁶ (818 027 / 151 855) | 6 518 | 1/68 |
    | 2 | 206 957 | 4.74·10⁶ (3.99·10⁶ / 462 666) | 25 191 | 1/77 |
    | 3 | 1 235 803 | 2.81·10⁷ (2.46·10⁷ / 1.80·10⁶) | 130 996 | 1/179 (827 s) |

  - The exact restart-tolerant pipeline works (`RESTART=1` in `strip_coupled_eta.py`,
    `strip_coupled_exact.py` and `strip_coupled_check.py`, the checker rebuilding the restart
    product independently): the 69 at depth 2, η ≤ 1/77, certified over 135 519 non-restart step edges.
  - If η can be brought back to 0 at depth 4, the iterated core reduction becomes a theorem. Every configuration then
    reduces to the final core's restart-tolerant product at depth 4, whose components are independent
    LPs, and no gluing is needed.
- **With phases added, the phases separate from the sector at depth 4**
  (`search/logs/strip_joint_core_69p468ph.log`, `search/strip_scc_classes.py`).
  - Setup: the 69 plus all 468 depth-0 neighbours of the 165 plus the 29 classes of the four SAT phases
    (6 × 6, 6 × 8, 7 × 7, 8 × 10), through the same iterated core.
  - Outside classes by depth: 179 → 132 → 99 → 91 at depths 1–4. All 29 phase classes stay (phases are
    periodic). The phases keep a few more wall classes alive: 66 of the 239 at depth 4, against 55
    without them.
  - The depth-4 product of the 160-class core has 1.49·10⁶ cycle edges in 566 strongly connected
    components:
    - one giant component with 1.46·10⁶ edges (98 %), reading the 69 sector classes and 37 wall
      classes, **and no phase class**;
    - 103 phase-only components;
    - 8 small components reading both sector and phase classes (the largest 184 edges: 2 sector, 17
      phase, 4 other classes);
    - the rest: small sector-plus-wall components.
  - Components are independent LPs. On this proxy, then, the phases do not enlarge the hard
    certificate, which is the giant component: about 6.6× the 69's own at depth 4.
  - Caveat: 29 phase classes from four small tori are a thin sample of the outside phases.
  - The depth-4 LP on the whole 160-class core: **η = 0 exactly** (2026-12-13 night entry). No wall
    creates a fake with the 69 at depth 4.
- **Sparse coupling does not carry to depth 4.** On 69 + 0caed at depth 4, g restricted to the 5
  classes of the depth-1 sparse g gives η = 1.32·10⁻⁴. That is between the uncoupled 2.26·10⁻⁴ and the
  full coupling's 0, so about 40 % of the gain. The depth-4 fake spreads over all 69 classes, so it
  needs a wider g.
  - **g on the 20 classes of largest dual mass in the uncoupled fake** (258 of 851 window codes) gives
    η = 4.5·10⁻¹¹, i.e. the full coupling gain.
  - A recipe for coupled cluster certificates: solve uncoupled, take the classes of largest dual mass
    (DUAL_CLASSES), and put g on those only (G_SUPPORT). That needs a third of the coupling columns.

- **Unit `108`, first (cancelled) run, depth 1** (`runs/strip-ext-core402-d2/result.json`, partial; synced
  2026-12-12, not recorded before). On the 402-class joint core (163 of the 165 and 239 outside
  classes), at K 23 775 with 2.94·10⁶ edges, the GPU first-order solve (tolerance 10⁻⁵) gives
  η = 0.015309. The exact cycle-mean slack of its potentials is 0.0155867 (certified upper bound). The
  165 alone give 0.014938 (IPM). So at depth 1 the cooperating defects create slightly worse fakes than
  the sector, by about 2.5 %, if the first-order value is accurate to 10⁻⁴. The resubmitted `108`
  repeats this and adds depth 2.

## 2026-12-12 (night): pure outside phases lie below ½; coupling at depth (B.2, B.3, B.4)

- **Every period-2 configuration with no window in the 165 has density at most ½ − 1/86 ≈ 0.4884**
  (exact, computer-assisted).
  - Certificate: the coupled strip LP (rot, flip) on the 2 938 outside classes at depth 0 (no
    skeleton), certified at η = −1/43. The floating optimum is −0.0237187; uncoupled it is +1/13, so
    coupling is what makes it negative.
  - `search/strip_coupled_exact.py`: centre LP at the target η, tight-set rounding with the g columns
    as unknowns, integer weights, `csrc/cycle_mean` with a warm start, then a potential check in Python
    integers (41 384 cycle edges, PASS).
  - `search/strip_coupled_check.py` is independent of the LP assembly. It rebuilds every step edge,
    recomputes the window codes from the letters, χ from the window centre and both coupling tables,
    and runs integer Bellman–Ford from 0: certified after 24 sweeps. With η = −2/43 it is not certified
    (control).
  - Files: `results/local/outside2938_depth0_coupled_eta-1_43_exact.npz`, `search/logs/strip_coupled_outside.log`.
  - **Soundness of coupling, finite form.** Take a configuration x whose windows lie in a D4-closed set,
    and a box Q. For each σ ∈ D4, the uncoupled strip inequality holds for σx on σQ, with excess
    χ + Σ_T (g_T∘T − g_T). Summing over the eight σ, the g terms cancel along the D4 orbit of each
    window (σ ↦ Tσ permutes D4), and χ is D4-invariant. So a coupled certificate bounds every
    configuration, as an uncoupled one does (B.10: Lean).
  - **Meaning for the programme.** Regions of pure outside phase pay at least 1/43 per cell in χ. This
    is the outside half of a Peierls argument. What remains are the walls between the sector and the
    outside, kind (b) of section 4c, and their defect costs (B.6).
- **Dense outside phases (B.2)** (`search/sector_avoiding_sat.py`, `search/logs/sector_avoiding_sat.log`).
  SAT with CaDiCaL and a sequential-counter bound on the live cells of both generations, raised until
  UNSAT. It agrees with brute force on 4 × 4, 4 × 6 and 5 × 6 (0.25, 0.25, 4/15).
  - Densest avoiders found:

    | torus | density |
    |---|---|
    | 6 × 6 | 32/72 = 4/9 |
    | 6 × 8 | 40/96 = 5/12 |
    | 7 × 7 | 24/98 = 12/49 |

    Larger tori are running.
  - The 6 × 6 phase, rows `X.YY.X` / `S.SS.S` / `Y.XX.Y` / `.S..S.` / `YSXXSY` / `S..S..` (S stator, X
    gen-0 only, Y gen-1 only), has 12 rotor cells and uses 15 classes, none in the 165. It was checked
    independently with B3/S23 in both directions.
  - So the supremum density of the outside phases lies in [4/9, ½ − 1/86].
- **Coupling at depth (B.3)** (`search/strip_coupled_eta.py`, `search/logs/strip_coupled_eta.log`;
  rot + flip, rows on cycle edges):

  | window set | depth | uncoupled η | coupled η |
  |---|---|---|---|
  | 69 | 1 | 1/68 | 2/145 (−6 %) |
  | 69 | 2 | 1/77 | 0.010941 (−16 %) |
  | 69 | (3, 3) | 1/179 | 0.0037957 (−32 %) |
  | 69 + 0caed | 4 | 2.26·10⁻⁴ | 7.6·10⁻¹¹ (zero) |
  | 69 + 03512 | 4 | 2.97·10⁻⁴ | 2.9·10⁻¹⁰ (zero) |
  | 69 | (4, 3) | 0.0036023 | 0.0016599 (−54 %) |
  | full set (3 103) | 0 | 1/11 | 1/31 |
  | the 165 | 0 | 1/11 | 1/31 |
  | outside only (2 938) | 0 | 1/13 | −0.0237 |

  - The fakes of 0caed and 03512 at depth 4 are vertical: horizontal bands with no vertical stacking
    (entry of 2026-12-11). A coupled fake must have D4-invariant window statistics, so coupling removes
    both one depth early; uncoupled, they needed depth 5.
  - The sector's own fakes survive at depth 3. The gain grows with depth (6, 16, 32 %) but does not
    reach a full depth step. η grows with the class set, so A3 at depth 3 coupled is at least 0.0038,
    and the retest needs no run.
  - At depth 0 the full set and the 165 have the same η, both uncoupled and coupled. So the outside
    classes add no fake at depth 0 beyond the sector's, and the outside-only set alone is below ½.
  - **No depth-0 Peierls bonus.** With excess χ + t on every window outside the 165, the full set's
    coupled depth-0 η leaves 1/31 at once: 0.0381, 0.0468, 0.0836, 0.1787 at t = 0.02, 0.05, 0.1,
    0.2. Its slope at t = 0 is about 0.29, so some optimal depth-0 fakes are mixed, with about 29 % of
    their windows outside. At depth 0 the tie with the sector is a tie, not a separation.
  - **Exact: 69 + 0caed at depth 4, coupled, η = 0** (`search/strip_coupled_exact.py`; centre LP
    68 min; |T̂| = 24 098, rank 20 895, denominator 2²⁵, round 0). The potential check passes on 218 060
    cycle edges, and the independent `search/strip_coupled_check.py` certifies after 161 sweeps over all
    412 578 step edges (`results/local/S69_0caed_depth4_coupled_exact.npz`, `search/logs/strip_coupled_exact.log`).
  - Running: the 633-class set (the 165 + the
    468 depth-0 candidates) at depth 1, against the 165 alone at depth 1 (0.0149376 uncoupled,
    0.0134128 coupled).
- **The family decodes are complete** (`search/strip_family_decode.py` at depth 3 on 165 + family, 19
  families, the two shortest cycles of each, drawn as bands; `search/logs/strip_family_decode_A3x3_d3.txt`).
  - Apart from 0064b + 0385c (genuine but costly, entry of 2026-12-12 afternoon), no band is genuine,
    so there is no A4 candidate among the families.
  - **Every band with positive middle-row excess that was decided is unreachable**: no doubly periodic
    configuration of that horizontal period, or of its tested multiples, contains it. These are
    03516 + 0d769 (+6, +3), 05a6c + 28b47 (+2, +9), 02659 + 0d26d (+4), 0389c + 0d56a (+3) and
    01f2c + 08f67 (+1), the last also inside 01abc + 01f2c + 08f67. So these are depth-3 fakes.
  - Undecided (the reach table overflows): 03b1c + 09d6e (p = 14, both −2);
    05aad + 08b75 (p = 18, −10); 0381d + 0a855 + 0d4ea (p = 35, −5); and **016ba + 05aad + 08b75 at
    p = 23 with excess +2**, the one undecided band above 0. Its family survives depth 4 (unit `109`),
    so its κ unit (B.6) settles it.

## 2026-12-12 (evening): the beyond-sector note [BS]; outside phases; coupling at depth (B.*)

- **[BS] read and checked** (`paper/period2_07_beyond_sector_roadmap/`, against `efee692`); the
  evaluation is ROADMAP section 4c, and its tasks are B.1–B.9 there.
  - Its proofs hold: the sieve lemma, the iterated sieve, core reduction, symmetrized certificates, and
    the excursion decomposition.
  - Core reduction turns our frequency-0 filters into density statements. With the depth-3 filter and
    the exact 165 certificate it gives the **one-defect theorem**: for each of the 2 938 outside classes
    c, every period-2 configuration with windows in the 165 ∪ {c} has density at most ½. It is
    computer-assisted and not yet in Lean.
- **[BS conj:thin] is false as stated: outside phases exist** (`search/sector_avoiding_tori.py`,
  `search/logs/sector_avoiding_tori.log`).
  - Every period-≤ 2 configuration was enumerated on small tori by brute force.
  - On 4 × 4, 80 of 413 configurations (counting translates) have no window in the 165; on 4 × 6, 96 of
    1 143. Both densest are 0.25. They use 8 and 16 classes, none among the 468 depth-0 candidates of F.0.
  - Example (4 × 4; S stator, X gen-0 only, Y gen-1 only): `.SX.` / `S..Y` / `X...` / `.Y..`.
  - On 5 × 6, 90 of 11 293 avoid the 165; the densest has density 0.267 (4/15), on 12 classes.
  - There are none on 4 × 5, 5 × 5, 3 × 6, 3 × 8, 3 × 9 or 4 × 7.
  - So core_d(W) minus the 165 contains whole periodic phases, and their defect-only products have
    cycles at every depth. The η = −1 result for the 239 (entry below) shows that the walls next to the
    sector are thin; it does not cover these phases. The 633-class analysis could not see them.
- **Coupling at depth (B.3)**: `search/strip_coupled_eta.py` puts the coupling columns of
  `strips.solve(couple=...)` (2026-12-03) on the arrays pipeline, with rows on cycle edges only.
  - It reproduces the old depth-1 values on the 69: 1/68 uncoupled, 2/145 coupled.
  - Running (`search/logs/strip_coupled_eta.log`): depth 2; (3, 3), where the plain value is 1/179; and
    69 + 0caed and 69 + 03512 at depth 4.
- **The localized two-tier of [BS] fails on size (B.5)** (`search/strip_twotier_local.py`,
  `search/logs/strip_twotier_local.log`). Each side (up, down) pairs the reset sector automaton with a
  pruning automaton. The pruning automaton is idle in sector mode, starts from all frontiers at a
  reset, and returns to idle after r = 2 sector steps. On the 69 + 09d4e:

  | skeleton | K | product edges | on cycles |
  |---|---|---|---|
  | plain E₅(69) | 79 340 | 1.54·10⁶ | 5.3·10⁵ |
  | F.2: E₅(68)° × E₂(69) everywhere | 291 308 | 5.11·10⁷ | 3.18·10⁷ |
  | B.5: E₅(68)° × loc₂ E₂(69) | 315 536 | 2.05·10⁸ | 1.67·10⁸ |

  Depths (2, 1) behave the same: 6.0·10⁵ edges against 5.6·10⁴ for plain E₂(69). The sector tier never
  rejects and the pruning tier sleeps in sector mode, so any letter may follow any sector state. The two
  sides also reset independently, so even the sector-mode part (2.6·10⁵ idle states) exceeds the plain
  product. Freezing the sector certificate costs the sector's own pruning. The excursion LP was not run.
- Unit `109`, partial sync (10 of 26 families at depth 4): 9 keep cycle edges; 08b77 + 0ab15 drops, and
  by core reduction is settled. In 01abc + 02652 + 0502b only 02652 + 0502b remain. K 3.4–5.2 M,
  1.2–2.2·10⁹ product edges, 23–40 min per family.

## 2026-12-12 (afternoon): exact defect costs (F.1), the depth-6 tight set (T.4)

- **Exact defect-cost certificates** ([SR def:kappa]). `search/strip_group_cert.py` with
  `BONUS_CLASSES=X BONUS_SCALE=b` certifies η = 0 for the excess χ + (1/b)·1[window in X]. The LP is
  solved in the original units, so the slack scales of the IPM and eps3 solves do not change. The
  rounding and the exact check get the integer form b·χ + 1[X], with φ, h, ψ and C scaled by b. An exact
  certificate proves κ(X) ≥ 1/b: every configuration with windows in the set has average excess
  ≤ −f_X/b. Supporting changes:
  - `strips.edge_window_classes`: the window of a product edge is (va, vb, c) of its source vertex.
  - `search/strip_bf_check.py` takes the same variables.
  - `strip-union` units take `bonus_classes`, `bonus_scale` and `depth`.
  - `search/strip_kappa.py` gives the floating κ by fixed-t feasibility LPs. The free-t LP's dense column
    stalls IPX in its crash basis (`Maxvolume`).
  - A first version scaled χ by b inside the LP; its IPM had not finished after 50 min against 8 min
    unscaled, so it was replaced.
- **κ₆₉(0x09d4e) at depth 5** (the F.1 pilot class: zero-cost at depth 4, relative to the other 68):

  | b (t = 1/b) | result | tight set |
  |---|---|---|
  | 3 200, 300, 100, 30, 10, 3 | exact η = 0, round 0 | 41 660 (unchanged) |
  | 2 | exact η = 0, round 0 | **85 233** |
  | 1 | infeasible (IPM, floating) | – |

  So **κ ≥ 1/2 exactly**, and κ < 1 (floating). The tight set cannot grow for t < κ: a convex
  combination of a t = 0 point and a t = κ point keeps every edge slack that is slack at t = 0. Its
  jump at t = 1/2 therefore says κ = 1/2: some cycles through 09d4e have Σχ = −½·#09d4e exactly.
  **The upper bound is attained by genuine configurations.** `csrc/band_tight_all.c` now takes bonus
  weights (`BG_BONUS_WL`, `BG_BONUS_B`): a band weighs b·(excess of its middle row) + (its windows in X),
  kept per band edge as the maximum over alignments. Run on T̂(½), the 85 233 tight edges of the b = 2
  certificate (`search/logs/m3_band_tight_all_09d4e_half_d5.log`), **136 of its 200 09d4e edges lie on
  genuine bands, already at period 10** (80 edges at p = 10; 136 by p = 30). A genuine band is an edge on
  a vertical cycle of total weight Σ(2χ + 1[09d4e]) = 0. Its windows are in the 69 classes, so it is a
  doubly periodic period-2 configuration with 09d4e windows and density exactly ½ − f/4 (f = 09d4e
  windows per cell). No t > ½ is certifiable. **Checked independently**: `BG_DUMP` writes the
  bonus-heaviest genuine vertical cycle, and `search/band_dump_check.py` realigns its row pairs,
  unrolls the configuration on a torus and applies Conway's rule. The p = 10 cycle is a 10 × 10 period-2
  oscillator (gen 0 → gen 1 → gen 0 holds). All 100 of its windows are in the 69 classes, 4 of them in
  09d4e (f = 0.04), and its density is 0.49 = ½ − f/4: exactly ½ per 09d4e window
  (`search/logs/band_dump_09d4e_half_p10{.txt,_check.log}`; S stator, a/b alive in generation 0/1 only):

      S..b.S.a..
      S.bS.S.Sa.
      SbSaa.bbSa
      ...aaSbb..
      SSSS.S.SSS
      ...bb.aa..
      SaSbbSaaSb
      S.aS.S.Sb.
      S..a.S.b..
      .SSS.S.SSS
 **κ₆₉(0x09d4e) = 1/2 at depth 5**: exact below (a
  certificate), attained above (a configuration). The cheapest 09d4e defect costs half a dead cell per
  window. Without the bonus variables the tool's coverage files are byte-identical to before (p = 30, 40,
  45).
  Checks on the b = 300 certificate: the independent numpy Bellman–Ford with the bonus passes over all
  1 021 534 step edges, with no SCC restriction (285 sweeps). The same certificate with the bonus moved
  to the ground-state class 0x1bbd fails (118 795 edges still violated after 3 000 sweeps, negative
  control). The **eps3 route with the bonus** (b = 3, CPU PDHG) is exact in round 0 in 74 s, against
  6–8 min for the IPM. This validates the solve path of unit `111`.
- **The defect spectrum of the 69-class core at depth 5 is complete: {0 (68 classes), ½ (0x09d4e)}.**
  κ(c) = 0 exactly when class c has an edge in T, because an implicit equality admits no bonus.
  - At depths 5 and 6, 68 of the 69 classes have T edges; only 0x09d4e has none.
  - Every one of the 68 lies on a **genuine** band of T₅: a doubly periodic period-2 configuration with
    excess 0, so density exactly ½ (`band_tight_all` coverage through p = 79).
  - So A∞ ∩ (the 69) = the 69 minus 0x09d4e. Each of these classes occurs in a density-½ configuration,
    and 0x09d4e costs exactly ½ per window.
  - At depth 6 (sweep at p ≤ 60 so far), 65 of the 68 are on genuine bands. The other three (015aa,
    0391c, 08af5) have their depth-5 genuine bands at larger periods; genuine bands are tight at every
    depth.
- **The zero set of the 165-class spectrum (depth 4 × AC{5555, aaaa}, unit 103's certificate)**
  (`search/strip_tight_classes.py`, `search/logs/strip_tight_classes_A3x3_d4w.log`).
  - Method: the windows of the 101 261 T̂ edges are recovered from the stored product arrays, where a
    vertex's two letters are the letters read into it and into its predecessor. This was checked
    against `product_build`'s vertex descriptors on a depth-4 product.
  - **134 classes have T edges (κ = 0); 31 have none (κ > 0)**: 0x0 (vacuum), 0201, 0402, 0603, 0a05,
    140a, 17f4, 180c, 19ad, 1e0f, 2613, 2699, 2a15, 381c, 5028, 562b, 5a2d, 8844, 8bba, 8e47, 8fa3,
    9c4e, 9d4e, a854, ac56, ca65, cc66, 156ab, 1dcee, 28b45, 28f47.
  - The 31 include the vacuum and near-vacuum static classes, which are in the allowed set `base` by
    construction ("static + complementary windows"), not as classes seen at density ½. They also
    include the A4 candidate 09d4e, the three classes of unit 103 (019ad, 02699, 08fa3), the C2 classes
    0ac56 and 0ca65, and the "large" 08e47 and 09c4e.
  - The three family-(10,1) classes of A3 (015aa, 0391c, 08af5) are on T.
  - So **at most 134 of the 165 classes occur in density-½ configurations**: A∞ ∩ (the 165) ⊆ the 134.
    The other 31 are charged inside the sector, and jointly too: none of their edges is in T, so the
    centre's minimum slack on them is a common bonus.
  - This rests on the floating identification of T̂ (clean split: minimum slack off T̂ = 1.000 ε₂). An
    exact version reads the exact slack of the 31 classes' cycle edges in the certificate.
  - T̂₁₆₅ is far freer than T₆₉ at depth 5 (p = 20: 6.1·10⁶ bands; `search/logs/m3_band_tight_all_A3x3_d4w.log`).
    By p = 20, **126 of the 134 lie on genuine bands**. The other 8 (015aa, 0391c, 08af5 from A3;
    026b0, 0527c, 08dd3, 0cfe9, 28fcf from A2) were added to the allowed sets from explicit density-½
    oscillators: family (10,1), and the period-176 oscillator of family (7,4). Their periods are
    beyond the sweep, but they are genuine by construction.
  - By origin: all 39 classes added by A1–A3 are on T; 95 of the 122 `base` classes are on T; the other
    27 `base` classes are static/complementary fillers with κ > 0.
  - **Explicit witnesses for all 134** (2026-12-12 evening, `search/ground_witnesses.py`,
    `results/local/A3x3_ground_witnesses.json`, `search/logs/ground_witnesses_A3x3.log`):
    - `band_tight_all` with `BG_DUMP_CLS` (a class index per T̂ edge) writes, for every class met on a
      genuine band, one vertical cycle of row pairs through it. Periods 1–13 cover the 126 (first
      covered at p = 1: 3 classes, 2: 5, 4: 12, 5: 57, 8: 43, 10: 1, 12: 4, 13: 1).
    - Each witness is re-checked from scratch, independently of the C code: rows realigned, the
      configuration unrolled on a torus, Conway's rule both ways, every window in the 165, #S = #D
      exactly, and at least one window of the class.
    - The tori are small: the most common sizes are 8 × 14 (23 classes), 5 × 12 (13), 5 × 20 and 5 × 25;
      the largest is 8 × 136. The smallest is 0x2db6d's 1 × 2, the alternating live/dead rows.
    - The other 8 come from the two family witnesses in `src/gol_density/data/witnesses.json`, re-checked
      by `tests/test_allowed.py`: (7,4) period 176 for 026b0, 0527c, 08dd3, 0cfe9, 28fcf, and (10,1)
      period 144 for 015aa, 0391c, 08af5.
    - So **A∞ ⊇ the 134**, with explicit configurations. The converse, that A∞ ∩ (the 165) ⊆ the 134,
      rests on the floating identification of T until unit 112 returns exact.
  - **The ground-state classes of the sector are exactly these 134**: each occurs in a genuine density-½
    configuration, and the remaining 31 classes of the 165 never do. These 31 are the 27 fillers, 09d4e,
    and unit 103's three. This is A∞ ∩ A3x3 computed rather than collected.
- **Bonus + word automaton + eps3, the path of units `111` and `112`, validated** on 69 + 0db6d at
  depth 4 × AC{5555, aaaa} (K = 35 055):
  - Plain run: exact in round 0. 69 of its 70 classes have T edges; only 0db6d has none. 09d4e does
    have T edges at depth 4, consistent with κ = 0 there.
  - With bonus 1/1000 on 0db6d: the same folded T̂ (17 331 rows) and exact in round 0. The independent
    Bellman–Ford with the bonus passes (135 sweeps over all 430 396 step edges). So κ₆₉(0x0db6d) ≥ 1/1000
    at depth 4 × AC.
  - Phase 2 hit its 500 000-iteration cap on this LP (KKT 6.8·10⁻⁶); phase 3 finished it in 6 144
    iterations.
- **F.2: the reset two-tier skeleton is too large, even at 69-class scale** (`search/strip_twotier.py`;
  `strip_group_cert.py` takes `SKEL_TABLE`). The test case is the 69-class core with defect 0x09d4e, whose
  κ is ½ at depth 5 and 0 at depth 4. The deep tier is E₅ of the other 68 classes, wrapped in `reset`
  (restart where the 68-automaton would reject); the shallow tier is E₂ of the 69.

  | skeleton (69 classes) | K | product edges | on cycles |
  |---|---|---|---|
  | plain depth 5 | 79 340 | 1.54 M | 0.53 M |
  | plain depth 6 | 176 087 | 3.95 M | 1.22 M |
  | two-tier E₅(68)° × E₂(69) | 291 308 | 51.1 M | 31.7 M |

  A reset tier keeps memory but never rejects, so it gives up the pruning that keeps the plain product
  small. Only the shallow tier prunes, and the deep tier multiplies its states. The product is 33× the
  plain depth-5 one (60× on cycles), and the LP would not fit locally (29 GB before the solve; stopped).
  For the full set the shallow tier alone is E₁ of all 3 103 classes (4.67 M skeleton states, unit
  `110`), so **F.2 in its reset form does not solve the size problem**, whatever κ it keeps.
  - The reason is structural. An automaton built on the sector cannot reject anything in configurations
    of the larger set, since they may contain defects anywhere. In any two-tier product, all pruning
    comes from the automaton of the larger set, and memory without pruning multiplies its graph.
  - Deep pruning needs the deep tier on the larger window set itself, which is the size problem.
  - So the defect problem needs either a smaller larger set (the filtered families of `109`, one at a
    time or jointly, as in unit `111`), or a certificate form other than one skeleton product.
- **Unit `112`** (written): the Peierls condition inside the sector, unit 103 with bonus 1/1000 on the
  31 charged classes. Exact η = 0 makes the split 134 / 31 rigorous: density ≤ ½ − f₃₁/2000 for every
  configuration with windows in the 165.
- **Unit `111`** (written): κ₁₆₅(0064b + 0385c) ≥ 1/1000 at depth 4 × AC{5555, aaaa}, unit 103 plus the
  genuine but costly pair. The pair lies on no cycle with the 69 alone at depths 3–5, so it has no local
  proxy; it needs other A3 classes.
- **More family decodes** (`search/logs/strip_family_decode_A3x3_d3.txt`). Shortest depth-3 bands that
  are unreachable at the band's period and its multiples (look like depth-3 fakes): 03512 + 05ae9 (p = 29;
  58 also unreachable), 01f2c + 08f67 (p = 14, 16; up to 48), 02652 + 0502b (p = 16, 22),
  02659 + 0d26d (p = 18, 19). 03b1c + 09d6e (p = 14) overflows even the 2²⁷ table. So far 0064b + 0385c
  is the only decoded family with a genuine band.
- **T.4, depth 6 on the 69 classes**:
  - `csrc/ext_automaton2.c` now accepts depth 6 (64-word masks). The up automaton has 44 886 minimal
    states (123 117 raw, 1 h 40 min, 0.7 GB peak). Per raw state the build takes 31 µs at depth 3,
    0.22 ms at depth 4, 2.5 ms at depth 5 and ≈ 50 ms at depth 6.
  - Product K = 176 087, 3.95 M edges, 1.22 M on cycles, 307 013 folded rows.
  - Centre by eps3 on the CPU: 167 s. The IPM had not finished after 40 min.
  - **|T₆| = 87 538** with a clean split (the same count below 10⁻¹² and below 10⁻⁵).
  - `search/m3_tight_export.py` writes T̂ for `band_tight_all`. It was validated on depth 5: the 41 660
    cycle edges give the same bands and coverage at p = 30 and 40.
  - `EXT_CACHE_DIR` keeps built automata (`results/local/extcache/`, ignored by git).
  - The depth-6 certificate is exact in round 0 (`search/logs/m3_tight_d6_eps3.log`). T̂₆ is in
    `results/local/S69_d6_That.bin`; the slack file `results/local/S69_d6_tight_slack.npz` (26 MB, ignored)
    regenerates in 3 min from the committed `results/local/S69_ext6_up.bin`.
  - **Genuineness at depth 6** (`search/logs/m3_band_tight_all_d6.log`; same tools as T.2). **The genuine
    bands are the same as at depth 5, and most of depth 5's non-genuine bands are gone**:

    | period | genuine / all, depth 5 | genuine / all, depth 6 |
    |---|---|---|
    | 29 | 2 / 6 | 2 / 2 |
    | 30 | 4 569 / 4 573 | 4 569 / 4 569 |
    | 34 | 3 / 11 | 3 / 3 |
    | 36 | 15 / 79 | 15 / 31 |
    | 41 | 2 / 218 | 2 / 50 |
    | 51 | 2 / 2 686 | 2 / 494 |

    Over periods ≤ 54, **96.7 % of T₆** (84 634 of 87 538) lies on genuine bands, against 90.7 % of T₅ over
    the same periods. The detours are mostly depth-5 junction fakes, charged at depth 6. This is the
    [SR §5.6] stopping rule's answer, and it supports [SR conj:rigid5] in the form "T converges to the
    genuine bands as the depth grows". The 2 904 edges still uncovered have shortest T₆-cycles of length
    36–95. **Final** (81 periods ≤ 87; p ≥ 84 mostly time out, and the sweep was stopped at p = 90): **85 666
    of 87 538 (97.86 %) on genuine bands**, against 93.16 % of T₅ through p = 96. 1 872 edges remain
    uncovered (`search/logs/m3_band_tight_union_d6.log`).
- κ certificates: `results/local/S69_kappa_09d4e_d5_b{300,2}_exact.npz` (69 classes, depth 5,
  `BONUS_CLASSES=0x09d4e`).

## 2026-12-12: defects cooperate; defect-only worlds have no wide strips (F.0/F.2)

- Unit `104` (Lean export of the 165-class certificate) submitted by the user.
- **Joint cycle core of the 165 + the 468 outside classes on cycles with them at depth 0**
  (`search/strip_cycle_core.py`, 633 classes; `search/logs/strip_cycle_core_A3x3p468_d{1,2}.{json,log}`).
  Round 1 is rigorous for configurations with windows in the 633: a class off the cycles has
  frequency 0 there.

  | depth | round 1 on cycles | fixpoint (outside the 165) | K (round 1) | time a round |
  |---|---|---|---|---|
  | 1 | 434 | 412 (249) | 35 053 | 9 s |
  | 2 | 410 | 402 (239) | 1 370 548 (6.4·10⁸ product edges) | 7 min, 33 GB |

  One at a time, 13 outside classes survived depth 1 and none depth 3 (entry below); together, 249
  and 239 do. **Defects cooperate**: the 165 are closed under adding one class but not two or more.
  The depth-2 core is a subset of the depth-1 core (10 fewer). The joint skeleton grows 39× from
  depth 1 to 2, so class addition with a joint extension skeleton cannot reach the full set.
- **Depth 0 (no skeleton), uncoupled η** (`solve_arrays`, IPM): full set 1/11, the 165 alone 1/11,
  all windows outside the 165 1/13, the 239 cooperating classes alone 0.0129. The worst depth-0 fakes
  of the full set are already in the sector.
- **The 239 cooperating defect classes alone have no wide strips**: with η allowed below 0
  (`solve_arrays(eta_lo=...)`, new), depth 1 and 2 give η = −1, the floor (C = 4). So a strip in which
  every window, including those of the extension rows, is a defect has bounded width (the 239 include no
  vacuum). This bounds defect-only *bands* (row pair plus one row above and below), not defect runs
  in one row: a long horizontal run of defects is possible when the neighbouring rows hold sector
  windows. Defects can be lines (domain walls), not 2-D regions. The Peierls question is therefore the
  cost of defects relative to the sector certificate (the κ LP on 165 ∪ X), not a defect-only bound.
- **η at depth 1 (up × down, uncoupled)**: the 165, 0.014938 (K 3 371, 2.1·10⁵ product edges).
- **Prior evidence for the Peierls condition on periodic structures** (thin-window era,
  `search/p2_kappa_tori.py`, `KAPPA_STAR`): in every translation family and cylinder tested, every
  periodic history pays a deficit of at least κ* per glue window, κ* between 1/70 and 1/14 (∞ where no
  glue fits).
- **Minimal cooperating families** (`search/strip_defect_families.py`, `search/strip_family_filter.py`).
  In the depth-1 product of the 165 + 468 candidates, restricted to its cycles (271 outside classes on
  them), the shortest cycle through an edge of each outside class reads a family X of outside classes:
  **264 distinct families**, sizes 1–9 (mostly 2–6), cycle lengths 4–11. Each family is then filtered
  alone, on 165 + X, at larger depth (rigorous for 165 + X configurations):

  | depth | families tested | keep cycle edges | distinct survivor sets | classes | time a family |
  |---|---|---|---|---|---|
  | 2 | 264 | 62 | 35 (sizes 1–4) | 47 | 6 s |
  | 3 | 35 | 26 | 23: 13 pairs, 7 triples, one 4-set, 2 singles | 38 | 160 s, ~9 GB |

  Among the depth-3 survivors: 0389c + 0d56a and 03b1c + 09d6e (the "rest of set D", the glue classes of
  the 3×7 thin LPs with two extra windows, 2026-11-09), 03512 + 05ae9 (03512 carried a depth-4 fake with
  the 69), 0064b + 0385c, 01f2c + 08f67, 02652 + 0502b. The two singles (05a6c, 0ab15) survive only with
  their partner in the window set (the partner's windows serve in the extension rows), so depth 4 tests
  the families as found, not the survivor sets. **Unit `109`** (bigmem): the 26 families at depth 4
  (`hpc/units/data/A3x3_families_d3.jsonl`). This samples the cooperation (one shortest cycle per class),
  it does not exhaust it: the depth-2 joint core had 239 outside classes, the families cover 47.
- **Decoding one family: 0064b + 0385c is a real, costly defect** (`search/strip_family_decode.py`,
  `search/logs/strip_family_decode_0064b_0385c_d3.log`). Short cycles of the depth-3 product of 165 + the
  pair read both classes at horizontal periods 13–17, with middle-row excess −1 to −7. On the period-13
  band (rows `.S.S....S.S.S` / `.S..S..S.....` / `.SS.SaaS.SSS.`), `band_genuine` with window set 165 +
  the pair (2²⁷ table, 3.4·10⁷ reachable row pairs, 7 GB) answers **not, cycle weight −10**: the band lies
  on doubly periodic period-2 configurations, the best of which has excess −10 per vertical period. So
  the pair is genuine but below density ½, as the Peierls picture says. The other bands overflow the
  default 2²⁴ table (the cyclic transfer with 167 classes is much wider than with the 69).
- **T.2: every band of the tight set, period by period** (`csrc/band_tight_all.c`,
  `search/m3_band_tight_union.py`, `search/logs/m3_band_tight_all_d5.log`). At period p every step of the
  vertical transfer restricted to T̂ [SR cor:Tsearch] is itself a closed walk of length p in T̂ (T̂ is
  deterministic per letter). So the whole restricted transfer graph at period p is known once those walks
  are enumerated: from their least vertex, with branches that cannot return cut by reverse breadth-first
  distances. Row pairs are reduced to their least rotation, which allows slanted lattices. A band is
  genuine iff its edge is tight for the longest-path potential and lies in a strongly connected component
  of the tight subgraph, i.e. on a vertical cycle of total excess 0. A second pass marks the T̂ edges of
  the genuine bands. Exact, with no sampling. `csrc/band_genuine_T.c` is the per-query version (same
  answers as `band_genuine` on the validation bands of periods 20–34, with 10–10⁴× fewer states).
  - Sizes are dominated by multiples of 5: 45 851 bands at p = 40, 1.4·10⁵ at 45, 4.95·10⁵ at 50, 1.7·10⁶
    at 55, 6.2·10⁶ at 60 (seconds to minutes each); other periods have few bands.
  - **Every T̂ band of period ≤ 28 is genuine.** From p = 29 on some are not (genuine/all: 29 2/6,
    30 4 569/4 573, 34 3/11, 36 15/79, 41 2/218, 51 2/2 686, 59 2/7 010, 64 130 153/161 821): splices that
    are tight but close no vertical cycle of excess 0. This is why [CR conj:genuine] is about edges.
  - **Coverage through p = 64: 37 888 of the 41 660 tight edges on cycles of T (90.9 %)**; 24 of the 41 684
    lie on no cycle of T (next to the start) and cannot be on a band. **50 of the 3 426 edges left
    uncovered by the sampled searches are covered** (by bands those searches never generated). With the
    420 edges that only the period-72 and period-78 bands cover, 38 308 (92.0 %) are on genuine bands.
  - **Through p = 79** (p = 70 and 75 overflow the 2²⁷ tables; to redo): 38 764 edges covered, **511 of the
    3 426 previously uncovered**, and all but 5 of the earlier covered edges reproduced; merged **38 769 of
    41 660 (93.1 %)**. Coverage keeps rising with the period (p ≤ 64: 90.9 %, ≤ 74: 92.5 %, ≤ 79: 93.05 %):
    the detours are absorbed by longer genuine bands, which favours [SR conj:rigid5] over a new kind of
    fake. Of the edges uncovered at p ≤ 69, 2 548 lie on tight bands of period ≤ 69, none genuine; ~800
    have no T-cycle shorter than 70 (`search/logs/m3_band_tight_union_d5.log`,
    `search/logs/m3_band_tight_uncovered_d5.npy`).
  - **Final, through p = 96** (2026-12-12 evening): 81 periods complete. p = 70, 75, 80, 84–86 and 88–96
    overflow the 2²⁷ tables or time out after 30 min. **38 812 of 41 660 (93.16 %) on genuine bands**;
    554 of the old 3 426 are now covered, and every edge covered earlier is reproduced. 2 848 remain
    uncovered (`search/logs/m3_band_tight_union_d5.log`). The gain beyond p = 79 is small (+43 edges from
    p = 81, 83, 87), so the exhaustive per-period search has reached its useful range at depth 5. The
    rest is the depth-6 question (T.4: those detours are charged there).
- **Decoding families: 0389c + 0d56a** (the old set-D glue pair): its two shortest depth-3 bands (period
  19) are unreachable at periods 19 and 38 (exhaustive; 57: unreachable for one, overflow for the other),
  so they look like depth-3 fakes. Unit `109` decides at depth 4.
- **T.2 / [SR q:entropyT]: ρ_T = 1.32829** (`search/m3_rho_T.py`, `search/logs/m3_rho_T_d5.log`), the
  spectral radius of the depth-5 tight set (41 684 step edges, 35 642 vertices on cycles), attained on
  the giant component (12 728 vertices; next 1.272, 1.246). log ρ_T = 0.284 per column, 11.5× the
  ground-state entropy log 2/28 = 0.0248: one band of T is far freer than the ground states, so vertical
  consistency does most of the selection. A genuineness search restricted to T̂ [SR cor:Tsearch] would
  grow like 1.33^p (≈ 10⁵ states at p = 40, 10⁸ at p = 64), against 3·10⁷ unrestricted states at p = 35:
  the remaining 3 426 detour edges could be searched to p ≈ 60.

## 2026-12-11 (night, later): A3 + the three is exact (unit 103, F.1)

- **Unit 103 (job 28322328): exact η = 0 for A3 + {0x019ad, 0x02699, 0x08fa3}**, the 165 classes
  that are all of the 471 outside classes reading a cycle edge of the depth-3 product with A3
  (entry below). Depth 4 × AC{5555, aaaa}: K = 3 761 520, 1 506 324 701 product edges (1 065 019 872
  on cycles), folded LP 504 672 531 rows × 106 115 663 columns, 2.02·10⁹ nonzeros, one H200.
  - Phase 1: 8 192 iterations (KKT 1.86). Phase 2 with row generation: min slack off T̂ −36 699 →
    −18 202 → −9 250 → −829 → +1.000 ε₂ in 5 rounds (C 3.33 → 3.57 M rows), 21 min.
  - Exact rounding in round 0: |T̂| = 101 261, rank 65 616, denominator 2^25, **exact slack 0 on
    all 1 065 019 872 cycle edges**. 2.4 h in all. Certificate `runs/strip-eps3-A3x3/union_A3x3_eps3_exact.npz`.
- **The filter against the 165** (`search/logs/strip_cycle_filter_A3x3.jsonl`): at depth 0 the same
  468 outside classes lie on cycles (`hpc/units/data/A3x3_glue_on_cycle0.json`); at depth 1, 13 (three
  of them new against the 162: 0x057e9, 0x0cb69, 0x0d7e9); at depth 2, 4 (01abc, 057e8, 057e9, 0d7e9);
  **at depth 3, none** (≈ 3 min, 9.4 GB a class). So **every one of the 2 938 classes outside the 165
  has frequency 0 in every configuration with windows in the 165 plus that class**: the 165 are closed
  under adding one class. Several outside classes together are not covered (F.0: the cycle core
  of the full set).
- **F.0, the cycle core of all 3 103 admissible classes** (`search/strip_cycle_core.py`): at depth 0,
  3 079 classes lie on cycles (uninformative). Depth 1 on the full set is not a laptop job: the
  product build (`bin/product_build`) held 17–19 GB for over 22 min without finishing, and the run was
  stopped when the machine ran low on memory. Next: size the depth-1 skeleton first, or a bigmem unit.
- Lean: units `104`–`107`, the chain of `97`–`100` with names `A3x3d4` / `A3x3a`. Not local: the
  export alone builds 2.2·10⁸ product vertices (unit 97 ran on a 660 GB node).
- Unit 97 (A3 export) finished in 2.1 h, inside one 4 h job: 352 shards, 4 143 block files, 12.2 GB
  of source; the generated modules are git-ignored.

## 2026-12-11 (night, late): which classes can appear next to A3 at all (F.1)

- **Cycle filter** (`search/strip_cycle_filter.py`): for each class c, the depth-d product graph of
  A3 + c (no word factor), restricted to its cycles, and the number of cycle edges that read c. A
  strip transition is a start-to-terminal walk in that graph and passes an edge off every cycle at
  most once, so **0 means c has frequency 0 in every A3 + c configuration**, at every width. This is
  a statement about configurations, so it holds at every depth and with any word factor.
- On the 472 classes of `A3_glue_on_cycle0.json` (on cycles with A3 at depth 0). One of them,
  `0x09d4e`, is in the certified 162 (A3 is 161 classes; the certificate covers A3 ∪ {0x09d4e}), so
  471 are really outside:

  | depth | time a class | still on cycles |
  |---|---|---|
  | 1 | 1.4 s | 14 (of 472) |
  | 2 | 7 s | 6: 019ad, 01abc, 02699, 057e8, 08fa3, 09d4e |
  | 3 | 150 s, 9.4 GB | **4: 09d4e (50 388 cycle edges), 02699 (588), 08fa3 (64), 019ad (16)** |

  So **468 of the 471 have frequency 0 next to A3**, and only 0x019ad, 0x02699 and 0x08fa3 need an
  LP. Relative to union I at depth 4, 0x019ad still reads 16 cycle edges (K.1 triage: carry fails,
  as expected for a large base), so depth 4 is unlikely to remove them; unit **`103`** is unit 96 with
  the three added (165 classes, one H200).
- A joint up automaton for union I + all 470 is out of reach: stopped after 86 min at 4.9 GB (union I
  alone: 13 s). The filter replaces it.
- `strip_group_cert.py` with SKIP_CARRY now skips the base skeleton and the joint run (an A3-size
  build in Python, and a base certificate with a word factor is indexed by the word product's
  states); the `strip-union` unit resolves `runs:<unit>/<file>` base paths.
- Unit `97` (the A3 export) was submitted on 2026-12-11.

## 2026-12-11 (evening): the A3 certificate is exact (unit 96, S.6)

- **Unit 96 (job 28320099), after the row-generation fix: exact η = 0 for A3.** All 162 classes,
  depth 4 × AC{5555, aaaa}, K = 3 659 951, 1 488 343 381 product edges (1 048 824 572 on cycles). The
  folded LP has 498 071 507 rows × 104 934 852 free columns and 1.99·10⁹ nonzeros, on one H200.
  - Phase 1: 8 192 iterations, KKT 1.9, 28 min.
  - Phase 2 with row generation: C grew 3 291 960 → 3 365 258 → 3 386 093 → 3 388 434 → 3 388 496
    rows. The min slack off T̂ went −28 962 → −22 844 → −5 852 → −199 → **+1.000 ε₂** in 5 rounds
    (16 min); T̂ grew 31 879 → 35 573 folded rows. Phase 3 was not needed.
  - Exact rounding (strip_g3_exact), round 0: |T̂| = 101 389 edges, 57 635 h and 26 253 φ unknowns,
    rank 65 719, common denominator 2^25. **Exact slack 0 on all 1 048 824 572 step edges on cycles.**
  - 2.3 h for the whole unit (build and fold 1.1 h). The certificate is
    `runs/strip-eps3-A3/union_A3_eps3_exact.npz` (57 MB); the LP point and the product arrays are
    kept as large artifacts (`results/strip-eps3-A3/LARGE_ARTIFACTS.json`).
- **Next: the Lean chain** `97` (export, orbit format) → `98` (data) → `99a`–`99d` (kernel checks)
  → `100` (soundness, sector theorem, axiom audit). The Lean check is also the independent check:
  a full Bellman–Ford pass over 1.49·10⁹ edges does not fit on the laptop.

## 2026-12-11 (continued): unit 96 again; phase 2 with row generation (S.6c)

- **What unit 96 (job 28319478) showed.** Round 0: phase 1 (8 192 iterations, KKT 1.8) gave
  |C| = 3 300 940 rows; phase 2 on C converged (KKT 9·10⁻¹⁰), and its point is tight on T̂ to
  6·10⁻¹⁰ ε₂, but **on all rows its min slack off T̂ is −32 249 ε₂**. So C misses rows that phase 2's
  point violates, part of T among them. Phase 3 on T̂ then diverges: KKT rises to ~5 over 50 000
  iterations, four rounds of 2.5 h each in the first job.
- **Correction to the entry below.** The lean operator stores coefficients in float32 only when they
  are exact in float32, and the products are formed in float64 (`SparseOperator._spmv`). So float32
  storage did not cause phase 3's failures. The cause is a T̂ that misses part of T.
- **Fix: row generation in phase 2** (`search/strip_eps3.py`). The rows with slack < θε at phase 2's
  point join C, and phase 2 is redone from that point. This repeats until the point is rounding-ready
  on every row, at most 8 rounds; C is kept across phase 1 rounds. Phase 3 is skipped on a lean
  operator (0.18 s an iteration at A3 scale), and phase 1 continues instead.
  - **D2, from a rough start** (2 048 phase 1 iterations): min slack off T̂ goes −14 045 → −4 465 →
    −1 457 → **+1.000 ε₂** in 4 rounds, with C growing from 25 212 to 26 744 rows (|T̂| = 13 880).
  - **Union I, end to end from 2 048 iterations:** round 1 adds 110 rows, and the point **rounds
    exactly in round 0** to the same 39 336 implicit equalities as before (7.6 min of solve).
  - A trust region instead (the columns shared with rows outside C boxed by (θε − 2ε₂)/‖row‖₁) is
    infeasible from a rough point and stalls, as in S.6c before.
- **The two fakes outside A3, decoded** (`search/logs/strip_fake_{03512,0caed}.*`, depth 4 without
  the word factor): η = 2.97·10⁻⁴ (0x03512) and 2.26·10⁻⁴ (0x0caed).
  - 0caed's heaviest fake cycles have length 8 (bbSaaSSS over a.S.bb.a twice, and its images).
  - At length 8 the leading top/bottom words of both fakes are 0db6d's (e0f0b2ac, d0f0715c, …).
  - The first top/bottom difference comes at length 4 for 0caed (0ca2/cca0/0ca0/cca2, |Δν| ≤ 6.4·10⁻⁵)
    and length 5 for 03512 (5cca2/533a8/a3354/acc51, 1.2·10⁻⁴), not at 5555/aaaa.
  - **Depth 5 settles both** (2026-12-11, 16:20). `csrc/ext_automaton2.c` failed at depth 5. It stored
    sparse subsets as uint16 lists of pair indices (2²⁰ pairs at depth 5), and the fast path kept 256-bit
    masks (16 words needed). With both fixed, the depth-5 up automaton of the 69 takes 157 s; the
    6.2 h Python build gave the same 25 946 states. `strip_group_cert.py` and `strip_bf_check.py` take
    `DEPTH` (no carry-over when ≠ 4). At depth 5 with AC{5555, aaaa}:
    - 69 + 0caed: K = 79 418, folded LP 132 026 rows, exact in round 0 (|T̂| = 41 660);
    - 69 + 03512: K = 78 928, 130 050 rows, exact in round 0 (|T̂| = 41 966);
    - IPM centre ~11 min each; independent Bellman–Ford check: CERTIFIED for both
      (`search/logs/strip_bf_check_69_d5_0caed_03512.log`).
    **Every class outside A3 now has an exact η = 0 certificate with the 69-class core:** 2 851 by
    the carried certificate, 88 at depth 4, 2 at depth 5.
  - **Relative to a larger core the carry breaks.** The triage against union I (146 classes,
    `S_unionI_d4_exact.npz`; 28 s a class) gives 'carry fails' for 03512 and 0caed. Only 43 % of the
    joint states have a unique live partner, and the carried η (538 932 763 019 / 402 653 184 ≈ 1 338)
    is the same for both: the c-windows change the extension pruning of union I broadly, not only
    near c. The triage script now reads word-factor base certificates (WORDS on the base skeleton),
    ready for A3's. But the A3-relative spectrum of the 472 on-cycle classes needs LPs, one per
    class or a few unions, not the carry.
  - **With AC{5555, aaaa} active the fakes are unchanged** (`strip_fake_{c}_w.*`: same η to 10⁻¹², same
    heaviest cycles). Adding the length-4 and length-5 distinguishing words, closed under the
    symmetries (34 and 10 words), leaves η = 0 infeasible for both (IPM centre, 2 min each).
  - **0caed's length-8 cycles stack at the letter level, not genuinely.** The cycle X/Y/Y (bottom
    330cc0f0) stacks on Y/Y/X (top 330cc0f0); X = bSaaSSSb, Y = .S.bb.aa, and their images.
    A transfer search over row pairs, using all 48 rotations of the rows of the length-8 cycles, finds
    no periodic vertical stack that is a period-2 oscillator. So the fake lives in the vertical
    extension (depth), where a horizontal word automaton cannot reach. Next: depth 5 for 69 + 0caed
    (`strip_fake_0caed_d5.log`, local, 25 GB guard).

## 2026-12-11 (late night): the triage of every class outside A3 against the 69-class core (F.1/K.1)

- **Unit 101** (`strip-kappa-triage`, local, 3 workers, ~9 s a class): all 2 941 admissible classes
  outside A3 (one more is a core class), each added alone to the 69-class core at depth 4, with the
  core's exact certificate carried along the joint run (`results/local/kappa_triage_69_glueA3.jsonl`).
  - **No class outside A3 lies on a cycle with the core**: in every periodic strip configuration of
    69 + c, c has frequency 0.
  - **2 851 classes are settled exactly**: the carried table certifies 69 + c (η = 0) as is.
  - **90 are 'carry fails'**: c changes which row pairs extend by 4 rows. Most carried bounds are
    large (η ≈ 333–349, from skeleton states with no live core partner, where the carried rows are 0);
    three are small (0x03958 0.0083, 0x05bed 0.031, 0x0dbad 0.061).
- **The 90 together** (69 + 90 classes, K = 43 334, 1.34 M product edges, 234 507 on cycles): the
  three-phase eps3 solve does not converge (phase 2 KKT 10⁴⁶): η = 0 is indeed infeasible (interior
  point on the folded LP, 59 462 rows, 100 s). 0x03958, 0x05bed and 0x0dbad (the three small carried
  bounds) are each exact alone (round 0); the fake is among the other 87 (per class in progress).
- **Relative to all of A3, at depth 0** (`search/strip_class_cycles0.py`, seconds; the plain window
  graph, letter pairs → letter pairs, whose cycles contain those of every extension skeleton):
  **2 470 of the 2 942 classes outside A3 have no window on a cycle of the graph of A3 + c**, so they
  have frequency 0 in every periodic strip configuration with windows in A3 + c, at every depth
  (`results/local/class_cycles0_A3.jsonl`). 472 can lie on cycles. Control: 159 of A3's 161 classes
  have a window on a cycle of A3's own graph (16 windows of two classes do not).
- **Unit 96 (A3, eps3) stopped and resubmitted** (job 28319478): above 2²⁶ nonzeros the full
  operator is stored in float32, and phase 3 cannot reach the required |T̂ residual| < 10⁻³ ε (three
  failures at ~1.5 ε); phase 2 (float64, on C) converged each time. Phase 2's point is now accepted
  when rounding-ready; on union I it is (residual 1.8·10⁻¹⁰ ε₂, min slack off T̂ 1.000 ε₂) and rounds
  exactly in round 0 to the same tight set (39 336 rows).

## 2026-12-11 (night): two reductions of the kernel check, a mask checker and orbit checking (S.6d)

- **Profile of `vertOK`** on union I (1 024-vertex probes, one theorem a file): comparing the listed
  successors with `conts` costs about 60 % of a vertex (it walks `vlist a b` and reads two
  transitions per letter). Integer arithmetic is slow in the kernel: five `ℤ` operations and a
  comparison cost 325 µs, the same test in `Nat.add`/`Nat.ble` 37 µs. An operation written with
  notation costs ~4.5 µs (instance unfolding), the raw `Nat` function ~0.9 µs. Decoding a signed field
  (`fldZ`) adds ~95 µs.
- **A mask checker** (`GolDensity/StripCheck3.lean`, no change to `TabCert2`): window masks `vm a b`
  (checked once against `vlist`), letter masks `tm k`, `bm k` per skeleton state (checked from the
  16-bit transition mask), a strictly increasing successor list whose mask is
  `vm a b &&& tm k &&& bm kk`. Two strictly increasing lists with the same elements are equal, so
  `fastVertOK2 i → vertOK i` (`vertOK_of_fast2`) and `edges_of_vert` applies unchanged. The edge
  inequality is checked on biased naturals (`hN = hv + Bh`, `pN = φ + Bp`, which is how `fldZ`
  decodes them), tables are read with raw `Nat` operations (`NTree.rwalk`, `NTree.rfld`), and
  `topN`/`botN` bitwise. 69 + 0db6d: 2.16 s per 1 024 vertices against 4.5–5.2 s; built end to end to
  the sector theorem (`search/logs/lean_SW0f_build.log`).
- **Orbit checking** (`GolDensity/StripSym.lean`). The product graph is invariant under generation
  swap `S` and vertical flip `V` (which exchanges the top and bottom runs). Averaging `φ` over
  `{1, S, V, SV}` (signs `+ + − −`, `D → 4D`) keeps the certificate exactly feasible and makes the
  shortest-path potential invariant. So the exporter lists one vertex per orbit (the least key), and
  each edge names its target's representative `j` and the group element `t` (`succ` entries
  `(d, 4j + t)`). The real certificate `certS` has as `R2` the union of the orbits. `edges_of_sym`
  proves `Edges` from: per-state tests (the state maps are commuting involutions on `[0, K)`; the
  skeleton, `φ` and `ψ` are equivariant; the stored images `nS k g = sS (step k g)` used by the edge
  test; the letter masks, folded into the same loop); the window lists' closure under the letter
  maps; per-vertex tests (least key in the orbit, which makes the representative unique; masks;
  edges in naturals; terminal); and the first step. 69 + 0db6d: **54 879 representatives of 216 248
  vertices** (3.9×). Built end to end to the sector theorem, standard axioms
  (`search/logs/lean_SW0y_build.log`): certificate blocks 354 s of CPU (185 vertex + 169 state)
  against 1 551 s for PACK=2 (4.4×). Union I: 943 930 representatives of 2 149 017 (2.3×; more
  vertices are fixed by a symmetry), built to its sector theorem (`SUY_sector_density_half`, standard
  axioms, `search/logs/lean_SUY_build.log`, 55 min wall on 4 cores): certificate blocks 4 770 s of CPU
  (vertex 3 990 s, 4.2 ms a representative; state 780 s, 5.0 ms a state) against 16 409 s in the old
  format (3.4×); the skeleton soundness, unchanged, 3 884 s. The A3 estimate, calibrated on union I:
  ≈ 60–100 CPU-h of certificate blocks plus ≈ 7 CPU-h of skeleton soundness.
- **What is left at A3.** A state test costs ~4 ms (16 reads of the images' rows are inherent); a
  representative ~2–3 ms. The skeleton's soundness (`strip_lean_alive_export.py`, unchanged) costs
  5.5 ms a skeleton state (product rows) and 6–7 ms a joint simulation state; on 69 + 0db6d it is now
  the larger part (862 s).

## 2026-12-11: the word factor in Lean, and the kernel cost of A3 (S.6d)

- **69 + 0db6d with the word factor AC{5555, aaaa} is kernel-checked to its sector theorem**
  (`StripSW0d4`, soundness `StripSW0a`, `SW0d4_sector_density_half`; standard axioms; 216 248
  vertices, 429 900 edges, 38 block files, `search/logs/lean_SW0_build.log`). It is the first Lean
  certificate through the word factor, which the A3 certificate needs.
- **Where the kernel time goes** (1 024-vertex probes with the cumulative profiler): table reads and
  small terms, not arithmetic. A read cost 0.45 ms, almost all of it the walk down the chunk tree
  (`NTree.find`, compiled by `brecOn`, a `testBit` a level). List steps cost 30–60 µs an element;
  ℤ arithmetic is cheap. `vertOK` was ≈ 7.8 ms a vertex: conts 3.2, edge checks 4.5.
- **Cheaper reads without new proofs.** `NTree.walk` (`GolDensity/NatTableFast.lean`: the recursor
  `NTree.rec` and `Nat.ble`, subtracting the half-size) reads in 0.15 ms. The kernel's cache shares
  identical walk terms (8 fields of one chunk: 0.32 ms against 1.1 ms). `TabCert2`'s fields are
  arbitrary functions, so the exporter alone decides the representation: `FGET=1`, `PACK=1` (records
  key/hv/offset and next/φ, one walk for several fields), `PACK=2` (one walk for a state's 16
  entries, and for all edges of a vertex: edge lists never straddle a chunk). The same certificate,
  all 27 block files: 3 660 s → 1 743 s (PACK=1) → 1 551 s (PACK=2), each built end to end to the
  sector theorem (`lean_SW0p_build.log`, `lean_SW0s_build.log`).
- **Elaboration is quadratic in the literal.** Lean decodes a numeral digit by digit; with ~5 ms a
  definition, the cost per byte is lowest near 3 600 hex digits. `CHUNK_BITS=16384` elaborates the
  same data 2.5× faster than chunks of 1 024 fields.
- **`search/strip_lean_export3.py`**: the PACK=2 format from the flat product arrays
  (`PRODUCT_NOTRIM`: every reachable vertex, as Lean's conts check needs), numpy Bellman–Ford,
  bit-array packing, data in shard modules, per-file `UpTo` steps. On 69 + 0db6d it reproduces
  export2 (nv, edges, C), builds to the sector theorem, and costs the same per vertex (2.66 against
  2.61 ms). Union I: 42 s, 2.15 M vertices, 6.65 M edges, 9 shards of 159 MB in all.
- **A3 estimate**: ≈ 1.8·10⁸ vertices with ~8 edges each, tables ~20 levels deep. About 19 GB of
  source in ~600 shards (~15 CPU-h to elaborate) and ≈ 400 CPU-h of kernel time, before SYM (2×)
  or a list-free checker. The soundness export is sized by K = 3.66·10⁶, not by the product.

## 2026-12-11: a three-phase first-order solve certifies union I exactly (S.6c)

The A3 LP (5·10⁸ folded rows) is out of reach for the IPM, and a plain ε-interior PDHG needs
~10⁵ iterations because it must discover the tight set T by itself. Splitting the work fixes that.

- **The slack box by projection, then no slack variables** (`pdhg.EpsOperator`, then `row_eps`: the
  ε term as the row function max(t − b, −ε) on t ≤ b, handled in the dual prox; dual in [0, ∞)).
  D2's full ε-LP: KKT 8·10⁻¹⁰ in 112 k iterations, T̂ = T; with bound rows it had 3·10⁻⁶ after 300 k
  (`search/logs/s6c_eps_D2_box_e4.log`, `_rbox_e4.log`).
- **Given T, PDHG is fast**: A_T y = b_T, A_N y ≤ b_N − ε (equality rows with free duals, `row_eq`)
  converges in 9 k iterations from zero and 4.5 k from a rough point (`s6c_knownT_D2.log`).
- **Phase 2 finds T exactly from a rough point.** Dropping rows only drops implicit equalities, and
  each implicit equality has a dual certificate supported on T, so the ε-LP on any C ⊇ T has tight
  set exactly T. C = {slack < 100 ε} at 8 192 iterations: D2 26 623 of 69 997 folded rows, union I
  72 590 of 2 454 366 (3 %). T̂ was exact both times, by IPM (26 s, 60 s) or by PDHG. On union I the
  stored T has 68 more edges, which are tight only because the old rounding chose them.
- **End to end** (`search/strip_eps_3phase.py`; `s6c_3phase_D2_8192*.log`, `s6c_3phase_I_8192.log`):
  phase 1 8 192 iterations + phase 2 + phase 3 4.5–5.4 k iterations, then rounding round 0, exact,
  on D2 and on union I. The IPM route took 8.3 h on union I. **The iteration counts did not grow
  with the 35× larger LP.**
- **Failed:** trust-box versions of phase 2, which tried to keep the rows outside C feasible
  (`s6c_phase2*_D2_*.log`). They came out infeasible or with extra tight rows: the rough point is
  not within 10⁻³ of a feasible one in φ, and h drifts by ~10³ along its gauge.
- **Packaging:** `search/strip_eps3.py` (`solve`: phases 1–3 with a retry, where a non-converging
  phase 3 means C missed T and phase 1 continues), `EPS3=1` in `strip_group_cert.py`, unit param
  `eps3`. `SparseOperator` gets a lean mode for A3 (int32 indices, float32 coefficients, chunked
  products, preconditioner statistics on the device). That is about 25 GB for 2·10⁹ nonzeros, so one
  H200 is enough.

## 2026-12-10 (night): S.6b and X.4 fail, the ε-interior LP works, H + 0c663 exact

- **H + 0c663 is exact** (145 classes, K = 159 281, η = 0 in round 0, D = 2²⁶). The centre LP took
  4.5 h on 2.08 M folded rows. Checked independently by `search/strip_bf_check.py`, a numpy integer
  Bellman–Ford over all 5 751 799 step edges with no SCC restriction and no warm start: fixed point
  after 287 sweeps.
- **S.6b, φ-only cutting plane, union I from H: ✗.** The method (`search/strip_cutplane.py`):
  - separate the positive cycles of the carried weights (`csrc/cycle_sep.c`);
  - add each cycle as a row in φ;
  - move φ by the least L1 change, with a margin;
  - detect implicit equalities with a max-slack LP, solve them exactly over Q, and rescale D.

  Over rounds 0–4 (57 min) it found 5 233, 2 820, 3 162, 3 091 and 2 861 new cycles. The letters
  changed grew from 1 440 to 4 328: the repair spreads rather than settling.
- **[ST] conj:inherit holds on H → I** (`search/strip_inherit.py`).
  - An I edge maps to the H edges with the same (vertex type, a, b, column, kind) whose states are
    joint-run partners of its states. Partner sets reach 218 states, giving 4.2·10⁸ lookups.
  - 39 104 of the 39 404 tight edges of I (99.2 %) are images of T(H). Of the other 300, 252 have
    no H counterpart and 48 map to slack H edges. None reads a new window.
  - The image itself has 79 811 edges, about half of them slack in I.
- **X.4 working-set centre rounding: ✗** (`search/strip_workingset.py`).
  - Seeded with that image, the centre LP on I takes 86 s on 73 k rows, against 8.3 h for the full
    LP, and gets T̂ = 39 092 at once.
  - The extension test then finds 28 768 violating cycles (413 k new edges). The 485 k-row LP of
    round 1 was still running after 1.5 h.
  - On 69 + 0db6d, 18 rounds (1 140 s) still find 633 cycles per round. The full folded LP takes
    13 s. The folded working-set variant (`SYM=1`) let T̂ drift above |T|; not pursued.
  - The cause: the centre of a relaxation places the letters it frees in the middle of ranges that
    the unseen rows cut down.
- **`csrc/cycle_sep2.c`**: longest-path relaxation with Tarjan's subtree disassembly. A positive
  cycle is reported when it closes, instead of being pumped until the next scan. On the round-1
  instance of I it took 37 s against 525 s for `cycle_sep` (2.2·10⁸ against 6·10⁹ relaxations) and
  found 34 220 cycles. Random tests (300 graphs) check cycle positivity, feasibility of the returned
  potentials on enabled edges, and completeness when it reports none.
- **S.6c, the ε-interior LP, works** (`search/strip_eps_interior.py`).
  - Replace the analytic centre by: maximize Σ s_e subject to A y + s ≤ b, 0 ≤ s ≤ ε.
  - If some point has slack ≥ ε on every row outside T, the optimal face has s = ε off T and 0 on T.
    Then *any* optimal point identifies T.
  - On D2 (folded LP 69 997 rows, ε = 10⁻⁶):
    - the IPM (120 s) and CPU PDHG (300 k iterations, 25 min) give the same T̂ of 55 011 edges;
    - no checked edge has slack between ε/10 and ε;
    - PDHG's split is the cleaner: < 10⁻¹² on T̂;
    - both round exactly in **round 0** (D = 2²⁵). The analytic centre's T̂ (55 031) needed round 2:
      20 of its edges were not implicit equalities.
  - So a first-order method on the full A3 LP can replace the IPM. That is the route to A3 now.

- **Cluster results ingested (2026-12-10):**
  - **Unit `94` (A3 by IPM) was OOM-killed at 900 GB** right after folding. It measured the A3 LP:
    - K = 3 659 951 with the word factor;
    - 1 488 343 381 product edges, 1 048 824 572 of them on cycles;
    - folded LP 498 071 507 rows × 116 147 011 columns;
    - 3.4 h for the skeleton, 4.5 h to the fold.

    That is 7× the earlier estimate and 200× union I. The A3 route is now S.6c, matrix-free: a GPU
    ε-interior PDHG over the edges, C rounding and the `cycle_sep2` check.
  - Unit `93`: A3 K = 3 659 113 (as locally), with 3 276 251 states on cycles. **H + C2 has
    K = 50 163 396**: the C2 blowup is real, and A3 is 14× smaller.
  - Unit `72`: **no HB violator on any of the 144 twisted tori with 49–56 cells**, so HB holds on
    all tori of at most 56 cells.
- PDHG iteration counts on the ε-LP of D2:
  - at 60 k iterations the split is not clean: ε = 10⁻⁶ gives KKT 0.64 and T̂ 43 256; ε = 10⁻⁴
    gives T̂ 52 281 with 5 215 rows in the band;
  - the scaled form (s = ε s′) and Halpern PDHG are no better at 60 k;
  - with the IPM the split stays clean up to ε = 10⁻⁴, and at 10⁻³ it visibly breaks (2 408 rows in
    the band). That band is the signature of an ε that is too large.

## 2026-12-10 (evening): skeleton builder, H + 0db6d, and the size of A3

- **H + 0db6d with the word factor AC{5555, aaaa} is exact** (145 classes, K = 99 076, η = 0 in
  round 0; centre LP 37 min unreduced; independent check over 2.46 M step edges). So 0db6d joins the
  main union at depth 4.
- **`csrc/ext_automaton2.c`.**
  - Raw subset states are deduplicated by a 128-bit fingerprint and freed once explored. Pending
    subsets are stored as uint16 lists when sparse. Allowed next columns come from precomputed
    256-bit masks, one per (row, letter, previous pair letter).
  - Byte-identical to the old builder on union I depth 4; 868 MB → 29 MB and 422 s → 13 s.
  - A fingerprint collision would merge raw states. The Lean simulation check of the skeleton
    catches that.
- **Skeleton sizes** (up automaton / product K):

  | union | up automaton | product K |
  |---|---|---|
  | I | 43 607 | 155 620 |
  | H + 0c663 | 45 933 | 159 281 |
  | H + 08e47 | 84 499 | 411 983 |
  | H + C2 | 1 815 190 | – |
  | **A3** | **384 569** | **3 659 113** (45 min in Python) |

  - The up automaton is not monotone in the window set.
  - The C2 blowup with H is joint. Each C2 class alone with H gives at most 1.0·10⁵. Leaving one
    C2 class out gives anything from 2.2·10⁵ (without 0d46a) to 1.8·10⁶.
  - The full A3 is 5× smaller than H + C2.
- **Consequence: unit 94 cannot finish.**
  - A3's product skeleton is 23× union I's. That means about 2·10⁸ product edges and 6·10⁷ folded
    rows, against 8.3 h of IPM for union I's 2.45 M.
  - Units 93 and 94 are withdrawn.
  - New plan: S.6b (local repair of carried sub-certificates), then S.6c (GPU first-order centre)
    as the fallback.
- K.1 pilot (`search/strip_kappa_triage.py`, exact lower bounds on defect costs relative to the 69
  classes): the classes used outside A3 at 3×7 (026f0, 0d56a, 0389c, 052bd, 08b57, 00e76, 03b1c)
  lie on **no cycle** of their depth-4 skeleton with the 69 classes. Every periodic configuration of
  69 + c has c-frequency 0.
  **Correction (2026-12-11 night):** that does not make c harmless. c's windows change which row
  pairs extend by 4 rows, and that can open positive cycles among the core's own windows: no cycle
  reads 0x0db6d either, yet 69 + 0db6d has a fake at depth 4. The triage now says 'no cycle' only
  when the carried core table also certifies 69 + c (η = 0); otherwise 'carry fails' (to the LP).
  Of the pilot classes, 0x026f0 is 'carry fails'.

## 2026-12-11 (continued)

- **Union I = H + 09c4e + 1cee7 (146 classes, K = 155 620) is exact** (η = 0, round 0, 39 404
  tight edges, D = 3·2²⁶).
  - The centre LP took 8.3 h on 2.45 M folded rows (E1: 2.9 h on 1.15 M), and the cold Howard check
    another 4.7 h.
  - An independent numpy Bellman–Ford over all 6 654 509 step edges agrees.
- **`SERIES=8` failed at scale.** The IPM ended "Unknown" on union I (3.75 h; the unreduced LP is
  feasible) and on H + 0db6d with the word factor (24 min). On D2 it had been 7× faster with an
  exact round 0. The cause is under investigation on the dumped H + 0db6d LP. `strip-union` units
  should run without `SERIES` until this is resolved.
- The Lean exporters accept the word factor: `WORDS=5555,aaaa` on 69 + 0db6d gives 212 certificate
  blocks and 81 soundness blocks, with all consistency checks passing (not yet built).

## 2026-12-11

### The structure note [ST]: series reduction is the one exact reduction that pays (7× on D2)

The note `paper/period2_06_structure_roadmap` proposes exact reductions of the centre LP beyond
`SCC_ONLY` and `SYM`. It is evaluated in ROADMAP §4b. Measurements on D2 (128 classes, folded LP
69 997 rows; tight set and exact certificate known):

- **Tooling.** `DUMP_LP=… DUMP_ONLY=1 strip_group_cert.py` saves the folded LP. Offline experiments
  are in `search/strip_lp_struct.py`: colour refinement, series reduction, IPM options and Clarabel.
- **Bisimulation of the product graph (X.2, `search/strip_bisim.py`): nothing merges.** Each of the
  255 898 cycle edges has its own weight form (χ(b), k, top c, kk, bottom c). The depth-4 state pair
  already determines the window history.
- **Colour refinement (X.1): 1.001×** (69 997 → 69 949 rows). The folded LP has no fractional
  symmetry beyond the two symmetries already used.
- **Series reduction (X.2, [ST] prop:series): 7×.** 70 % of the cycle vertices have in-degree one
  and 35 % have in- and out-degree one.
  - The method is Fourier–Motzkin elimination of every h orbit with one row of one sign and at most
    k of the other. It removes one row per elimination; the eliminated h are lifted to the midpoints
    of their intervals.
  - Results by k:

    | k | rows | IPM time |
    |---|---|---|
    | unreduced | 69 997 | 139 s |
    | 2 | 47 772 | 56 s |
    | 4 | 42 224 | 22 s |
    | 8 | 40 299 | 20 s |

    The gain is larger than the row count suggests, so the chains probably cost IPX's CG iterations
    (conditioning). Row-neutral 2 × 2 eliminations add nothing.
  - **End to end on D2 (`SERIES=2`): exact certificate in round 0** (|T̂| = 55 089).
  - `SERIES=8` is now the default of `strip-union` units. On union I it gives 2.45 M → 1.97 M rows
    (a timing run is in progress).
- **The box ±10³ binds at the reference centre.** 2 650 columns sit at the bound. The 20 edges tight
  only because of the box become slack once the eliminated h are free, with slack growing linearly in
  the box. Box size does not change the IPM time (10² to 10⁵: 20–23 s). HiGHS presolve marks 78
  further edges tight (postsolve of singletons). This is harmless, since round 0 certifies; with
  presolve off the lifted T̂ is the reference minus the 20 box edges, but the IPM takes 38 s.
- **X.5 (stop the IPM early): ≤ 20 %.** The last 15 of 48 iterations (gap 2 → 3·10⁻⁹) take 22 % of
  the time. HiGHS IPX solves the Newton systems by preconditioned CG, not Cholesky.
- **Clarabel (direct LDL): numerical error** at iteration 37 (157 s).
- **R.1′: the support of 0db6d's depth-4 fake.** The interior dual lives on 15 989 edges: 6.3 % of
  product vertices and 7 499 of 35 037 skeleton states (21 %), with half its mass on 953 states.
  The 200 decoded cycles carry only 1.4 % of the mass, so the fake is diffuse at the cycle level but
  local in the skeleton. A localized refinement U ⋉ A_w is feasible in size (about 7·10⁴ extra
  states for a 10-state word automaton).
- **H + C2 at depth 4 does not fit the laptop.** It was killed above 10 GB while building the up
  automaton. Unit `93` (bigmem) measures H + C2, H + 0c663, H + 08e47 and the full 162-class A3
  skeleton; the target class list is `hpc/units/data/A3_target_162.json`.

### 0db6d's fake is removed by a 9-state word automaton; union E1 (B2 + C2) certified

- **R.1, necklace statistics.** Under the Markov measure of 0db6d's interior dual
  (`search/strip_fake_words.py`), the fake's top and bottom row-pair processes agree exactly on every
  word of length ≤ 3, to 4·10⁻¹³, as the depth-4 skeleton forces. The first difference is at length 4:
  - **5555 against aaaa** (1.78 vs 2.08·10⁻³): four still live cells in the upper row of the pair,
    against the same in the lower row;
  - the pair is closed under the generation swap and the vertical flip.
- **R.2: the skeleton E₄↑ × E₄↓ × AC{5555, aaaa}.** This is the product with the Aho–Corasick
  automaton of the two words (`strips.word_skeleton`, `WORDS=5555,aaaa`).
  - **69 classes + 0db6d: exact η = 0 in round 0.** The plain skeleton has η = 5.0·10⁻⁴.
  - The word factor adds only 18 skeleton states (35 037 → 35 055); the centre LP took 13 s.
  - An independent integer Bellman–Ford over all 430 396 step edges agrees.
  - So A3 does not need depth 5. The depth-5 run (S.5) was stopped after 11 h in its automaton build.
  - The factor never rejects, so the product is sound whenever E₄ × E₄ is.
- **Warm-started exact check (`csrc/cycle_mean.c`, third argument).**
  - It relaxes integer longest paths from −D·h of the floating LP. When this converges, the
    potentials prove max cycle mean ≤ 0; otherwise Howard runs as before.
  - D2: 965 s → under 1 s. E1: the cold Howard ran over 2 h and was stopped; the warm start certified
    in under 1 s.
- **Union E1 = B2 + C2 (133 classes, K = 147 804) is exact** (η = 0, round 0; 51 683 tight edges,
  centre LP 2.9 h). An independent numpy Bellman–Ford over all 3 315 452 step edges agrees.
  **C2 joins.**
- **Unit `94` is now the full A3 sector certificate:** 162 classes, depth 4 × AC{5555, aaaa}, with
  `SCC_ONLY`, `SYM`, `SERIES` and the warm check, on bigmem. Unit `93` measures the skeleton sizes
  first.

## 2026-12-10

### Union H in Lean; the centre LP 90× faster (SCC_ONLY, SYM); four compression ideas closed

- **`StripRegular.SUHd4_sector_density_half` (144 classes) is kernel-checked**: 102 blocks, about
  1.3 days of wall time on the laptop; the axiom audit shows only `propext`, `Classical.choice` and
  `Quot.sound` (5.9 GB). It is imported in `GolDensity.lean`.
- **The centre LP only needs the edges on cycles (`SCC_ONLY`).** At η = 0, an edge that lies on no
  cycle of the product can always be made slack, so it is never in T. Such edges are 49–66 % of the
  total. D has one giant skeleton component (42 752 of 61 210 states). On D2 the LP falls from 4.2 h
  to 41 min, with the same exact certificate in round 0.
  - The first attempt dropped the 11 self-loops and rounded to slack 0.69. Self-loops are cycles too.
- **Symmetric points (`SYM`, `search/strip_sym.py`).** The product graph has two symmetries:
  - the generation swap, which maps each skeleton state to another and preserves χ;
  - the vertical flip, which exchanges the top and bottom row pairs, so the certificate satisfies
    φ(v k, flip g) = −φ(k, g).

  The maps on skeleton states are found by running the skeleton on transformed letters; the run is
  checked to be consistent. The analytic centre is invariant under them, so the LP can be solved on
  symmetric points with one row per edge orbit, and the tight set does not change. On D2 this means
  3.7× fewer rows, and the LP takes 2 min instead of 41 min (same 55 031 tight edges, exact in round
  0). On union I the gain is 2.1× (5.18 M → 2.45 M rows): 82 642 of 155 620 states are fixed by the
  swap. `strip-union` units now default to both options.
- **The exact cycle-mean check also reads only the edges on cycles** (D2: 1 426 s → 762 s).
- **Closed (no gain or η lost):**

  | idea | test | result |
  |---|---|---|
  | asymmetric depths | 69 classes, (up, down) = (4, 3) and (4, 2) | η = 0.0036 and 0.0070 |
  | up automaton only | 69 classes, depths 4 and 5 | η = 0.0094 and 0.0075 (depth 5: 25 946 states, a 6.2 h build) |
  | reset two-tier skeleton E₄(H)° × E₂(A3) | skeleton size | 1.25·10⁶ states |
  | HiGHS HiPO | solver test | process exits silently (highspy 1.15.1) |

  For comparison, η = 0.0056 at (3, 3). Both directions need depth 4.
- **F.1 pilot: 0x09d4e is zero-cost at depth 4 but charged at depth 5.**
  - Relative to the other 68 core classes, the defect cost is κ(0x09d4e) = 0 at depth 4 (floating
    LP, `search/logs/strip_defect_cost.jsonl`, 2.3 h).
  - In the depth-5 centre LP on the 69 classes (`m3_tight_d5.npz`), none of the 1 744 checked edges
    whose window is in 0x09d4e is tight: their minimum slack is 3.2·10⁻⁴, against a clean tight split
    below 10⁻¹³. A zero-cost cycle through a 0x09d4e window would put its edges in T, so κ > 0 at
    depth 5.

  The one A4 candidate is thus a junction that depth 4 cannot charge, not a ground-state class. This
  is floating evidence; an exact depth-5 κ LP would settle it.
- **Scale of A3.** A3 without 0c663 and 0db6d has a depth-4 up automaton of 296 166 states (H:
  32 462). The union target is A3 ∪ {0x09d4e} = 162 classes, because the 69 contain the A4 candidate.

## 2026-12-09

### Union H (144 classes) certified; roadmap rewritten after [SR]; efficiency probes

- **Union H = D + 10 classes (144 classes, K = 100 927)** certified exactly at η = 0 by centre
  rounding (`search/logs/S_unionH_d4_exact.npz`). The centre LP took 11.8 h, and the slack split
  was clean: 36 797 of 2.45·10⁶ step edges below 10⁻⁹, 39 608 below 10⁻⁷. Exact slack 0 in round 0,
  denominator 3·2²⁶. Lean export `StripSUHd4` (944 086 vertex potentials, 77 blocks) and `StripSUHa`
  (25 blocks).
  - The first build failed: the 4 096-leaf tree `SUHd4E` exceeded the code generator's recursion
    depth. `strip_lean_export2.py` now splits trees of more than 2 048 leaves into named 1 024-leaf
    subtrees, and smaller tables are unchanged. The build is running (61 of 102 blocks by evening).
- **Roadmap rewritten** after the guidance note [SR] (`paper/period2_05_sectors_roadmap`). The
  evaluation is in ROADMAP section 4. HPC queue: unit `72` is at 130 of 144 lattices UNSAT, 0 SAT.
  The `strip-cegar` chains (`82`–`84`) are recommended for cancellation (superseded). The M.3 pair
  search finished: 38 258 of 41 684 tight edges (91.8 %) lie on genuine bands; 3 426 remain.
- **H.1, cluster units.** New unit kinds:
  - `lean-blocks` kernel-checks J blocks at a time, with an axiom audit (tested locally);
  - `strip-union` runs the centre pipeline for one union (tested locally: 0x03d19 joined the 69
    classes by carry-over in 14 min).

  New units: `90` (union I = H + 09c4e + 1cee7), `91` (the 69 classes, as a test) and `92` (union H).
  Lean jobs now import the checkout's units.
- **S.1 (repair the carried-over φ): not local on the hard unions.** On D2, carried over from B2
  (`search/strip_repair.py`, log `strip_repair_D2_measure.log`):
  - 41 % of the skeleton states have no unique old partner: 2 089 have none and 15 648 have several;
  - the exact maximum cycle mean of the carried-over φ is 368 (in units of excess per step), with
    positive self-loops;
  - 60 Bellman–Ford passes found 450 positive cycles on 2 497 skeleton states and had not converged.

  So a cutting-plane repair would free about 40 % of all letter potentials. That is not the small
  exact LP [SR prop:cutting] hoped for. The guidance's evidence (F: 0 moved; B2: 354 moved) comes
  from unions where the carry-over was nearly exact.
- **S.3 (Moore minimization of the product skeleton): it shrinks K but loses η = 0.**
  - The up and down automata are already minimal; the product is not. K falls 35 473 → 23 647 (the
    69 classes), 61 210 → 41 051 (D), 100 927 → 64 156 (H) and 411 983 → 310 693 (H + 08e47).
  - The floating LP on the minimized 69-class skeleton gives **η = 4.8·10⁻⁴**, exact upper bound
    4.80·10⁻⁴ (`search/strip_min_lp.py`). Merging states with equal futures keeps the pruning but
    drops memory the certificate needs, so minimization is not an option.
- **S.4 probe (pruning/memory split M × A): no size gain** (`search/strip_split_size.py`). For
  H + 08e47 the skeleton E₄(W) has 411 983 states. E₄(H) with its reject state made absorbing
  (memory only), times E₃(W), has 689 573; times E₂(W) it has 306 316. E₃(W) alone has 103 239.
  The blowup sits in the depth-4 extension languages of these classes, not in how they are
  combined.

## 2026-12-08

### Rounding at the analytic center: union D2 (128 classes) certified

- `search/strip_center_cert.py` (and `FALLBACK=center` in `strip_group_cert.py`) solves the strip LP
  at η = 0 with zero objective by IPM without crossover, sets T̂ = the edges with slack < 10⁻⁹, and
  rounds with `strip_g3_exact`. **Union D2 = B2 + 5 classes (128 classes, 1 361 windows, K = 42 611)**:
  - the center LP took 4.2 h;
  - its slack split is less clean than at depth 5: 55 041 edges below 10⁻¹², 55 471 below 10⁻⁹,
    60 225 below 10⁻⁷ and 68 763 below 10⁻⁵;
  - the rounding nevertheless gives exact slack 3.7·10⁻⁹ in round 0 and **exact slack 0, certified,
    in round 2** (`search/logs/S_unionD2_d4_exact.npz`).

  The L1 route on D2 had stalled at exact slack 9·10⁻⁴ after 10 rounds. Its L1 objective was 67 693,
  far from the carried-over φ, and its duals gave a poor T̂.
- D1 fell into PDLP like D; union D (all 11 classes, 134) was restarted with `FALLBACK=center`.
- Lean export of D2: `StripSUDd4` (Lean form C = 81 725 684/2²⁵, 251 465 vertex potentials, 21 blocks)
  and `StripSUDa` (12 blocks), plus the generated Density, Classes and Sector modules. **Lean: sector
  theorem for the 128 classes, kernel-checked** (`StripRegular.SUDd4_sector_density_half`, standard
  axioms). 33 blocks one at a time, about 2.0 CPU-h, peak 22.4 GB. With 128 representatives, plain
  `decide` on the list length exceeded the recursion depth, so `strip_lean_sector_gen.py` now uses
  `decide +kernel` for the length and subset lemmas.

### Union D (134 classes) certified at the center in round 0; sector theorem in Lean

- **Union D = B2 + 11 classes** (03a1d, 03b98, 03c1e, 072b8, 08bf7, 08d5e, 08ddb, 08dde, 08ee7, 08fa7,
  09e4f): 134 classes, 1 441 windows, K = 61 210, 1.30·10⁶ checked step edges.
  - Before: the L1 route stalled in PDLP for 14 h.
  - With `FALLBACK=center` (log `search/logs/strip_group_cert_unionDc.log`):
    - the center LP took 5.2 h;
    - edges with slack < 10⁻¹², 10⁻⁹, 10⁻⁷ and 10⁻⁵: 57 879, 58 768, 65 012 and 75 882;
    - the exact solve (denominator 2²⁶) on T̂ = 58 768 edges gave **exact slack 0, certified, in
      round 0** (`search/logs/S_unionD_d4_exact.npz`).
- Lean export: `StripSUEd4` (Lean form C = 160 059 769/2²⁶, 512 790 vertex potentials, 42 blocks) and
  `StripSUEa` (depth-4 simulation with 135 218 joint states, 16 blocks). **Lean: sector theorem for the
  134 classes, kernel-checked** (`StripRegular.SUEd4_sector_density_half`, axioms propext,
  Classical.choice, Quot.sound). 58 blocks one at a time next to the E1c and H LPs, 14.9 h wall
  (11–17 min per block under contention), peak 24.2 GB.
- E1 (133 classes) was restarted with `FALLBACK=center` after 26 h in IPX; it is in its center LP.
- **The 16 classes that need a new φ** (the 18 A3 classes outside D ∪ E1 without the fake 0db6d and
  the excluded 0c663). All 16 at once over D (union G) give K = 1 739 675; stopped. Skeleton sizes
  (`search/logs/skel_size_D.jsonl`): 10 of them add little alone (K = 61 558–66 469), and together
  K = 100 927 (halves 69 282 and 87 294). The other 6 enlarge K alone: 08e47 146 470, 0da6d 100 972,
  0743a 82 833, 09c4e 74 549, 15aad 73 977, 1cee7 71 162. **Union H = D + the 10 (144 classes)** is
  running with `FALLBACK=center`.
- M.3 pair bands, run 2: by period 90 two more genuine bands, coverage 38 228 of 41 684 (91.7%).

## 2026-12-07

### M.3 at depth 5: the tight set from an interior point, and genuineness of its bands

- `search/m3_tight.py` with `DEPTH=5` (log `search/logs/m3_tight_d5.log`, 7.9 h, 4.0 GB): the strip LP
  at η = 0 with zero objective on the depth-5 product skeleton (K = 79 340, 521 198 vertices, 1.54·10⁶
  edges), solved by HiGHS IPM without crossover, which ends near the analytic center of the optimal
  face. The edge slacks split cleanly: **41 680 checked step edges below 10⁻¹³, the next above 10⁻⁵**
  (none in between). T = the 41 684 step edges with slack < 10⁻¹² (51 102 at depth 4).
- **Period 10 separates exactly** (`search/m3_tight_bands.py`, `search/logs/m3_tight_bands_d5.log`): all
  70 genuine period-10 bands of the depth-4 analysis have a tight product cycle, and all 40
  non-genuine ones have every cycle slack. This confirms the max-sum/max–min result of 2026-12-06 on
  the analytic-center certificate.
- Structure: 2 364 nontrivial strongly connected components of T. There are 2 132 of size 5, a few
  hundred of sizes 8–1 680, and one giant component of 12 728 vertices (31 468 at depth 4).
- **Genuineness of the simple cycles of T** (`csrc/band_genuine.c`). The code now takes
  `-DBG_WORDS=2` for horizontal periods up to 64 (`bin/band_genuine_w2`), and its output is identical
  to the 128-bit code on periods 8, 10 and 15.
  - **Small components (≤ 60 vertices):** all 463 distinct simple cycles as bands
    (`search/logs/m3_tight_bands_d5.txt`). **All 463 lie on a doubly periodic
    density-1/2 configuration of their horizontal period** (`search/logs/m3_genuine_d5_tight.txt`;
    periods 1 and 2 were tested at period 10). Periods 35 and 40 need 3.2·10⁷ and 2.7·10⁷ reachable
    states (10.6 GB).
  - **Components of 61–1 680 vertices:** short cycles were sampled (length ≤ 40, at most 3 000 per
    component; `MINC`, `LBOUND`, `CAP` in `m3_tight_bands.py`), giving 4 410 bands. All bands of
    period ≤ 25 and 60 random bands each of periods 28, 30 and 32 were tested: **838 of 838 are
    genuine** (`search/logs/m3_genuine_d5_tight_mid.txt`).
  - **Giant component:** 4 959 bands were sampled, mostly of periods 30–40
    (`search/logs/m3_tight_bands_d5_giant.txt`); 349 were tested (`search/logs/m3_genuine_d5_tight_giant.txt`).
    All 296 bands with period a multiple of 5, or 31, are genuine. **The 13 sampled bands of periods 34, 36
    and 39 are not.** Within horizontal period p, the vertical transfer from (b, c) never returns to
    (a, b), even horizontally shifted. `band_genuine` now also accepts a return to a shifted u, which
    covers configurations on a slanted period lattice. They also fail at period 2p (`-DBG_WORDS=3`).
    Neither upward nor downward does a zero-weight cycle of period p ever come up, so the band does not
    even lie on a horizontal domain wall between two density-1/2 phases of that period. In pictures they
    are splices of rotor-stripe pieces (`SaaSbb`) and stator blocks (`SSSS`).
- **But [CR conj:genuine] is about edges**, not cycles: T should equal the union of the edge sets of
  genuine band cycles. A simple cycle of T spliced from two genuine cycles at a shared vertex is in
  T without being genuine. The right test is therefore edge coverage. `search/m3_tight_cover.py`
  traces every band found genuine through T. **All 1 982 close into cycles of T**, as the ⊇
  direction requires, and they cover **30 321 of the 41 684 tight edges (72.7 %)**. Each of the 13
  bands has 3–30 uncovered edges.
  `search/m3_tight_target.py` covers the rest edge by edge. For each uncovered edge it tests the
  shortest cycle of T through it, then random-length shortest cycles, and adds genuine ones to the
  coverage. Edges that stay uncovered are the candidates for a counterexample.
- **Targeted coverage** (`search/logs/m3_tight_target_d5.log`, `search/logs/m3_genuine_d5_target.txt`;
  3.2 h). Round 0 tested 2 754 shortest-cycle bands (periods 10–64): 2 124 genuine, 68 not, 555
  unreachable, 7 overflow. Coverage rose to **37 830 edges (90.8 %)**. Three rounds with random
  lengths added only 8 edges. The rest (3 846 edges) form 241 small pieces in four symmetric copies:
  - 128 *detours* leave the covered part of T at one vertex and rejoin it at another;
  - 9 pieces have no covered vertex. Four of them are copies of one closed period-72 cycle, which
    `band_genuine -DBG_WORDS=3` finds **genuine** (375 840 reachable states). It splices a 36-column
    pattern with its mirror image, and the 36-column half alone is unreachable.

  Coverage is now **38 126 (91.5 %)**. `search/m3_tight_pairs.py` closes walks through a piece and one
  of its symmetric images (periods 46–96). Of the first 315 such walks tested, 5 (period 78) are
  genuine (+62 edges); 305 are unreachable and 13 overflow. I stopped the run at period 80 to free
  memory for a Lean build.
- **State of [CR conj:genuine] at depth 5.**
  - Shown so far: T ⊇ the edges of every genuine band found, and 91.7 % of T lies on genuine bands.
  - Open: whether the remaining ~3 500 detour edges lie on genuine bands of larger period, or on more
    complicated combinations of pieces. Otherwise they are fakes of a new kind, junctions that cost
    nothing at depth 5.
  - The 40 dislocation fakes of depth 4 are gone at depth 5.

### Unions: F certified, D split

- **Union F = union A + 10 classes (121 classes, 1 249 windows, K = 37 689)**, with the restricted LP
  skipped (`SKIP_RESTRICTED=1`). The L1 LP was optimal in 4 h with **0 of 46 001 letter potentials
  moved** (objective 10⁻¹²): the carried-over φ was already feasible up to the floating tolerance.
  Rounding gave exact slack 2·10⁻⁹ in round 0 and **exact slack 0, certified, in round 1**
  (`search/logs/S_unionF_d4_exact.npz`). The 10 classes are the C2 classes without 0x0c663. F and B2
  share the 111 classes of A; their union is E1 (133 classes, K = 147 804), whose L1 LP has been
  running in IPX for 15 h.
- **Union D** (B2 + 11 classes, K = 61 210): the IPM of its L1 LP failed, and the PDLP fallback of
  `strips._linprog` ran for 14 h without finishing. I stopped it and split D into D1 (6 classes) and
  D2 (5).

## 2026-12-06

### M.3: the 40 non-genuine period-10 bands are tight on the whole optimal face

- `search/m3_slack_lp.py` (log `search/logs/m3_slack_lp.log`, 2.7 h): with η = 0 fixed, maximize the
  total slack (each edge capped at 1) on the 2 197 edges of T̂ that carry the 40 period-10 bands not
  realized by density-1/2 configurations of horizontal period 10 or 20. **Optimum 0; no edge has slack
  above 10⁻⁶** (floating, HiGHS). So these bands lie in the tight set T of the whole optimal face: they
  are tight for every η = 0 certificate on this skeleton, not only for ours.
- Consequence for [CR conj:genuine]: it survives only if each of these 40 bands is the row triple of a
  doubly periodic density-1/2 configuration of horizontal period ≥ 30 (with a rows-above-and-below
  pattern of period 30, 40, …). Otherwise T contains non-genuine bands and the conjecture is false
  as stated.
- **Period 30: none of the 40 is genuine** (`csrc/band_genuine.c` on the tripled bands,
  `search/logs/m3_genuine_p30_tripled{,_big}.txt`; 2·10⁶–1.5·10⁷ reachable states, hash capacity now
  set by `BG_LOG2HC`; 14 + 11 min, 5.6 GB). The best closing cycle has weight exactly −6 for all 40,
  after −2 at period 10 and −4 at period 20: each 10-column copy of the band costs 2 in every
  horizontally periodic configuration tested, with no amortization. Picture: 28 of the 40 contain a
  period-4 stator stripe (`.SSS`) squeezed into period 10 (a dislocation); the other 12 are period-5
  rotor/stator rows (`aSbSa`, `.S.bS`) with a defect. The depth-4 skeleton cannot see the cost of the
  dislocation, so these are **fakes of value exactly 0**: η = 0 is attained, but T contains
  non-genuine bands. Barring genuineness at periods ≥ 40 (p ≤ 31 in the 128-bit code), which the
  linear cost makes implausible, [CR conj:genuine] is false for the depth-4 skeleton. The question
  moves to depth 5: does the deeper skeleton charge the dislocation and leave only genuine bands
  tight?
- **Depth 5 charges some of the dislocations.** `search/m3_cycle_slack.py` with `DEPTH=5` (log
  `search/logs/m3_cycle_slack_d5.log`, 12.7 h, 22 GB peak). The product of the minimal depth-5 up
  automaton and its flip has 79 340 states, 521 198 vertices and 1.54·10⁶ edges, and carries 584 product
  cycles of the 40 bands (332 at depth 4). Strip LP at η = 0, maximizing the total cycle slack (each
  capped at 1): optimum 462. 470 cycles are slack, and **14 of the 40 bands have every cycle slack** at
  this one certificate (10 at the cap, 4 at min ≈ 0.785). So at depth 5 those 14 bands are not in the
  tight set. At depth 4 all 40 were tight on the whole face. The other 26 bands have a cycle at zero
  slack here. A max-sum optimum need not have maximal support, so a max–min LP decides them (`MAXMIN=`
  mode: t ≤ s_c on their 394 cycles, maximize t; positive duals mark the forced tight cycles).
- **Max–min results (2026-12-07).** Depth-4 control on all 40 bands (`search/logs/m3_cycle_maxmin_d4.json`,
  3.8 h): **t = 0**, as expected. Forced-tight weight sits mainly on 8 bands (dual ≈ 0.109 each) and
  4 more (≈ 0.031). **Depth 5 on the 26 remaining bands** (`search/logs/m3_cycle_maxmin_d5.json`,
  13.9 h): **t = 0.4**, so every cycle of these 26 bands is slack, at least 0.4, in one η = 0
  certificate. Averaging it with the max-sum certificate (where the other 14 bands are slack) gives
  one η = 0 depth-5 certificate in which **all 584 cycles of all 40 non-genuine period-10 bands are
  strictly slack**. So at depth 5 none of them is in the tight set T, while at depth 4 all 40 are
  tight on the whole optimal face. The extra row of extension charges the dislocations, as
  [CR conj:genuine] needs. (Floating HiGHS IPM; a margin of 0.4 against tolerances of 10⁻⁸.) The
  LP is also feasible at η = 0 at depth 5, as expected since the 69 classes certify at depth 4. What
  remains for M.3 at depth 5: the full tight set (all bands, all periods) and genuineness of every
  band in it.

### Class additions at depth 4, exact: 76 of the 93 classes keep η = 0 with the same φ

- `search/strip_class_screen.py` (logs `search/logs/strip_class_screen_d4*.jsonl`): instead of a new
  LP per class (2.7 h, floating), carry the exact letter potentials φ of the 69-class depth-4
  certificate over to the skeleton of W' = 69 classes + one class. The map goes along the joint run
  of the new and old skeletons: a new state paired with one live old state takes its φ. Then the
  exact Bellman–Ford of `strips.lean_form` (η = 0) and `check_lean_form` either certify η = 0
  exactly or fail. About 6 min per class, all of it the skeleton build.
- **35 classes leave the skeleton unchanged** (same table, 35 473 states) and certify η = 0 exactly
  with φ unchanged. **41 change it slightly** (0–276 new states, at most 40 states paired only with
  the dead state and 48 ambiguous) and certify exactly with the carried-over φ. Among them is 0x03d19,
  which lowered η at depth 2. So **76 of the 93 A3 classes outside the 69 are individually
  compatible with the exact certificate**.
- **17 fail**: 0173a 03738 0527d 057a9 0703a 07338 0743a 08e47 08fe7 09c4e 0d269 0d2ed 0da6d 0db6d
  15aad 1cee7 28f47. Each reorganizes the skeleton: about 15 000 new states pair with 2–14 old
  states whose φ differ (median 0.17), so no transfer rule works. On 0x0527d the rules first, last,
  elementwise min and max all fail Bellman–Ford. These need the LP (running on 0527d and 0173a):
  η = 0 with another φ, or a real fake.
- The union of the first 26 passing classes (95 classes, 1 054 windows, 35 571 states) also
  certifies η = 0 exactly with the carried-over φ.
- **The floating LP keeps η = 0 on 0527d and 0173a** (57 min each), so these transfer failures
  need a different φ, not a new fake. **All 17 done** (`search/logs/strip_class_add_d4.jsonl`, 1–4 h
  each): 16 keep η = 0. **0x0db6d gives η = 5.02·10⁻⁴** (K = 35 037, fewer states than the 69
  alone). Its dual circulation (`search/strip_fake_class.py`, `search/logs/fake_0db6d_d4.jsonl`,
  200 cycles) mixes short bands. The positive-χ part is period-5 bands with a dense stator row
  `.SSSS` or `SSS.S` between sparse rotor rows; it is balanced by period-5 and period-8 bands of
  negative χ. HB is proved for vertical periods 3–6, so no configuration of small vertical period
  realizes it: a depth-4 fake. So **92 of the 93 A3 classes outside the 69 keep η = 0 at depth 4 one
  at a time**.
- **Union of all 76 at once: too large.** The up-automaton construction took 54 min and its product
  skeleton reached > 50 GB, held mostly in the memory compressor; I killed it. Unions now grow in
  stages, with a guard that kills any automaton build above 16 GB.
- **Union A: 111 classes with an exact η = 0 certificate** (`search/strip_group_cert.py`; the 69
  classes plus 42: the 26 above and every class that leaves the skeleton unchanged; 1 149 windows,
  35 725 states). Carrying φ over leaves 176 states without a single old partner, and Bellman–Ford
  fails. The *restricted LP* fixes φ on the 35 549 states with one old partner, leaves the other 279
  letter potentials and all vertex potentials free, and sets η = 0: optimal in 4 min. The
  tight-subspace rounding of `search/strip_g3_exact.py` on it (dual > 10⁻⁶: 50 744 equations, rank
  40 786; common denominator 2²⁵) gives **exact slack 0, certified**, in round 0 (22 min). The
  certificate is in `search/logs/S_unionA_d4_exact.npz` and the class list in
  `S_unionA_d4_classes.json`. So the sector theorem extends from 69 to 111 of the 162 A3 classes.
- **Lean: sector theorem for the 111 classes of union A, kernel-checked** (2026-12-07;
  `StripRegular.SUAd4_sector_density_half`, standard axioms). `search/strip_lean_export2.py` and
  `search/strip_lean_alive_export.py` were run with `STRIP_CLASSES=search/logs/S_unionA_d4_classes.json`.
  They produced `StripSUAd4` (Lean form η = 0, C = 171 573 511/2²⁵; 215 530 numbered vertices; 16.9 MB
  of data in 106 vertex blocks, 18 modules) and `StripSUAa` (5.4 MB, 78 blocks, 10 modules).
  `search/strip_lean_sector_gen.py` (new) writes the remaining modules: `StripSUAd4Density`,
  `StripSUAd4Classes` (the 111 representatives, kernel check of all 111 × 16 images against the
  tables; `winCode`, `symW`, `colOf` are reused from `StripS69Classes`) and `StripSUAd4Sector`.
  `InSUAd4_of_InS69` shows the 69 classes are among the 111, so the new theorem contains the old one,
  and sharpness carries over (the 8×14 witness lies in the 69). Build: 28 blocks one at a time
  (`strip_lean_build.sh 1`), 2.0 CPU-h, peak 23.9 GB (one block), 8.7–24 GB per block.

### Union B2: 123 classes, exact η = 0 at depth 4 (L1 fallback) (2026-12-07)

- Union B (the 69 + 54) needed the full LP: the restricted LP (φ fixed on single-partner states) is
  infeasible. Min C at η = 0 has (nearly) zero duals, so rounding by duals (|T̂| = 1) and by reduced
  cost (|T̂| ≈ 32 600) both stalled at exact slack 10⁻⁶–10⁻⁵ over 3–12 rounds. Union C1 (A + 11) showed
  the same behaviour.
- **L1 fallback** (`strip_group_cert.py`): free the carried-over φ but minimize Σ |φ − φ₁| over them.
  On B2 (union A + the 12 classes of B outside A, 1 293 windows, K = 38 001) it is optimal in 3.7 h
  with **only 354 of 80 661 letter potentials moved**. Its duals give |T̂| = 51 972, and the rounding
  certifies **exact slack 0 in round 0** (25 min). Certificate in `search/logs/S_unionB2_d4_exact.npz`,
  classes in `S_unionB2_d4_classes.json` (123). The first run crashed after the LP on a slice of the
  solution vector (fixed; the LP solution is now saved as `*_lpx.npy`).
- **Lean: sector theorem for the 123 classes, kernel-checked** (`StripRegular.SUBd4_sector_density_half`,
  standard axioms). Built with the same pipeline as union A: `StripSUBd4` (Lean form C =
  26 502 200 465/2²⁵, 228 662 vertices, 18.0 MB, 112 blocks in 19 modules), `StripSUBa` (5.8 MB, 83
  blocks in 11 modules), and the generated Density, Classes and Sector modules. 30 blocks one at a
  time, 2.2 CPU-h, peak 25.7 GB (one block).
- Union C (A + the other 22 classes passing the screen) exceeded 26 GB in the skeleton build. Its
  second half C2 gives K = 775 441, while A + any single one of the 9 C2 classes screened so far gives
  K ≈ 35 700–35 880 (`search/strip_skel_size.py`, `search/logs/skel_size_A_C2.jsonl`). So the
  blowup comes from class interactions, not from a single class. Bisection: each half (5 and
  6 classes) and every half + one class stay at 35 950–36 360. 10 of the 11 without 0x0c663 give
  37 689. **0x0c663 together with 0x09f6c, 0x0aa55, 0x0ac56 and the other six classes triggers it**:
  the depth-4 up automaton jumps from ≈ 10 400 to 24 511 states and the product to 775 421. A
  threshold effect in the minimal extension automaton. 0x0c663 is left out for now.
- Next: union D = B2 + the 11 classes of C1 (L1), then the rest in small groups.

### Class additions at depth 2 (all 93 classes)

- `search/strip_class_add.py`, DEPTH=2 (`search/logs/strip_class_add_d2.jsonl`; all 93 certified by
  the exact cycle-mean check): 91 classes leave η at the 69-class value 1/77. Two **lower** it,
  0x03d19 to 1/80 and 0x0d2ed to 1/92. The skeleton is built from the window set, so adding windows
  changes the automaton: the bound is not monotone in the window set.
- Depth 3 (`search/logs/strip_class_add_d3.jsonl`, ~10–35 min per class, floating): **all 93 give the 69-class value η = 1/179 = 0.005586592** (to 10⁻⁹). Adding any one class changes nothing at depth 3.
- Depth 4: the first class back (0x00201, 2.7 h) gives η = 0 (floating), with the same skeleton size as the
  69 classes (35 473 states, 214 674 vertices).

## 2026-12-05

### (L3) Sector theorem for the 69 classes, kernel-checked (2026-12-05, evening)

- **`StripRegular.S69_sector_density_half`** (`GolDensity/StripS69Sector.lean`; axioms propext,
  Classical.choice, Quot.sound): if every pair window of a configuration lies in one of the 69 window
  classes of the 3×10 optimum, its period-2 phase-averaged density on every n × n square is at most
  1/2 + ε for n ≥ N(ε), uniformly in position. This is the first regular strip certificate that gives
  exactly 1/2 at all widths on a sector (ROADMAP G.3), now checked end to end in Lean.
- Pieces: the exact η = 0 certificate (`results/local/S69_depth4_exact_certificate.npz`; denominator 2²⁵,
  214 621 numbered product vertices, 418 438 edges) exported by `search/strip_lean_export2.py` as
  `StripS69d4` (16.8 MB of data, 105 vertex blocks in 18 modules, `S69d4_edges`). The soundness of its
  skeleton (product of the depth-4 up and down extension automata, 35 473 states) comes from the
  layered simulation (`search/strip_lean_alive_export.py`, `StripS69a*`: depths 1–4 with 4 873,
  7 113, 18 550 and 85 808 joint states; `S69a_sound`). `TabCert2.density_half_of_sound` combines
  them into `S69_density_half` (hypothesis: `WinOK S69d4T.vlist`).
- `GolDensity/StripS69Classes.lean` restates the hypothesis without the exported tables. `winCode`
  is the pair-window code of `gol_density.pairwin`, `symW` the 16 symmetries, and `S69reps` the 69
  class representatives (hex, as in `hpc/units/data/support_A2D_3x10.json`). `S69_winOK`: windows in
  these classes ⇒ `WinOK`. Two kernel checks: all 69 × 16 images lie in the tables, and the
  interleaving of three column letters is inverted correctly on all 2¹⁸ triples (~3 min).
- Cost: 33 modules, ≈ 2.4 CPU-h (some timings taken under contention), at most 24 GB per vertex
  block. **Run at most 2–3 blocks in parallel.** The first build attempt started every block at once
  through `lake build` of a top module, and the machine rebooted. `search/strip_lean_build.sh JOBS
  BLOCKS TOPS` now builds the blocks with xargs and logs peak memory per module. It builds the top
  modules only after every block has built.
- **Sharp** (`GolDensity/StripS69Sharp.lean`, `S69_sector_sharp`, standard axioms): the 8×14 torus
  witness is a period-2 oscillator of density exactly 1/2 with every pair window in the 69 classes
  (checked by the kernel on one tile, 17 s). The (10,1) and (7,4) family witnesses also lie entirely
  in the 69 classes (Python check), so all three hard witnesses are inside the sector.
- Also kernel-checked earlier today: `S69d1_density` (depth-1 skeleton, η = 1/68, the same pipeline
  at small scale).
- **Class additions at depth 1** (`search/strip_class_add.py`, DEPTH=1; `search/logs/strip_class_add_d1.jsonl`): adding any one of the 93 A3
  classes outside the 69 leaves the depth-1 slack at 1/68 (LP values within 2·10⁻⁹ of 1/68; all 93 certified by the exact
  cycle-mean check, 5–19 s each). So no single class creates a new fake at depth 1. Depth 4 is next.

## 2026-12-04

### (L3) pilot: the strip pipeline end to end in Lean (2026-12-05)

- `GolDensity/StripCheck.lean`: a *table certificate* (`TabCert`: transitions with reject, integer
  φ, ψ, η, C over a denominator D, a window test, potentials h1, h2 on explicit vertex lists) and a
  Boolean checker of the four `Edges` conditions in integers; `TabCert.edges_of_check` proves that a
  successful check gives `Edges` for the associated real certificate, so `period2_density_of_code_cert`
  applies.
- `search/strip_lean_export.py` exports a certificate as a Lean data module, tables packed into large
  natural numbers read by GMP-accelerated shifts. Pilot `GolDensity/StripPilot.lean`: the trivial
  skeleton on the 69 classes, uncoupled (η = 95326/2²⁰ ≈ 0.0909, 888 product vertices): `pilot_check`
  by `decide +kernel` in ~70 s (axioms propext, Quot.sound only), and **`pilot_density`**: every
  period-2 configuration whose windows lie in the 69 classes has density eventually
  ≤ 1/2 + (C + η(w + 1))/(2(w + 1)) + ε. A pipeline check, not a new bound: LP → exact form → Lean
  data → kernel → density theorem, with standard axioms.
- Scaling to the exact depth-4 certificate (2·10⁵ vertices, extension skeleton) needs balanced lookup
  structures instead of packed arrays for h2 and R2, data split across modules, and the simulation
  check for the reject states.

### M.3: the tight set of the exact 69-class certificate (2026-12-05)

- Structure of T̂ (51 077 edges): one strongly connected component of 31 469 vertices, 716 of size 5
  (single period-5 bands), and a few dozen of sizes 8–43 (periods 5 and 10). Decoded bands are pieces
  of stator/rotor stripe structures (e.g. `.bb.. / SS.SS / .a.S.`), with mean excess ±0.4 or +0.6
  per band; only the fake's combination averages 0.
- **Period-5 part of [CR conj:genuine]: confirmed.** `csrc/cyclic_strip.c` enumerates horizontally
  period-p configurations on a window set (vertical transfer over cyclic row pairs, integer
  Bellman–Ford at mean 0, tight edges inside strongly connected components). For the 69 classes at
  p = 5: 222 core row pairs, no density above 1/2, 5 tight components, 282 tight row triples (the
  period-5 density-1/2 configurations). All **56 distinct period-5 bands of T̂** (up to rotation) are
  row triples of these genuine configurations; none is spurious.
- **Period 10** (`csrc/band_genuine.c`: for a band u → v, explore the cyclic transfer from v and test
  whether w(u) + longest(v → u) = 0, 128-bit states): of the 110 distinct period-10 bands of T̂ (not
  doubled period-5 ones), **70 are genuine and 40 are not** within horizontal period 10 (best cycle
  weight −2); doubled to period 20 they still are not (−4; 10⁵ reachable states). Since the exact
  certificate forced all of T̂ tight, these 40 may be tight only for our certificate (T̂ ⊋ T) rather
  than on the whole optimal face. Deciding that: an LP with η = 0 maximizing their slack
  (`search/m3_slack_lp.py`, 2 197 edges on 2 420 cycles), running. Positive slack means they are not in
  T (consistent with [CR conj:genuine]); zero means T contains non-genuine bands at these periods.
- The giant component (long cycles, e.g. the binding cycle of length 80) is not yet tested.

### M.2: max-plus skeletons with an intertwiner, no gain (2026-12-05)

- `strips.solve_modes`: N = skeleton × {modes}, a run may switch mode at every column, weights
  φ(k, m, g, m′) on transitions, P_N = maximum over mode sequences; intertwiner "copy" (the bottom
  run takes the top run's mode sequence) or "delay" (the previous top mode). One LP per (N, τ)
  [CR prop:intertwiner]; values certified by the exact cycle-mean check. One mode reproduces the
  deterministic LP exactly.
- 69 classes: trivial base 1/11 with 1, 2, 3 modes; 2-local 1/59 (uncoupled and coupled, 1–3
  modes, copy and delay); depth-1 extension 1/68 uncoupled and 2/145 coupled, unchanged with 2
  modes under both intertwiners. **No gain anywhere**, even at twice the skeleton size, as
  [CR rem:obstruction] predicts (no finite intertwiner makes the queue's global choice). M.2 is
  dropped by its stop rule.

### Cluster sync (2026-12-05, afternoon)

- `81_strip_cegar_S69`: iteration 8 at 0.5042668 (plain refinement, still falling ~0.0004 per
  iteration). `70_hb_box_9`: 173/246 cubes UNSAT, none SAT. `72_hb_tori_49_56`: 115 of 144 lattices
  UNSAT, none SAT. `20_thin_A3g1` at 3×11: time limit, not converged (primal below the A3 value, so
  not feasible). Unit `87` (A3 depth sweep) submitted as one 24-hour job; `12` stopped (G.0).

### Compute roadmap (2026-12-05): exact cycle-mean verifier, warm starts

- New guidance `paper/period2_compute_roadmap` ([CR]) folded into ROADMAP.md as the compute plan
  (tasks G.0–G.4, M.1–M.3, L.1–L.6).
- **G.2** `csrc/cycle_mean.c` + `strips.exact_slack`: the best slack of letter potentials φ is the
  maximum cycle mean of the product graph [CR prop:elim]; Howard's policy iteration finds a candidate
  cycle S/L, integer Bellman–Ford on L·w − S confirms it, and a correction loop replaces the
  candidate by any positive cycle the predecessor graph exposes. Agrees with `verify_exact` on A3
  (and is tighter, being optimal for the given φ). On the 69-class depth-4 product (2.1·10⁵
  vertices, 6.3·10⁵ edges) it certifies **η = 471/(80·2³⁰) ≈ 5.5·10⁻⁹** for the IPM φ on the 2⁻³⁰ grid
  (binding cycle of length 80). The first version took 38 min in Bellman–Ford; the queue-based
  (SPFA) confirmation does 2·10⁵ edges in 0.4 s.
- **G.1, warm starts (primal only).** `cegar_loop` lifts φ, ψ, η, C of the previous certificate to
  the refined skeleton (a new state maps to the old one by shortening the factor suffix to the
  longest factor of the old sequences) and passes them to PDHG. On A3 (coupled, L = 8, three
  iterations): 589 s warm against 717 s cold, but iteration 1 was slower warm (47 296 PDHG iterations
  against 31 360) and iteration 2 faster (64 320 against 74 240), with the same verified values.
  Inconclusive: the vertex potentials and the dual are not lifted yet, and PDHG on the CPU is
  slower than HiGHS's interior point at these sizes anyway.
- **G.4, compact product builder** (`csrc/product_build.c`, `strips.build_product_arrays`,
  `strips.solve_arrays`): the product graph in flat arrays (about 20 bytes per edge) and the LP
  assembled with numpy. Identical vertex and edge counts to `build_product` on A3 (trivial, 3-local,
  up+down extension) and the same LP values.
- **C extension automaton** (`csrc/ext_automaton.c`, `strips.extension_skeleton_c`, now the default
  for depth ≥ 2): subset construction over pairs of added columns, then Moore minimization; the same
  minimal automaton as the numpy and recursive versions (pair-product check, no disagreement, at
  depths 1–3 on A3 and the 69 classes). A3 depth 3 (upward): 49 857 states in 39 s, where Python
  ran over 40 min without finishing.
- **A3 sizes for the depth sweep (M.1)**: depth 2: 46 226 skeleton states (up × down), 1.56·10⁶
  vertices, 9.8·10⁶ edges (4 s); depth 3: 549 884 skeleton states, 2.61·10⁷ vertices, 1.68·10⁸ edges
  (100 s). About 10⁹ LP nonzeros at depth 3 as an explicit matrix; the matrix-free operator below
  needs ~20 bytes per edge (≈ 4 GB of index arrays at depth 3; unit `87`).
- **Full window set, exact depth-1 extension (L.1 / [CR q:compress])**: the upward automaton
  (112 526 states, 3 s in C) gives a product of 1.86·10⁷ vertices and 2.87·10⁸ edges (196 s):
  about 7 GB matrix-free, so unit `88` asks one GPU for its η. Up × down has 4.67·10⁶ skeleton states
  (624 s in Python); its product build was stopped after 76 min at 15 GB, still expanding (several
  10⁸ edges at least; out of reach for one GPU).
- **Matrix-free PDHG** (`pdhg.StripOperator`, `solve_arrays(method="mfpdhg")`): every edge row has
  the fixed shape h(dst) − h(src) + φ(k, top) − φ(kk, bot) − η, so A y and Aᵀμ are gathers and
  scatter-adds over the int32 edge arrays (h(start) pinned by masking). Same values as HiGHS on A3
  (trivial, 3-local) and the 69 classes at depth 2, all certified by the exact slack.
- **G.3 pipeline validated** (`search/strip_g3_resolve.py`, `search/strip_g3_exact.py`): T̂ = edges
  with dual mass; the T̂ equations h(t) − h(s) + φ(k, top) − φ(kk, bot) = η* − χ; rank and pivots
  modulo a prime (vertex potentials first, ±1 pivots); exact elimination over ℚ with the free
  variables at their LP values rounded to 2⁻²⁰; back-substitution; the exact cycle-mean check. On the
  69 classes at depth 1 (uncoupled): 475 tight edges, rank 456 of which only 71 pivots on letter
  potentials; result **an exact certificate with η = 1/68 exactly** (common denominator 17 825 792),
  in under a second. Depth 2: rank 215 (9 letter pivots), **exact η = 1/77**. [CR prop:round] works
  as stated.
- **G.3 at depth 4 (η* = 0)**, on a fresh IPM solution (C pipeline, 2.4 h; its plain grid rounding
  gives η = 1.7·10⁻⁷). (a) T̂ from the dual support (3 317 edges, reduced costs up to 3·10⁻⁵): exact
  slack 3/2²¹ ≈ 1.4·10⁻⁶ — the dual support misses tight edges. (b) T̂ = near-tight edges (reduced cost
  < 10⁻⁶) on cycles of that subgraph: 51 075 edges, the same count as for the earlier, independent IPM
  solution, so a stable structure; rank 41 022 (5 857 letter pivots), all pivots ±1 (denominator stays
  2²⁰), exact solve in 32 s; but exact slack 11/24641536 ≈ 4.5·10⁻⁷, because back-substitution moves
  letters by up to 9·10⁻⁵, more than the ~10⁻⁶ slack of the next edges. (c) [CR]'s iteration, free
  variables on the 2⁻²⁴ grid: round 0 gives exact slack 3/788529152 ≈ 3.8·10⁻⁹, its binding cycles
  have 47 edges of which 2 are outside T̂; with them added (|T̂| = 51 077), **round 1 gives exact
  slack 0: an exact regular strip certificate with η = 0** on the 69 classes, with the extension
  automata of depth 4 as the only skeleton, uncoupled, common denominator 2²⁴
  (`results/local/S69_depth4_exact_certificate.npz`). It proves density ≤ 1/2 at every width for
  every configuration whose windows lie in the 69 classes (soundness of the pruning: rows extend,
  `StripExtend`/`StripWitness`). It was found and checked with the C builder and
  `csrc/cycle_mean.c`; an independent check in Python (`search/strip_g3_independent_check.py`:
  `build_product`, integer Bellman–Ford at η = 0, direct enumeration of the `StripRegular.Edges`
  conditions) **passes**: Bellman–Ford at η = 0 converges on the Python-built product (no positive
  cycle), giving C = 56322282/2²⁵ ≈ 1.68 and 214 621 vertex potentials, and all four edge conditions
  hold (`search/logs/strip_g3_independent_check.log`). Remaining for a theorem: (L3) in Lean.
- **G.3, the tight set of the 69-class depth-4 optimum.** From the integer potentials of the exact
  check, edges whose reduced cost is within τ of zero and lie on cycles of that subgraph: only the
  binding 80-cycle at τ ≤ 10⁻⁹; a stable set T̂ for τ = 10⁻⁶–10⁻⁵ (the IPM accuracy is ≈ 10⁻⁷):
  51 075 edges, 35 950 vertices, 785 strongly connected components, cycle rank 15 910. Rounding onto
  A_T̂ [CR prop:round] is therefore an exact sparse system of 15 910 cycle equations in the letter
  potentials (two per edge): the 1–2 week item of [CR]. Meanwhile a simplex vertex and an IPM +
  crossover vertex at η = 0 are being computed (a true vertex has exact rational coordinates and
  lies in A_T).

### Cluster sync (2026-12-05, morning)

- **`74_hb_qlocal_9_10`: Q-local HB holds in every 8×8 box** (all 378 cubes UNSAT): with the
  period-2 rule imposed only at the cells of Q, 2(#S − #D)(Q) ≤ |∂Q| for every Q inside an 8×8
  square (previously 7×7). 9×9: 0 of 246 cubes so far.
- **`84_strip_cegar_S69_ext2`** (69 classes, extension depth 2, coupled, refinement L = 12):
  0.5054705 → 0.5049074 → 0.5037816 → 0.5020859 (iterations 0–3, verified).
- **`83_strip_cegar_A3_ext1`**: 0.5067121 → 0.5058365 → 0.5054053 (iterations 0–2).
- **`82_strip_cegar_full`**: 0.5161291 → 0.5133691 → 0.5112804 (iterations 0–2).
- **`81_strip_cegar_S69`**: 0.5046428 at iteration 7 (no new iteration).
- **`85_strip_ext_S69_depth`**: the first job (4 h) did not finish building the depth-4 automaton:
  the cluster checkout predates the vectorized and recursive constructions. The question is
  answered locally (depth 4, uncoupled: verified 1/2 + 4.7·10⁻⁸).
- **`12_thin_A3_3x13`**: primal 0.500002 at KKT 9·10⁻⁴ with primal residual 7·10⁻²: not feasible,
  so not a bound (the 69-class value 0.501002 at 3×13 is a lower bound for the A3 value).
  `70_hb_box_9` 166/246 and `72_hb_tori_49_56` 110/144 unchanged; `75_hb_tight_rotor_8` 0/378.

### Cluster sync (2026-12-04, evening)

- **`81_strip_cegar_S69`** (plain refinement, 69 classes, L = 12, partial after 3 h): the local
  plateau at 1/77 is passed. Verified densities by iteration: 0.5084746, 0.5084746, 0.5070423,
  0.5064936, 0.5061196, 0.5056986, 0.5050423, 0.5046428 (iterations 0–7; 1.8·10⁵ edges, 1.5 h for
  the last). Still falling, by 0.0004–0.0007 per iteration. (`runs/strip-cegar-S69/`)
- **`11_thin_A3_3x12`** complete: 3×12 = 0.5012920 (verified bound 0.501292011, PDHG KKT 8·10⁻⁹),
  equal to the 3×11 value; the A3 thin staircase is flat from 3×11 to 3×12. Support: 51 classes,
  nothing outside A3. `12` (3×13): primal 0.49998 at KKT 10⁻³, not converged (verified bound
  0.544 at that point is meaningless).
- **`20_thin_A3g1_3x9_11`**: 3×9 = 0.502501 (A3 value, nothing outside A3), 3×10 = 0.502100 with
  0x09d4e at frequency 6.5·10⁻⁴ (as before; the rows are now saved).
- **`70_hb_box_9`**: 166 of 246 cubes UNSAT, 38 open, none SAT. **`72_hb_tori_49_56`**: 110 of 144
  lattices UNSAT, none SAT (one interrupted).

### Coulomb-gauge field on random ground states (task P.1): bounded, against [OS heur:coulomb]

- `search/coulomb_field.py`: on n × n tori (28 | n) tiled by independent fair choices of the 4×7
  still-life patches X, Y, the charge q = 2(1_S − 1_D) and the Coulomb-gauge field φ_C = ∇u,
  Δu = q (FFT). Eight samples per size, n = 28 … 672 (`search/logs/coulomb_field.log`).
- **max|φ_C| does not grow**: 1.178 at n = 28, 1.182 from n = 168 to 672 (spread between samples
  ≤ 0.001). The random part φ_C(q) − φ_C(q̄) (q̄ the tile average) has standard deviation 0.230 at
  every size and maximum 1.172 → 1.176; its ratio to σ√(2 log n²) falls from 1.39 to 1.00 like
  1/√log n, so it is bounded, not growing like √log n.
- **Why.** The tile difference ρ = (q_X − q_Y)/2 has zero charge, zero dipole and zero quadrupole
  moment, so ψ = ∇Δ⁻¹ρ decays at least like |x|⁻⁴ and is summable. A Rademacher sum
  Σ ε_t ψ(e − t) is then bounded by Σ_t |ψ(e − t)|, and the maximum over edges converges to that
  constant. The heuristic's sketch assumes only dipole decay (|x|⁻², not summable in 2D); the
  √log n growth needs a non-vanishing dipole moment of ρ.
- **Rotor-slot ground states** (14×8 blocks of family (7,4) with independent aSb / S.S slots):
  max|φ_C| = 1.0635–1.0641 from 42×40 to 168×168, bounded too (`search/logs/coulomb_field_slots.log`).
  The slot difference ρ = (−1, 2, −1) along a row has zero charge and dipole but a quadrupole, so
  ψ decays like |x|⁻³, still summable in 2D.
- **What does obstruct linear constructions here is capacity, not growth**: the periodic X and Y
  tilings alone give max|φ_C| = 1.172 > 1, so the Coulomb gauge is not an HB flow even on periodic
  ground states, while the still-life rule (a non-linear local rule) is. The conclusion of
  [OS heur:coulomb] (bounded HB flows must depend non-linearly on q) stands, for this simpler reason.

### (L2) in Lean: generic soundness of regular strip certificates (task 0.3)

- `GolDensity/StripRegular.lean` (standard axioms). `StripRegular.word_bound`: if a potential on
  the product-graph vertices satisfies the LP's edge inequalities on an inductive invariant `R`
  (the reachable vertices, which is what a finite check can verify) and on transitions into
  non-rejecting skeleton states, then every valid column word of every width satisfies
  ∑(χ − η) ≤ P(u') − P(u) + C. `period2_density_of_regular_cert`: with column and row-pair letters
  read off a configuration (`colL`, `pairL`), every configuration whose interior windows are valid
  and whose rows keep the skeleton alive has phase-averaged density eventually
  ≤ 1/2 + (C + η(w + 1))/(2(w + 1)) + ε for every w, via (L1).
- Letter types are abstract (`Λ`, `Γ`, `σ`), so the same theorem serves the full window set
  (validity = the period-2 rule), sectors, and extension skeletons (`alive` = not rejected; that
  the rows of a configuration extend is a separate lemma, still to do).
- Not covered: coupled certificates (the symmetry terms need a separate argument).
- `GolDensity/StripValid.lean`: `ruleValid` (the period-2 rule at the middle of a window of
  column letters, decidable) and `ruleValid_of_period2` (every window of a period-2 configuration
  satisfies it); `period2_density_of_regular_cert_p2` combines them, so a certificate whose
  validity predicate contains `ruleValid` bounds every period-2 oscillator.
- **Bridge to (L3)** (`strips.lean_form`, `strips.check_lean_form`): an uncoupled LP certificate is
  exported in exactly the form of `StripRegular.Cert`/`Edges`: integer φ, ψ (rounded to 2⁻²⁰), η
  from `verify_exact` rounded up, and the vertex potentials h1, h2 recomputed as integer
  shortest-path distances over the whole reachable product, with C read off the terminal edges.
  `check_lean_form` re-enumerates the four conditions (start for all 64 first letters, first, next,
  term on the invariant they generate, dead states exempt) directly from the window set and the
  skeleton, not from the product graph. On A3: trivial η = 1/11 (C 2.18), 2-local 1/31 (C 1.16),
  up+down 1 extension η = 0.014940 uncoupled (C 1.14, 36 069 vertices): all pass.
- `GolDensity/StripExtend.lean`: `alive_of_simulation(_le)`, the abstract "rows extend" lemma. A
  witness automaton reads each row-pair letter with a letter of the added rows; a simulation
  relation between skeleton and witness states, preserved by witness steps, keeps the skeleton
  alive on every word with a witness run. For Life the witness letters are the configuration's
  own rows and the steps are `ruleValid`, so the remaining piece is the finite closure check of
  the simulation (semantic sets of the minimized automaton).
- `GolDensity/StripWitness.lean`: the concrete witness. Tall columns (`tallCol`: d added rows and
  the pair), the check on three consecutive tall columns (`tallValid`: the rule at rows 1…d), and
  `tallValid_of_period2` (a period-2 configuration's own tall columns always pass) with
  `pair_of_tallCol` (their last two rows are the pair letters the skeleton reads).
- `GolDensity/StripCode.lean` ((L3) groundwork): integer letter codes with the bit layout of
  `strips.py` (`colCode`, `pairCode` : Fin 64, Fin 16), code-level `top64`, `bot64`, `chi64` with
  `top64_colCode`, `bot64_colCode`, `chi64_colCode`, and `period2_density_of_code_cert`, the strip
  bound for a certificate over codes, whose edge conditions are statements about finite types.
- Remaining for a Lean certificate: (L3) the finite check of the edge inequalities for a concrete
  rounded certificate (with `ruleValid ⊆ valid` by `decide` over the 2¹⁸ windows), the GoL witness
  automaton with its finite simulation check (for extension skeletons), and coupling.

### Extension skeletons: pruning row pairs that do not extend (task 1.1)

- **Idea.** The inequality of a strip certificate is only needed on transitions that occur in
  plane configurations, whose row pairs always extend by further rows above and below. Whether a
  row pair extends by d rows is a regular property of the row (a subset automaton over the
  column letters) but not a local one. `strips.extension_skeleton(W, d, 'up' | 'down')` is that
  automaton, minimized (`strips.minimize`); its reject state is `strips.DEAD`, and
  `build_product` drops every transition whose top pair does not extend upward or whose bottom
  pair does not extend downward. The skeleton fakes must then be valid bands of height 3 + 2d.
  The potential lives on the states of this automaton (`solve` puts φ on skeleton states), and
  the automaton is not local, so the certificate is not a window certificate. (Corrected
  2026-12-04: earlier lines here said "trivial potential"; no letter-only potential was tested.)
- **Pruning alone vs. memory** (`solve(..., phi_proj=lambda k: 0)`: one potential per letter, tied
  across the extension states; `search/logs/strip_ext_letteronly.log`):

  | window set | extension | letter-only, uncoupled | letter-only, coupled | potential on states, coupled |
  |---|---|---|---|---|
  | 69 classes | up+down 1 | 1/15 | 1/59 | 2/145 |
  | 69 classes | up+down 2 | 1/15 | 2/145 | 0.010941 |
  | A3 | up+down 1 | 1/11 | 1/33 | 0.013424 |

  Without extension the trivial skeleton gives 1/11 uncoupled on both sets (local skeletons on the
  69 classes, uncoupled: 1/59 for m = 2, 3 and 1/69 for m = 4). Pruning alone gains a little:
  1/11 → 1/15 (69 classes, uncoupled), 1/31 → 1/33 (A3, coupled), 1/59 → 2/145 (69 classes,
  coupled, depth 2); nothing on A3 uncoupled. Most of the gain comes from the potential using the
  extension automaton's states as memory.
- **Memory without pruning** (the reject state made an ordinary absorbing state;
  `search/logs/strip_ext_nopruning.log`), 69 classes: depth 1 gives 1/68 uncoupled and 2/145
  coupled, exactly the pruned values; depth 2 gives 1/11 and 1/59, the values without any
  skeleton. So at depth 1 the gain is memory alone, at depth 2 pruning is essential, and the
  combination (0.010941 coupled) beats either part (2/145 for pruning with a letter-only potential).
- **Generation-relaxed extension automata** (`strips.extension_skeleton_gen`): the added row is
  chosen separately for the gen-0 → gen-1 and the gen-1 → gen-0 rule (a window passes if its
  projection to one generation plus the other generation's middle cell is the projection of a
  window of W). Every extendable row pair passes, so pruning stays sound, and the automata are tiny:
  139 states per generation on the full set (exact depth 1: 112 526), 357 on A3. On the 69
  classes, all four (up/down × gen 0/1): 1/62 uncoupled and coupled (exact depth 1: 1/68 and
  2/145; none: 1/11 and 1/59). Products multiply, though: A3 with all four has 3.1·10⁶ edges, and the
  full set with one (up, gen 0) already 1.4·10⁶, where it gives η = 0.0909 uncoupled (PDLP, 82 min):
  no gain over 1/11 (`search/logs/strip_ext_genrelaxed_full.log`).
- **Sector memory on the full window set: no gain.** Memory needs no pruning, so any automaton is a
  sound skeleton for the full set. The A3 depth-1 upward extension automaton (1 065 states, reject
  state absorbing) on all admissible windows: 9.2·10⁵ product edges, η = 1/11 uncoupled, the value
  without a skeleton (`search/logs/strip_full_A3feat.log`). The binding fakes of the full set lie
  outside A3, where this automaton has no information; the full set needs its own features.
- **Soundness check, independent of the LP.** Every row pair of the exact open-strip core extends
  forever, so the certificate must hold on every core transition: on A3 at w = 4 and 5 no core
  state is dead and the inequality holds on all 54 237 and 212 822 core transitions (least slack
  0.027, 0.048).
- **Values** (extension automaton as the only skeleton, verified exactly):

  | window set | extension | uncoupled | coupled |
  |---|---|---|---|
  | A3 | none | 1/11 | 1/31 = 0.516129 |
  | A3 | up 1 | η = 0.019442 (0.509721) | 1/59 (0.508475) |
  | 69 classes | none | | 1/59 (0.508475) |
  | 69 classes | up 1 | 1/59 | 1/59 |
  | 69 classes | up 1 + down 1 | 1/68 (0.507353) | 2/145 (0.506897) |
  | 69 classes | up 2 + down 2 | 1/77 (0.506494) | η = 0.010941 (0.505471) |
  | 69 classes | up 3 + down 3 | η = 0.005587 ≈ 1/179 (0.502793) | **η = 0.003796 (0.501898)** |
  | 69 classes | up 4 + down 4 | **LP optimum η = 0; exact slack of the IPM φ on the 2⁻³⁰ grid η = 471/(80·2³⁰) ≈ 5.5·10⁻⁹** (density ≤ 1/2 + 2.7·10⁻⁹; maximum cycle mean, certified); exact η = 0 pending | (not run) |
  | A3 | up 1 + down 1 | η = 0.014940 (0.507470) | η = 0.013424 (0.506712) |
  | A3 | up 2 + down 2 | PDHG estimate η ≈ 0.012 (not converged; verified only 0.507493 from the loose solve) | |

  On the 69 classes the coupled value falls 1/59, 2/145, 0.01094, 0.00380 for d = 0..3, faster at
  d = 3: extension depth d plays the role of window height 3 + 2d (the thin windows reach 1/2 there
  at height 14). **At depth 4 the LP optimum is η = 0** (uncoupled; 35 407 skeleton states,
  6.3·10⁵ product edges, 2.8 h): the known-answer test is passed in floating point, with band height
  3 + 2·4 = 11, below the thin-window height 14. Verified on the 2⁻³⁰ grid: η = 25/2²⁸, i.e. density
  ≤ 1/2 + 4.7·10⁻⁸ for every configuration in the sector (uncoupled, so without the symmetry
  argument). Rounding an interior-point solution misses the optimal face, so exactly 0 needs a
  rational point of it (grids, then a simplex vertex). An exact rational certificate is being computed
  (`search/strip_exact_zero.py`: rationalized φ, ψ, integer Bellman–Ford at η = 0, the
  `StripRegular.Edges` check); it would be the first regular certificate of density 1/2 for a sector
  at every width. The automata grow with depth (69 classes: 483, 916, 3 057, 14 304 skeleton states
  for up+down d = 0..3; depth 3: 2.6·10⁵ product edges, coupled LP 81 min). Unit `85` asks depth 4. A3 with up+down 1 as the only skeleton (0.506712) already
  beats the coupled 4-local skeleton (0.507538) and is close to the best refinement (1/77 = 0.506494).
- **Refinement on top of extension** (A3, up+down 1, factor automata L = 8): iteration 1 gives
  η = 0.011506, verified density ≤ 0.5057531, iteration 2 ≤ 0.5053932, iteration 3 ≤ 0.5051921, iteration 4 ≤ 0.5047980, iteration 5 ≤ 0.5040798, iteration 6 **≤ 0.5038139**, the best strip bound on A3 so far (plain refinement
  stalled at 1/77 = 0.506494). 44 min per iteration; units `83` (A3, depth 1) and `84` (69 classes,
  depth 2) continue on the cluster.
- **Widened extension automata (for the full window set): too coarse.** Replacing the set of
  possible added columns by the product of its projections (`extension_skeleton_np(..., widen=True)`,
  still sound) shrinks the full depth-1 automaton from 112 526 to 5 125 states, but on A3 it loses
  most of the gain (up+down 1, coupled: 0.510000 against 0.506712 exact), and on the full set even
  the upward automaton alone gives a product of 4.6·10⁶ edges. Extension on the full set needs a
  better over-approximation or the cluster.
- **Refinement on top of depth-3 extension, 69 classes, uncoupled** (L = 12, 6 sequences per
  iteration): 1/179 = 0.5027933 → 0.5023034 → 0.5022322 (η = 1/224) at iterations 1–2 (3.3·10⁵ edges, 42 min each).
- **A3 at depth 2** (46 028 skeleton states, 9.8·10⁶ edges): local CPU PDHG (`method="pdhg"`) reaches
  KKT 3·10⁻⁴ in 3 h with primal ≈ dual ≈ 0.012–0.0128; a looser solve (tolerance 5·10⁻⁴) verifies only
  to η = 0.01499, no better than depth 1, because the remaining violations are charged to η. The
  depth-2 value (probably ≈ 0.012, uncoupled, close to the 69 classes' 1/77 at the same depth)
  needs the tighter solve of unit `86` (GPU).
- **Solver.** Coupled LPs make HiGHS's interior point stall (status unknown) and the crossover from
  there takes more than 45 min; PDLP solves the same LP (A3, up+down 1, 2·10⁵ edges) in 345 s.
  `strips._linprog` falls back to PDLP. Since every value is verified exactly, a stalled solution is
  never unsound, only possibly weaker.

  For comparison, the m-local skeletons reach 5/171 (uncoupled, m = 3) and 3/199 (coupled, m = 4)
  on A3; the extension automaton of depth 1 alone beats the uncoupled 3-local value.
  Minimal automata: A3 depth 1: 1 065 states, depth 2: 5 359; full depth 1: 112 526 (too large for
  the product; a coarser over-approximation is needed there).

### Exact open strips (tasks 0.1, 1.2): λ(w) = 1 by direct computation; the potential is a queue

- **Solver** (`csrc/open_strip_sparse.c`; dense reference `csrc/open_strip.c`). States are row
  pairs on the columns 0..w+1, generated letter by letter while the column-letter automaton
  still extends both below and above. Trimming to the core, then integer Bellman–Ford at a
  rational guess a/b (convergence proves λ ≤ a/b), then a cycle of tight edges (proves λ ≥ a/b).
  Window tables from `search/open_strip.py wl`. Sparse and dense versions give identical potentials
  at w = 5, 6; the sparse one is ~360× faster on the sector.
- **Values** (exact, integer arithmetic):

  | w | full: core | full: λ | A3: core | A3: λ |
  |---|---|---|---|---|
  | 1 | 2 885 | 1 | | |
  | 2 | 30 965 | 2/3 | | |
  | 3 | 289 782 | 1 | 4 652 | 1 |
  | 4 | 2 474 538 | 1 | 11 466 | 1 |
  | 5 | 19 598 265 | 1 | 31 251 | 1 |
  | 6 | 145 059 395 | **1** | 93 699 | 1 |
  | 7 | | | 302 423 | 1 |
  | 8 | | | 1 035 022 | 1 |
  | 9 | | | 3 660 951 | 1 |
  | 10 | | | 13 186 729 | 1 |
  | 11 | | | 47 969 014 | 1 |
  | 12 | | | 175 186 377 | 1 |

  w = 1, 2 reproduce [OS tab:lambda]; w = 3–5 were known there only from HB in strips plus SAT, and
  w = 6 is new (full: 3.2 h, 2.7 GB, eight Bellman–Ford sweeps).
  The tight cycles are a stator row (length 1, odd w) or a period-4 row cycle (even w). The
  potentials have spread exactly w (even) or w − 1 (odd). (`search/logs/open_strip_{A3,full}.log`)
- **The 69-class sector** (the known-answer test of task 1.1): λ = 1 at every odd w ≤ 11 (a
  stator row), and λ(2) = 2/5, λ(4) = 3/5, λ(6) = 12/19, λ(8) = 3/5, λ(10) = 1/2 (exact, by a
  rational bisection of the Bellman–Ford guess with a confirming tight cycle). The core grows by a
  factor ≈ 1.5 per width (200 272 row pairs at w = 12). So η = 0 with C = 1 is the right target
  there.
- **Myhill–Nerode** (`search/open_strip.py mn`, A3): for each cut j, the number of classes of
  prefixes u_0..u_{j−1} by residual function y ↦ P(xy) up to a constant.

  | cut j | w = 4 | 5 | 6 | 7 | 8 |
  |---|---|---|---|---|---|
  | 3 | 704 | 741 | 751 | 751 | 753 |
  | 4 | 1 034 | 1 403 | 1 596 | 1 666 | 1 701 |
  | largest | 1 034 | 1 497 | 2 560 | 4 157 | 8 250 |

  At a fixed distance from the edge the count converges as w grows; the middle count roughly
  doubles per width. The plain residual domains (the core language alone) grow more slowly
  (978 → 4 834), so most of the growth is in the weights. Read as [OS sec:certs] suggests: a
  warning against the canonical potential being finite-state, not against every certificate.
- **Calibration on the 69 classes: the diagnostic does not discriminate.** The same counts on the
  69-class sector: fixed cuts converge (cut 3: 409, 436, 438, 440, 440 for w = 5, 7, 9, 11, 12), the
  middle count grows by ≈ 1.3 per width (767, 1 729, 3 215, 6 351, 8 398). But that sector *has* a
  finite-state certificate of η = 0: its thin window reaches 1/2 at 3×14 (unit `13`), and an m-local
  skeleton is the thin window of height m + 1 rotated, so a 13-local skeleton certifies it. Growth
  of the canonical potential's Myhill–Nerode count is therefore no evidence against [OS conj:FS];
  task 1.2 is closed with this negative calibration.
- **Why: the exact potential is a queue of row excesses.** P ≥ max(0, χ(row i−1) − 1) on every
  core state, with equality up to 0–1 when the upper row is strongly positive; 62% of states have
  P = 0 (w = 8). A forward longest-path potential is P(u') = max over pasts of the Lindley
  recursion P' = max(0, P + χ − 1). A deterministic additive potential cannot express max(0, ·)
  of a sum without a counter, which explains the growth above.
- **A sound certificate class with resets, tested: no gain.** P = max(0, A) with A regular is a
  certificate if (1 − μ)A(u') ≥ A(u) + E and (1 − ν)A(u') ≥ E on every transition
  (E = Σ(χ − η) − C; proof by cases on the signs of A(u) and E, coupling terms included in E).
  Both families are linear for fixed μ, ν (`strips.solve(..., lindley=(mu, nu))`). On A3, μ > 0
  only hurts: uncoupled m = 2 goes 1/31 → 0.0601 (μ = 0.1) → 0.143 (μ = 0.5); coupled m = 0 stays
  at 1/31. A single convex multiplier is too weak to express the reset.

## 2026-12-03

### Rotor-free HB (task 0.5) and the 69-class sector (later on 2026-12-03)

- **Rotors as free sources** (`search/hb_rotor_source.py`). For a rotor-free Q it suffices to have a
  flow meeting the HB node conditions at non-rotor cells only. Repairing the still-life rule's
  shortfall with paths that may end at rotors or surplus cells:
  - all 437 density-1/2 configurations need K ≤ 1;
  - all 4 655 period-2 orbits on tori ≤ 20 cells need K ≤ 1 (1 657 need no repair, 2 998 need
    K = 1). The earlier bound without rotor sources was K ≤ 2 on ground states and 3 on
    adversarial tori.
  - Pushing greedily to adjacent rotors alone fails in 87 715 of 109 592 orbits that have a
    shortfall: edge capacity runs out, and surplus neighbours are needed.
- **A 3×4 local correction ψ fits the data** (`search/hb_rotorfree_rule.py`). The LP is feasible on
  all 136 819 orbits of tori ≤ 30 cells: 2 813 of 19 671 windows carry flow, with values ±½ and ±1.
- **Universality fails at this window size so far** (`csrc/rotorfree_check.c`). The check
  enumerates every locally consistent 21-cell plus: the rule holds at the five fully visible
  cells, and the other cells are admissible.
  - There are 3.63·10⁸ such pluses and 3.09·10⁸ non-rotor centres.
  - With ψ = 0, 7.46·10⁷ violate the node condition; with the data-fitted ψ, still 6.85·10⁷.
  - Small random samples of these constraints are LP-feasible (6 122 constraints), but the LP does
    not finish at 61k or 612k constraints.
  - Next: a refinement loop over the violations (cluster scale), or a larger consistency region,
    since most of these pluses are probably not realizable.
- **69-class sector** (the support of the 3×10 optimum, where the thin LP reaches 1/2 at height
  14), coupled:
  - local skeletons give 1/59 (m = 0, 2, 3) and 2/145 (m = 4);
  - the refinement loop (L = 12) gives 1/59 → 1/59 → 1/71 → 1/77 = 0.506494 at 58k edges, slightly
    better than local memory per edge. LP times now exceed 10 min per iteration on the laptop.

### Programme I started: strip certificates in code and in Lean

- **Product-graph LP** (`src/gol_density/strips.py`, `search/strip_cert.py`, tests in
  `tests/test_strips.py`). Interior windows are drawn from a window set W: the admissible codes,
  or A3 for the sector. Edges are window codes times pairs of skeleton states. The LP has a per-cell
  slack η, so each skeleton certifies density ≤ 1/2 + η/2.
  - m-local skeletons reproduce the window staircase. Uncoupled, A3 gives 1/11 (m = 0, 1), 16/31
    (m = 2) and 88/171 (m = 3). Coupled, it gives 1/31, 1/31, 21/41 = 3×4 and 0.507538 = 3×5.
  - So an m-local strip certificate is the thin window of height m + 1, rotated.
  - Log: `search/logs/strip_cert_local_A3.log`.
- **Coupling is sound for strip certificates.** Average a maximizing invariant measure over the 16
  symmetries. Terms g(w) − g(Tw) then have zero expectation, and the strip bound needs only
  expectations. This removes the caveat noted in the roadmap.
- **Skeleton fakes** decode into horizontally periodic 3-row bands. Each band is genuine (all its
  windows are in W). Their top and bottom row pairs balance only in aggregate.
- **Refinement** (A3 sector, coupled, L = 8, four sequences per step). Each step adds the band row
  sequences whose factor automaton best separates tops from bottoms.
  - η by iteration: 1/31 → 0.0267 → 0.0199 → 0.01496 → 0.01432.
  - Density bounds: 0.5161 → 0.5134 → 0.5100 → 0.50748 → 0.50716.
  - At 54k product edges this is slightly better per edge than local memory (0.507538 at 46k), but
    far from the thin 3×11 value. The newer bands have periods 14–19, beyond L = 8.
  - Log: `search/logs/strip_cert_cegar_A3_L8.log`. All values are floating LP optima; exact
    verification is not yet done.
- **[OS prop:size] is vacuous for Life.** A stator line of length n has q = 2n and |∂Q| = 2n + 2.
  So q(Q) ≤ ε|Q| + β|∂Q| forces 1 − β ≤ ε/2, and the size bound 16(1−β)²/ε² is at most 4 cells.
  The bulk LP with the potentials capped at β gives exactly η = 1 − β (full problem, m = 2).
  Task 0.6 is closed.
- **Lean (L1)**, in `GolDensity/StripBound.lean` (standard axioms only):
  - `period2_density_of_strip_potential`: strip potentials of level C at width w give density
    ≤ 1/2 + C/(2w).
  - `period2_density_of_uniform_strip_potentials`: a level independent of w gives density ≤ 1/2.
- **Discrepancy ratio** (`search/discrepancy_ratio.py`, task P.2): ρ = max over finite Q of
  q(Q)/|∂Q|, computed exactly by Dinkelbach iteration plus min-cut.
  - Random aSb / S.S slot configurations: ρ = 4/5 at every size from 14×8 to 56×56. The maximizer is
    a union of 8-cell sets.
  - Random X/Y still-life tilings: ρ = L/(L+1), always from a cut-off stator column.
  - No growth from random charge, so no warning against HB.
- **0x09d4e by SAT with the local density-1/2 encoding** (`search/torus_sat_orient.py`). The
  controls are not passing:
  - the 8×14 witness with "a window outside base": over 40 min;
  - the (7,4) witness with its exact window fixed: unsolved after 7 CPU-min on the 4×44 torus
    (shear 7), and over 20 min on the equivalent 1×176 torus (shear 76).

### New roadmap: open strips and finite-state certificates

The roadmap of 2026-11-14 to 2026-12-03 is archived (`docs/archive/`). The new `ROADMAP.md`
follows the guidance note `paper/period2_open_strips/` (written against `f1955a4`). Its main
points:
- open strips are exact: density ≤ 1/2 + λ(w)/(2w) for every w, and the conjecture ⇔ λ(w) = o(w);
- potentials computed by a finite automaton from the strip edge are certificates for all widths
  at once, decided by one finite LP;
- local automata are window certificates, so the automaton needs memory, and is found by
  refinement from the LP duals.

Supporting programmes: local absorption for rotor-free sets (no density content), the rotor core
(S8), exchange and size lemmas for pruning, and the finiteness of A∞ (0x09d4e).

Two additions of ours are in the roadmap:
- **A per-cell slack η** makes every skeleton yield a rigorous bound of 1/2 + η/2.
- **A local SAT encoding of density 1/2 on tori.** A saturated orientation, with in-degree exactly
  1, 2, 3 at S, R, D, forces #S = #D. It replaces the global count that defeated torus SAT.

One caveat: the strip LP has no 90° coupling.

### Re-evaluation, and the structure of tight sets near rotors

- **Roadmap re-evaluated** ("Re-evaluation 2026-12-03" in `ROADMAP.md`). Track A has met the
  closure half of its decision point. Its other half (A3 at 3×14) needs a streaming certificate
  tool, because the sector has about 3·10¹⁰ words and the Bellman–Ford extension of the 69-class
  certificate lacks vertical potentials on unseen keys. The exact closure loop is at its scale
  limit: the coprime families with |a| + |b| = 12 are (11,1) and (7,5), both done, and 13 or
  vertical period 11 cost about 16× more. HB falsification is saturated at feasible sizes, so the
  work moves to structure, write-up and proof.
- **Ground states harvested from the closure runs** (`search/closure_ground_states.py`,
  `logs/closure_ground_states_*.log`). The stored critical graphs of eight families ((5,2), the
  five with |a| + |b| = 11, (7,5), (11,1)) give 657 periodic density-1/2 configurations. Every one
  was checked by simulation, has density exactly 1/2 and a perfect HB flow. Two findings:
  - **No finite tight set contains a rotor.** The finite tight sets are stator sets, such as
    concentric rings. Rotors occur in tight sets only inside wrapping bands, two stator lines with
    rotor rows between them (13 configurations).
  - **Rotors carry no entropy along these directions, except in (7,4).** Every component of
    growth rate > 1 is rotor-free, except two mirror components of (7,4) (144 states, growth
    1.0251). Removing their rotor states leaves no cycle, so every walk there has rotors at bounded
    gaps. Together with vertical period 5, this is the second direction with 1D rotor freedom.
  ARPACK's `eigs` gave inconsistent spectral radii on the same 440-state graph. The growth rates
  now come from power iteration on M + I with Collatz–Wielandt bounds (to 10⁻⁷).
- **Tight sets can touch the rotor zone** (`NEARROT=d` in `hb_violator_sat.py`). With Q rotor-free
  and a rotor within Chebyshev distance 1, GAP=0 is SAT already in a 4×4 box. The solution is the
  4×4 stator ring (excess 12, boundary 24) with a rotor diagonally next to a corner, and it
  persists with Life on 2 and 3 cells of margin. So only rotor cells carry slack (S8), not their
  neighbourhood.
- **Slack does not grow with rotor content.** A piece of length ℓ of a wrapping tight band with
  rotors has slack 4 (its two ends) and about ℓ rotors. A rotor lemma can only say "slack ≥ 2".
- **Oscillators with rotors carry entropy log 2/28** (`search/entropy_family_rotor.py`,
  `search/entropy_rotor_slots.py`, logs alongside). All 26 pairs of cycles through a common state
  in the (7,4) rotor components tile freely in 2D (all 16 arrangements, direct simulation). The
  14×8 block of a 56-cycle has two slot rows, made of units "xyzS" whose slot reads aSb or S.S
  (#S − #D = 1 either way). Every slot can be filled independently. The rule at a cell meets at
  most two adjacent slots of one row, and the four 14×16 tori with patterns 1100 / 0110 in the two
  slot rows show every adjacent pair in all four states. As a control, 40 random patterns on
  126×88 also pass. So there are 2^(n²/28) density-1/2 oscillators on the n×n torus (56 | n), each
  with rotors on 3/7 to 1/2 of its cells. **This refutes the rigidity suggestion (S7) made earlier
  today.** The negative searches were too small (tiles ≤ 42) or too strict (flips with rotors in
  both fillings) to find it.
  As a stress test, 12 random slot configurations on 56×56 tori all have a perfect HB flow and
  no proper tight set of positive excess. HB holds strictly on random members of a 2D family of
  oscillators with rotors.
- Papers: the HB paper's evidence list now covers tori to 48 cells, PD for n ≤ 10 and the
  harvested ground states. In the companion note, q:rough(a) now answers the rotor question
  positively, with the block Z displayed.

### Cluster results, and a runner bug

- **Patch dominance at n = 10** (`results/excess-10`). No period-2 10×10 patch with Life on the
  box and one ring carries excess #S − #D ≥ 21. Still lifes reach 20, so M_P2(10) = M_SL(10) = 20.
  The run took 34 cubes and 353 splits over eight 4 h jobs on 48 CPUs. With this, PD holds for
  every n ≤ 10 at margin 1, and for n ≤ 8 at margin 2.
- **Family (11,1): no new classes** (`results/closure-fam-11-1`; 2 h at 600 GB, resumed from the
  pass-1 checkpoint of the OOM-killed job). Density ≤ 1/2, core 651 283 181 states, 152 codes on
  density-1/2 cycles, all in A3. Families (7,5) and (11,1) and vertical period 10 are now all
  clean. That is the closure half of the roadmap's first decision point.
- **One extra window at 3×10 (A3g1), converged:** 0.502100161 (bound 0.502100167), above the A3
  value 0.502022. Class 0x09d4e carries frequency 6.5·10⁻⁴. 3×9 is again the A3 value 0.502501137
  and uses nothing outside A3. These numbers are from the job logs only, because no result.json
  was ever written. Every job was killed while enumerating the 3×11 LP, and result.json was written
  only when a unit finished, so each job started over at 3×9. Fixed in `9c7fc06`: result.json is
  written after each height, an uncached LP is built only while half the job is left, and a
  thin-lp result is complete only with a row for every height (`hpc/README.md`).
- **3×12 (A3) resumes correctly.** Since the resume fix of 2026-12-01 each job continues the
  iteration count (12 736 → 50 944 over four jobs). KKT is about 10⁻⁵, value 0.5012935, bound
  0.5012986. The earlier logs restart the count at 0 every job; those were old-format checkpoints,
  warm-started without the step size.
- **No tight set containing a rotor fits in a 7×7 box** (`GAP=0 ROTOR=1 MARGIN=1`,
  `logs/hb_tight_rotor.log`). In every period-2 configuration, every Q inside a 7×7 square that
  contains a rotor has slack ≥ 2. GAP=0 disables the pruning, so this needs no assumption. The run
  took 791 leaves and 227 splits: 33 h on 3 workers, then 2 h on 10. To change the worker count,
  the open leaves (52 unsplit top-level cubes) were read from the live process with lldb and the
  run resumed from them. `cube_solve.py split` now takes `RESUME=`/`SAVE=` files, so this is not
  needed again.

## 2026-12-02

- **Max-entropy multipliers in boxes** (roadmap row 13, the open part; `search/hb_maxent_box.py`,
  `logs/hb_maxent_box.log`). n × n boxes (n = 32, 64, 96) of each ground-state cap class, with
  constraints indeg ≤ cap and λ ≥ 0. For the ten unfrozen classes:
  - the slack stays in a boundary layer of fixed width (deepest slack cell at depth 8–39);
  - in the interior, the multipliers equal the torus multipliers plus a constant (to ≤ 10⁻³ at
    n = 96), with their minimum at 0, so the interior cells with λ = 0 are tight;
  - re-solving with a ±0.1 interior dipole gives a response decaying like r⁻¹, with no screening.

  A first version linearized with those cells grounded and showed spurious exponential decay; it
  is corrected. For the four frozen classes, the slack fills the box, max λ ~ log n, and
  min θ ~ n⁻². Note: rem:maxentresponse extended. Row 13 closed.
- **q:point, exact searches for straight annuli** (`search/hb_flux_point_vper.py`,
  `search/hb_flux_point_sat.py`).
  - At vertical periods 4–7, a tight band of full rows is a cycle of mean weight 1 in the critical
    graph, which is the HB maximum. That mean is attained only by horizontal stripes (w = 4, 6), by
    2–5 simple cycles (w = 5) and by 2–9 (w = 7; `logs/hb_flux_point_vper_w7.log`). All have Fv
    frozen and Fh free.
  - SAT for #S = #D with crossing tight bands of full columns and full rows: none on any torus up
    to 54 cells (the run to 100 stopped at its 4 h limit during N = 55). The control (column band only) is SAT, e.g. 6×8 with Fh
    frozen.
  - A point would need a finite tight rectangle at the crossing (uncrossing) and an anti-tight
    complementary rectangle (2(#D − #S) = |∂|).
- **Lean: tight sets form a lattice** (`GolDensity/TightLattice.lean`). `tight_iff`: tight ⇔ no
  inward edge and saturated, in any valid orientation. `tight_union` and `tight_inter` follow.
  Standard axioms.
- **Long serial SAT runs replaced** by `cube_solve.py split` (killable workers, splitting).
  Affected runs: the tight-set-with-rotor 7×7 box (3.5 days serial without an answer) and the
  Q-local rectangles 3×24, 4×16, 5×12 (3 days on 3×24).
- **Q-local HB holds in every strip of width ≤ 4, for every length** (`csrc/hb_qstrip.c`,
  `logs/hb_qstrip.log`). This is exact, by transfer matrix; the Life rule is imposed only at the
  cells of Q. A state is a pair of rows, and the earlier row is kept only on the columns next to Q
  cells of the later one (cells outside Q are free). Bellman–Ford finds no walk from empty Q back to
  empty Q with positive weight. w = 3 takes 7 s and 7 passes (2.8·10⁶ states reached), where the
  3×24 split run was diverging after 3.5 h; it was stopped. Checks: the control with doubled charge
  (a = 2) fails at once, and bounded-length values match brute force for w = 1, 2 and a = 1, 2, 3
  (`search/hb_qstrip_check.py`). w = 4: 8.8·10⁷ states, 10 passes, 35 min; this supersedes the
  4×16 rectangle too.
  With `ROTOR=1` a flag in the state records whether Q contains a rotor. In strips of width ≤ 4,
  **every Q containing a rotor has slack ≥ 2**, at every length (w = 3: 16 s; cross-checked against
  brute force). Since Q-local is the stronger statement, no tight set containing a rotor fits in a
  strip of width 4 in any real configuration either (w = 4: 12 passes).
  Q-local HB at w = 5 is out of reach locally. There are 2.6·10⁹ states, even when only the cells
  some Q cell's check uses are stored, and the validity step costs about 10¹³ operations per pass.
  Plain HB in strips was already exact at width 5 (`hb_strip2`: Life only on the strip implies every
  configuration), so the new part is the Q-local form and the rotor slack.
- **PDHG default**: averaging stays the default, since it is faster at 3×9 (entry of 2026-12-01). The Halpern
  solver is available as `pdhg_algorithm: "halpern"`.
- **Rotor tiles**: the freely tiling pair with a rotor in each tile is UNSAT through 6×7 (area 42).
  The three-tile variants (`search/entropy_tiles_rotor.py`) are UNSAT too: a rotor tile Z on the
  sublattice (2i, 2j) with X/Y free elsewhere, through area 42
  (`logs/entropy_tiles_rotor3.log`); rows of Z alternating with rows of free X/Y, through area 27
  (`logs/entropy_tiles_rotor_band.log`). All three runs stopped at their time limits.
  Isolated local flips (`search/entropy_flip.py`: a P×Q background, a (P−2)×(Q−2) window with two
  fillings, rotors in both; a cheaper special case of the tile search) are UNSAT through area 47
  (`logs/entropy_flip_rotor.log`); the encoding accepts the known still-life flip on 8×14.
- **Rotors are not rigid along one direction** (`search/p2_critical_rotors.py`,
  `logs/p2_critical_rotors.log`). In the density-1/2 critical graph at vertical period 5, one
  strongly connected component (140 states, 160 edges) has a rotor in every column and growth rate
  1.1225. Four others (55 states, 70 edges, growth 1.3195) have rotors in 45 of their 55 columns,
  and every cycle in them uses both kinds of column. So at vertical period 5, the density-1/2
  configurations with rotors at positive density have positive entropy per column. Checked by
  simulation: random sequences of two cycles through a common state are period-2 oscillators of
  density exactly 1/2, with 28–47 % rotor cells. At w = 4, 6 and 7, every rotor component is a single
  cycle (w = 7 from the cached critical graph, 580 states). This is one-dimensional freedom only: no pair of such words tiles freely in 2D (all 2 299
  pairs at w = 5 fail), so the 2D question (η > 0 with rotors) is still open. Nor do the words
  stack across buffer rows. Tiles of height 5 + h were tried: three core rows of the word fixed, the
  band's edge rows and h extra rows free per tile. All 120 pairs with L ≤ 20 are UNSAT for h ≤ 3,
  and so are fixed bands with a shared wall of 1–4 rows (`search/entropy_rotor_walls.py`).

## 2026-12-01

### Second cluster round: first results, and two runner fixes

Synced and ingested (`results/`; units in `hpc/units/`, details in `hpc/README.md`):
- **No HB violator on any of the 126 twisted tori R×C+s (R, C ≥ 3) with 41–48 cells** (`71`,
  53 min). With the local sweep, every lattice with 31–48 cells is clean. 49–56 is running (`72`:
  60 of 144 so far).
- **Closure at the next scale finds nothing new.** Family (7,5): density ≤ 1/2, 256 codes on
  density-1/2 cycles, no new classes. Vertical period 10: density ≤ 1/2, 659 codes, no new
  classes. The control (the five families with |a| + |b| = 11, rerun from scratch) reproduces the
  local results. (11,1) is a third done; the third job was OOM-killed at 180 GB, and it is
  resubmitted at 600 GB. This is half of the first decision point of the roadmap.
- **Q2 with two extra windows** (A3g2): 3×8 = 0.503587 and 3×9 = 0.502501, the A3 values. The
  extra windows carry no mass. With one extra window (A3g1, running), 3×9 is the A3 value too.
  At 3×10 one class outside A3 (0x09d4e) carries 6·10⁻⁴ in an unconverged iterate.
- **PDHG at 3×12** (benchmark): 1.04 s/iteration on one H200 (36 GiB), 0.34 on four.

Fixes:
- **Units `73` (excess 10) and `74` (Q-local 8–10) made no progress in four jobs each.** No cube
  finished within 4 h, and the runner only checked the deadline between cubes. `cube_solve.conquer`
  runs cubes in killable worker processes. It splits a cube that exceeds its budget into 2^k
  children (next cell in a spiral from the centre: both generations and Q), and keeps the open
  leaves across jobs. Tested on hb-box 7 under 25-second jobs: UNSAT after 20 jobs and 531 splits.
- **PDHG resumes** restarted the iteration count and step size, and stored a normalized float32
  dual. Fixed: a resumed 3×8 run tracks the uninterrupted one. The KKT swings on 3×12 occur
  without resumes too. They are plateau escapes, not a resume bug.

Local: bounded repair on the three orbits of the two largest ground-state kinds (> 800 cells):
K = 2 (`search/logs/hb_repair_big.log`).

### Height-function note: questions settled (2026-12-01, later)

- **q:finitetight answered: yes.** At density 1/2, Q is tight iff no edge enters it, so the
  smallest tight set containing x is the set of its ancestors in any saturated orientation. None
  of the 437 ground states has a finite one. A random critical-graph torus (5×160, #S = #D = 400,
  Life checked) contains a tight 2×2 stator block (`search/hb_finite_tight.py`,
  `logs/finite_tight_5x160.npz`).
- **Max-entropy multipliers respond at long range** (row 13): the response is the Green's function
  of the θ(1−θ) Laplacian, σ_eff > 0 for the 10 unfrozen classes, dipole decay r⁻²
  (`search/hb_maxent.py`).
- **Bands to w = 10** (row 16): the closure potentials have max w, so band spread ≤ 2w.
- **Strips**: λ(2) = 2/3 exactly, λ(1) = 1 (`search/strip_lambda.py`).
- **Lean**: the gadget table of the dimer encoding (row 17) and Lemma B.3 (row 11).
- **PDHG**: reflected Halpern PDHG added (`pdhg.solve_operator_halpern`). At 3×8 it reaches KKT
  1e-8 in 7 232 iterations, against 8 832 for the averaging scheme (1.2×). At 3×9 (through the
  unit path) it is slower: 23 360 iterations against 15 360, both converging to 0.5025011
  (exact 1105/2199). Averaging stays the default; `pdhg_algorithm: "halpern"` selects the other.
- **q:rough(a) answered: positive entropy.** Two 4×7 density-1/2 still-life patches tile freely
  (SAT on the 16 arrangements of a 2×2 block of tiles; 300 random arrangements simulated), so the
  density-1/2 period-2 configurations have entropy ≥ log 2/28 (`search/entropy_tiles.py`,
  `search/verify_tiles.py`).
- **Tiles with rotors**: no pair of freely tiling density-1/2 patches with a rotor in each tile
  up to area 40 (`ROTORS=1 search/entropy_tiles.py`, through 5×8; still lifes tile at 4×7).

## 2026-11-25

### First cluster round (ARC, H200 nodes; jobs of 2026-11-15 to 11-19)

Results are under `results/<unit id>/` (`gol-density unit list`); certificates above 5 MB stay in
`runs/` and are listed in each `LARGE_ARTIFACTS.json`.

| unit | outcome |
|---|---|
| `selftest` | ok: HiGHS, PDHG on the CPU, on each of 4 H200s and split over all 4, C tools |
| `thin-A3-3x10-11` | 3×10: 0.502022372 (bound 0.502022545); **3×11: 0.501291993 (bound 0.501291994)**; 1 GPU, 27 min and 2.7 h |
| `thin-A3support-3x13-15` | the 69 classes of the known fake: 3×13 0.501002004; **3×14 1/2 (bound 0.500000033)**; 3×15 1/2 (bound 0.500000091) |
| `exact-A3-3x7-8` | float values 0.5036764706, 0.5035868006; the exact vertex failed (see below) |
| `thin-A3-3x12` | time limit (24 h, 2 GPUs) after 1.4 h of enumeration (1.29·10⁹ words, 2.0·10⁸ orbit rows); no output |
| `thin-A3-3x13` | time limit (72 h, 4 GPUs) after 7.9 h of enumeration (6.21·10⁹ words, 9.6·10⁸ orbit rows); no output |
| `closure-fam-11-1`, `closure-fam-7-5` | crashed after 5 s (thread bug) |
| `closure-vper-10` | crashed after 3 Bellman–Ford passes, 2.2 h (thread bug); 6.09·10¹¹ words, 8.9·10⁸ key classes |

**Q1, what the numbers say.**
- The A3 value at 3×11 is 0.501292 to nine digits: the lower bound from the class-restricted run
  of 2026-11-09 was the optimum. The support at 3×10 (65 classes) and at 3×11 (51 classes) lies
  inside the 69-class set of that fake, so up to 3×11 the full A3 sector has no other fake.
- **3×12 is settled without the failed run**: LP values do not increase with the height, so the
  verified 3×11 bound 0.5012920 bounds 3×12, and the restricted run gives ≥ 0.501292 at 3×12.
- 3×13 lies in [0.501002, 0.501292]. The known fake dies at 3×14; whether the A3 sector also
  reaches 1/2 there is the open question (unit `12`).

**Exact values, A3 sector.** The vertex refinement multiplied the residual by 2^9 per round on
the cluster: a fixed 40-bit step needs cond(B) < 2^12, and the A3 bases have about 2^21. With an
adaptive step (set from the measured gain, larger when the residual sits at the rounding floor)
the same route works locally:
- **3×7: exactly 137/272**, rational certificate verified on all 541 230 words (25 s);
- **3×8: exactly 351/697**, verified on all 2 514 455 words (7.5 min; 2 000 bits of refinement,
  205-digit common denominator; `results/exact-A3-3x8-local/`).

**What went wrong, and the fixes** (commit 66436dc).
- The C closure tools kept per-thread arrays of size 64 and the units asked for 96 threads. Now
  256, clamped; same results at 2, 96 and 1 000 threads (test), and vertical period 8 with 96
  threads reproduces the 31 classes of A1.
- `gol-density unit ingest` refused every run: the manifest checksummed `slurm-<job>.out`, which
  the job script appends to after the unit finishes. SLURM logs are no longer checksummed.
- The PDHG solver logged nothing, saved nothing and ignored the job's end. Measured on one H200:
  4.2–4.7 ns per orbit row per iteration and 45 000–50 000 iterations at tol 1e-8, so one GPU
  should have finished 3×12 in about 14 h; 2 GPUs did not in 22.6 h, and 4 GPUs did not finish
  3×13 in 64 h. The row-sharded operator copies the whole column vector between devices twice
  per iteration (2.2 GB at 3×13) and runs the shards one after another, which probably explains
  it. Now: progress lines, hourly checkpoints, a stop 30 min before the deadline with the
  verified bound of the current iterate, resume on resubmission, and a benchmark unit
  (`01_pdhg_bench_3x12`) to measure the multi-GPU scaling before rerunning 3×13.
- A slow test had the A3 value 137/272 recorded as the A2 value at 3×7 (A2: 0.5036668).

**Q3 not answered yet**: all three closure units have to be rerun. Vertical period 10 needs
about 2 000 s per pass over the words on 96 threads; vertical period 9 needed 7 passes, so
expect 4–5 h.

### H1 in every family with |a| + |b| ≤ 9, and in (7,3)

Locally (C core, then the labelled graph of `hall.family_hall_test`;
`results/local/hall_families_r9_10.log`):

| family | core states | labelled states | labelled edges | largest lead | time, peak memory |
|---|---|---|---|---|---|
| (5,4) | 299 849 | 28 873 931 | 46 195 507 | 2 | 2 min, 9.8 GB |
| (7,2) | 645 828 | 61 660 663 | 97 528 679 | 2 | 4 min, 22.7 GB |
| (8,1) | 2 743 299 | 224 381 475 | 345 413 495 | 3 | 16 min, 20.8 GB |
| (7,3) | 2 041 144 | 340 864 555 | 545 084 677 | 3 | 28 min, 32.4 GB |

No Hall violator in any of them, so H1 holds in every family with |a| + |b| ≤ 9 and in (7,3).
The largest lead (stators of U minus their dead neighbours over a prefix of the word) reaches 3
for the first time; it was ≤ 2 up to |a| + |b| = 8. Memory is 8–16 KB per core state, so (9,1)
and the families with |a| + |b| = 11 need a bigmem node (unit `60`, new kind `hall-family`) and
(10,1) about 2 TB (unit `61`).

### H1 in C, and every family with |a| + |b| = 10, 11 (later the same day)

`csrc/hall_fam` runs the test of `hall.family_hall_test` on the implicit labelled graph: the
labels of a core state are numbered by its stator mask, so a labelled state is an offset plus an
index, the potentials are one byte each, and the labelled edges of a core edge are enumerated by a
counter (source index: its low bits; target index: the counter without its lowest bit when cell 0
is a stator). Identical to the Python test on every family up to (7,1) for the king adjacency,
and on the orth/diag controls up to the size of the potentials after divergence (tests); at
(8,1) and (7,3) it reproduces the counts above in 8 s and 10 s instead of 16 and 28 min, with
0.3–0.4 GB instead of 21–32 GB. The cores of all families with |a| + |b| ≤ 11 were already in
`search/logs/` from the closure runs of November. Results (6 threads,
`results/local/hall_families_r10_11_c.log`):

| family | core states | labelled states | labelled edges | passes | largest lead | time, memory |
|---|---|---|---|---|---|---|
| (9,1) | 16 472 414 | 2 065 604 083 | 3 158 968 621 | 117 | **4** | 89 s, 2.4 GB |
| (6,5) | 5 869 469 | 1 543 062 349 | 2 449 429 059 | 61 | 2 | 40 s, 1.6 GB |
| (7,4) | 7 649 034 | 2 068 323 471 | 3 271 796 329 | 95 | 3 | 67 s, 2.3 GB |
| (8,3) | 15 148 588 | 3 846 788 171 | 6 103 882 259 | 94 | **4** | 124 s, 4.0 GB |
| (9,2) | 33 780 192 | 7 617 277 301 | 11 829 213 907 | 101 | **4** | 303 s, 8.1 GB |
| (10,1) | 100 378 987 | 20 766 030 381 | | stopped after about 560 passes without converging (see below) | | 23 GB |

No Hall violator in (9,1) and in the four families with |a| + |b| = 11 that have finished, so H1
holds in every family with |a| + |b| ≤ 10. The largest lead keeps growing slowly (2 up to
|a| + |b| = 8, 3 at 9, 4 at 10–11). (10,1) was stopped after about 560 passes (72 min) once H1 had fallen
(next entry): a family test can then only say that one family is too symmetric for a violator.
It had not converged where the others needed 61–117 passes, so (10,1) may well contain one. The
H1 units `60`, `61` are withdrawn.

### H1 is false: a Hall violator on the 20×20 torus

Fixing U to the 6-stator double column that survived every margin (next entry) and asking for a
completion with Life on the whole torus (`FIXU`, `TORUS=20x20`): satisfiable in 25 s
(`search/logs/hall_violator_torus20.log`). Checked independently of the SAT encoding: F(A) = B and
F(B) = A by a separate NumPy step, the six cells of U are stators, their always-dead king
neighbours are exactly the five cells between the columns, and U with its neighbourhood does not
wrap. On the torus the largest stator→dead matching has 133 of 134 stators. Density 337/800.

```
S D S X D        U = (0,0), (0,2), (2,0), (2,2), (4,0), (4,2): the S cells of columns 0 and 2
X D X X D        in rows 0, 2, 4 (top-left of the torus; rows -1 and 5 are rotors)
S D S S D
Y D Y Y D
S D S Y D
```

So **the radius-1 matching conjecture H1 is false** (also as stated in the outside discussion).
It held on every torus up to 30 cells, in every family with |a| + |b| ≤ 10 and every vertical
period ≤ 7: the counterexample needs a large, unsymmetric configuration. The double column has
no violating completion on the 8×8 … 18×18, 12×18 and 14×20 tori, and needs ≥ 9 dead neighbours on
12×12 (`search/logs/hall_violator_double_column.log`). With radius 2 the same six stators have 19
dead cells and the torus has a perfect radius-2 matching. Following the decision recorded in the
roadmap in advance, the working conjecture becomes H1₂ (radius 2), to be put through the same
SAT search first. Data and test: `src/gol_density/data/h1_counterexamples.json`,
`tests/test_hall.py::test_h1_is_false_a_verified_violator`.

First test of H1₂ (`RADIUS=2`, Life on 2 cells of margin): no radius-2 violator fits in a 4×4 box
(8.5 s) or a 5×5 box (291 s), both UNSAT, so these are proofs for those box sizes. (Radius 1: the
5×5 box is SAT in 6 s.)

### Outside proof suggestions for H1, checked

A proof programme for H1 from a separate chat (local counting, minimal violators, discharging,
rank and C₂ reformulations, a "private neighbour" induction) was checked against the project's
data; verdicts are in the roadmap (track B). New computations:

- **The private-neighbour strengthening is false.** "Every finite stator set contains a stator
  with a dead neighbour adjacent to no other member" would give H1 by induction. In the 8×14
  witness two adjacent stators share all four of their dead neighbours (Hall still holds, 4 ≥ 2).
  In all three witnesses every dead neighbour of a stator touches at least two stators, and
  peeling (removing stators with a private dead neighbour until none is left) keeps 60 936 of
  the 62 208 stators of a block of 3×3 periods of the (10,1) oscillator.
  `hall.private_neighbour_core`; test.
- **Violators survive wide margins.** `search/hall_violator_sat.py` now takes `MARGIN=k` (Life on
  k cells around the m×m box). For m = 5 a violator exists for every k ≤ 6 (17×17 region with
  Life everywhere; `search/logs/hall_violator_margin.log`). At k = 5 it is 6 stators in two columns
  (rows 0, 2, 4; columns 0, 2) with 5 dead neighbours, the rest of their neighbours rotors. So a
  lemma excluding violators must look more than 6 cells away.
- **The 6-stator double column does not close on small tori.** With U fixed to that shape and Life
  on the whole torus (`FIXU`, `SLACK`): no configuration on the 8×8 and 10×10 tori has it with
  ≤ 5 dead neighbours, or even ≤ 6 (tight). Larger tori: `search/logs/hall_violator_double_column.log`.

### Chains of 4-hour jobs; exact refinement at 3×9

- Every unit can now run as a chain of dependent SLURM jobs of at most 4 hours with `nice` 100
  (`MAX_HOURS`, `NICE` in `cluster.env`; `hpc/submit.py` queues the chain). Each job exports its
  deadline; the units stop before it and resume in the next job: PDHG checkpoints, the optimal
  basis and the refinement state of the exact vertex, finished heights/families/periods, and new
  checkpoints in the C tools (`csrc/deadline.h`): the pass-1 tasks and sweeps of `fam_core_fast`,
  the Bellman–Ford state of `vper_sym`, the potentials of `hall_fam`. Interrupted and resumed runs
  give byte-identical cores and window sets (tests, with a hook that stops a tool at a given
  step). A job that finds its unit complete or failed cancels the rest of its chain.
- The local exact run at A3 3×9 (HiGHS 1.8 h, then the refinement) found no reconstruction up to
  8 192 bits at round 268 and would have stopped at round 400 (3×8 needed 205 digits). The
  reconstruction now rebuilds all components over one common denominator (continued fractions
  only where a new factor appears) and checks B x = b in integers, is tried every 2 048 bits
  above 4 096, and the refinement may go to 2^18 bits. Restarted locally; unit `41` does the same
  as a chain.

### Re-evaluation after H1; excess profiles; rotors die of overcrowding

The strategy changes are in the roadmap (section 4, "Re-evaluation after the fall of H1"). The
measurements behind them:

- **Excess profile of boxes** (`search/excess_sat.py`; logs `search/logs/excess_*.log`). M(n) is
  the largest #S − #D of an n×n box over all patches with Life (both directions) on the box plus a
  margin, by incremental SAT (CaDiCaL, a totalizer on the excess). It bounds every n×n box of
  every real configuration.

  | n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
  |---|---|---|---|---|---|---|---|---|---|---|
  | still lifes, margin 1 | 1 | 4 | 3 | 8 | 7 | 12 | 11 | 16 | 15 | 20 |
  | period 2, margin 1 | 1 | 4 | 3 | 8 | 7 | 12 | 11 | 16 | | |
  | period 2, margin 2 | 1 | 4 | 3 | 8 | 7 | 12 | 11 | 16 | | |

  Still lifes continue with M(11) = 21, M(12) = 24 (8 and 7 min).
  | period 2 with a radius-1 Hall violator, margin 2 | | | | | 5 | | | | | |

  So M = 2n for even n, and 2n − 3 for odd n up to 9 (but 2n − 1 at n = 11). The optimal patches are concentric square rings of
  stators (Elkies' example), so at these sizes period 2 adds nothing to the excess of a box. A
  violator costs 2 at n = 5. Period 2 at margin 1 took 3.7 s, 8.6 s, 670 s and 239 s for
  n = 5 … 8 (n = 8 is faster than 7); n = 9 is running.
- **Always-dead cells are not dense.** The double stripes have no stators and no dead cells, so
  boxes free of dead cells exist at every size (SAT finds them at once). This is why BD does not
  imply any H1_R.
- **Every rotor cell of every known density-1/2 configuration dies of overcrowding.** On the nine
  kinds of density-1/2 period-2 cycles of tori with ≤ 32 cells (`search/p2_split.py`, `REPS`)
  and the three witnesses, every rotor cell has 4–6 live neighbours in the generation where it is
  alive; none dies of isolation. No window of the base set, A1, A2 or A3 has a rotor dying of
  isolation at its centre, while 72 of the 3 103 admissible classes (1 008 of 44 919 codes) do.
  This explains the old failure of "Elkies on each phase", which needs live cells with ≤ 3 live
  neighbours: the stators always qualify (s + a ≤ 3, s + b ≤ 3), and the rotors never do.
- **The (10,1) H1 run was stopped** after about 560 passes; H1 is false in general, so a family
  test only shows that one family is too symmetric. Units `60`, `61` withdrawn.
- **The 6×6 and 7×7 radius-2 boxes** had not been started, although the previous entry's roadmap
  text said so. Started: **no radius-2 violator fits in a 6×6 box** (margin 2, 48 min) **nor in a
  7×7 box** (10.6 h).
- **Interfaces with the double stripes** (`search/interface_sat.py`, `search/dstripe_block_sat.py`;
  `search/logs/interface_dstripes.log`). Rows periodic with period P = 4, 5, 6, 8, a band of 4
  columns forced complementary, Life on everything else but the last column: the next 1–4
  columns carry excess ≤ 0, and in every optimum the stripes simply continue. So the
  hypothetical obstruction to H1_R (stators lining a rotor-only region) does not occur along
  periodic interfaces. Without periodicity it is open: next to a finite complementary block
  (4×4 … 8×8, Life 3 cells around it) a stator or dead cell 1–2 cells from a side is possible
  locally.
- **SAT closure on tori** (`search/torus_sat.py`): density ≥ 1/2 and a window outside a given
  allowed set, or density > 1/2, on tori with any shear. **It failed its controls**: no answer in
  15 min for the 8×14 witness (allowed set "base"), none in 10 min for density > 1/2 on the 7×7
  torus, which the exhaustive search settles in seconds. A global cardinality constraint on #S − #D
  is too weak for CDCL here (the box version in `excess_sat.py` works only because the boxes are
  small). Set aside; Q3 stays with the closure units.

### Exact A3 value at 3×9: 1105/2199

- **1105/2199** (≈ 0.5025011369), verified on all 11 801 724 words (`results/exact-A3-3x9-local`).
  HiGHS 2.1 h, then 2.1 h to set up the refinement, and 15 min of refinement: 201 rounds to a scale
  of 2^6164. Reconstruction failed at 2^279 … 2^4109 and succeeded at 2^6164. The vertex
  coordinates need thousands of bits, but the value has denominator 2199 = 3·733 (3×7: 272, 3×8:
  697). Unit `41` is withdrawn.

### The price of isolation deaths in the thin LP (2026-11-26)

- `search/iso_price.py`: coupled thin LP of the full sector (every admissible window), objective
  density + λ · (frequency of windows whose centre is a rotor dying of isolation). At 3×4 the value
  21/41 = 0.512195 does not move for λ ≤ 0.332 and rises at λ = 0.333: isolation deaths cost at
  least 1/3 at this window, and the optimum gives them zero mass. At 3×5 the value is 0.507538
  with zero isolation mass and the value does not move for λ ≤ 0.336 (it does at 0.344): the
  price is about 1/3 at both heights (`search/logs/iso_price*.log`).

### Overnight results; cube-and-conquer for the box searches (2026-11-27)

- **No HB violator in a 6×6 box**, with Life on 1 or on 2 cells of margin (6 191 s and 6 073 s).
- **A violator costs more in a larger box:** the largest excess of a 6×6 box containing a radius-1
  Hall violator is 4, against 12 without (15 286 s). At 5×5: 5 against 7.
- **Optimization.** The serial searches for 7×7 (HB, 22 h) and for M(9) (25 h) were stopped and
  replaced by `search/cube_solve.py`. It splits on the centre cell and its four orthogonal
  neighbours in both generations (and on whether the centre is in Q), keeping one cube per orbit
  under the square's 8 symmetries and the phase exchange (246 cubes for HB, 123 for the excess).
  Each worker keeps one incremental CaDiCaL solver. Checked against known answers: HB 5×5 UNSAT in
  15 s with 6 workers (42 s serially); M(5) = 7; "M(7) ≥ 12" UNSAT in 54 s. M(9) is now asked as
  one question, "excess ≥ 16?" (the still-life value is 15), instead of climbing from below. The
  violator-cost run for n = 7 was stopped: n = 5, 6 already show the pattern.
- **Faster box searches.** (1) Cardinality encoding: the totalizer is 3.2× faster than the
  sequential counter on the 5×5 HB search (11.6 s against 37 s; also tried: kmtotalizer 24 s,
  sorting and cardinality networks 15–16 s) and 3.6× on the radius-2 Hall search (80 s against
  291 s). (2) **Pruning for HB** (`PRUNE=1`, default): take a violator Q of largest value
  V = 2(#S − #D)(Q) − |cut| and, among those, the fewest cells. Moving one cell changes V by an
  amount fixed by its type and by n, its number of orthogonal neighbours in Q (removal: dead
  6 − 2n, rotor 4 − 2n, stator 2 − 2n; addition: the negatives; checked on 20 000 random moves).
  So in Q every dead cell has n = 4, every rotor n ≥ 3, every stator n ≥ 2, and box cells outside Q
  have fewer. These are valid clauses whenever a violator exists. **6×6: 47–50 s instead of
  6 073 s** (122×), same answer. The analogous minimal-violator clause for the Hall search
  brings nothing, nor do sub-box bounds M(k) for the excess search; the parallel cube run for M(9)
  continues. The 7×7 HB cube run (1 of 246 cubes in an hour) was replaced by the pruned search:
  **no HB violator fits in a 7×7 box**, margin 1 (3 747 s) and margin 2 (3 017 s). 8×8 at margin 1
  running (margin 2 stopped: a margin-1 UNSAT implies it).
- **HB on tori with 27–30 cells:** all 35 001 + 66 982 period-2 orbits satisfy it (9 307 + 21 404
  need exactly ½). With the earlier runs: every period-2 orbit on tori with ≤ 30 cells (136 807).
- **Local HB rules on real period-2 data** (`search/hb_p2_data_rule.py`): an edge-flow rule whose
  value depends on a block around the edge in both generations, fitted by LP to every period-2
  orbit on tori ≤ 26 cells and the 12 density-1/2 kinds. Blocks 1×2, 3×2 and 1×4: infeasible at
  any capacity (no local rule of that size fits real configurations; for still lifes 3×4 is
  exact on all consistent patches). Block 3×4: feasible with capacity ½, but with more unknowns
  (10 227 contexts) than distinct constraints (8 498), so this says little.

### Speed-ups, stress tests, strips (2026-11-27, later)

- **Where the time went, and fixes** (C would not help where the solver is already compiled; the
  SAT solver is CaDiCaL, the LP solver HiGHS, max-flow scipy):
  - `torus/p2dump` re-enumerated all 2^N states of every lattice in every run (2^30 on each of the
    31 lattices of 30 cells). Its output (136 807 lines) is now cached in `search/torus/p2cache/`
    (`hb_p2_data_rule.p2dump_cached`, used by `defect_transport.py` and `torus/hb_tori.py`), and
    density-1/2 orbits are selected from the popcount of the stored phases before any array is built.
  - The repair step: context lookups vectorized (sorted keys), the Python path decomposition
    replaced by exact mean length = cost / mass and the longest path in the acyclic graph of
    positive repair flow (an upper bound for every decomposition; same values on the small test).
  - Random period-2 configurations: random decision phases made CaDiCaL run for over an hour at
    24×24; a sparse random seed set (3% of cells fixed to stator or dead) generates one in 2–125 s.
- **Stress test** (`search/defect_stress.py`, the 1×4 rule fitted on tori ≤ 22 cells): the H1
  counterexample repairs with paths ≤ 3; random 24×24 configurations of density 0.16, 0.35, 0.42
  repair with paths ≤ 2. Density-pushed configurations (#S ≥ #D − 1 in every 4×4 block): the SAT
  generator did not produce one in 25 min, so near-density-1/2 stress configurations are now made by
  local resampling (`search/defect_resample.py`): free a random 6×6 window of a known density-1/2
  torus, re-solve it with everything outside fixed, Life on the window and its border, a different
  window and the window's excess at least its old value minus 1 (control `NODIFF=1`: the old window
  is a solution).
- **Local rigidity of ground states** (`search/logs/ground_state_rigidity.log`): with everything
  outside fixed, no window up to 10×10 of four of the nine small density-1/2 kinds can be refilled
  differently, at any density: (14,2,4), (5,4,2), (12,1,5), (5,5,2) on 28×28, 20×20, 12×12, 25×25
  tori (6 random windows per size). The other kinds with tori larger than the window, the 8×14
  torus and both large witnesses have windows that can change (the 4×4 and 8×8 rows are artefacts:
  the window covers the torus). The double stripes are rigid by a Lean theorem; these four are
  rigid at least at this scale.
- **Resampling needs a global floor.** With "window excess ≥ old − 1" the walks from three flexible
  density-1/2 tori accepted no move in 10 h. With a global floor instead (`FLOOR=-8`: the torus
  keeps #S − #D ≥ −8, density ≥ 0.49 on 20×20) moves are accepted at once; first 10 moves from
  (4,5,1): density 0.490–0.495, every repair path ≤ 2. Long walks from (16,2,7) and (4,7,1)
  running.
- **HB in strips:** no violator in 3×20 (4 525 s), 4×12 (5 373 s), 5×10 (5 905 s). SAT time grows
  fast with length; strips are the case for an exact transfer matrix (C).
- **Cube-and-conquer for even boxes** (split on the central 2×2 block and its Q variables, symmetry
  about the half-integer centre): HB 6×6 in 5 s (6 workers; 47 s serial), GAP=0 control SAT; HB 7×7
  margin 1 in 124 s (8 workers) against 3 747 s serial with pruning. The serial 8×8 run (22 h) was
  replaced by the cube run (378 cubes, 7 workers). The radius-2 Hall 8×8 run was stopped (23 h;
  box sizes beyond falsification are deprioritized).
- **HB in rectangles** (`RECT=wxL` in `hb_violator_sat.py`): no violator in a 3×12 strip (17 s, margin
  2). Longer strips running. (A first version reused the name `n`, which the Life-clause loop
  overwrites; it built a 5×8 box reaching into the free ring and reported a spurious violator. Fixed
  and re-checked against the known square results before any run was recorded.)

### Height functions II: a dimer model, prescribed curvature, and what they give (2026-11-29, night)

Input: a second LLM's revision of the height-function note
(`paper/height_functions_period2/height_functions_period2_20261129_v2/`, kept as received), written
from commit 03f3b64 and merged three-way into the current note (30dcb7e; conflicts only in the
abstract, the contribution list and the programme list). New material: a **dimer encoding** of
saturated orientations (three planar gadgets; rotors = free-fermion six-vertex, stators/dead =
colour defects; Kasteleyn determinants, KOS spectral curves, Mahler measure), **HB as prescribed
curvature** (supermodular violator lattice, first variation, random-field Ising form, G-norm,
logistic potentials), **what HB adds** (sub-area discrepancy suffices for density; uniformly finite
homology; Bourgain–Brezis), and programme items E6–E10. Checked by hand: gadget table, first
variation, G-norm duality, parity obstruction.

- **E6, dimer encoding, independent check** (`search/hb_dimer_check.py`, log `hb_dimer_check.log`):
  perfect matchings of the gadget graph = free-fermion weighted orientation count (transfer matrix
  with the paper's table weights, not the gadgets) on the minimal tori of all ground-state cap
  classes and small covers, 11 tori ≤ 25 cells, 0 mismatches.
- **E7, Mahler measures** (`search/hb_flux_counts.py`, log `hb_flux_counts.log`): KOS coefficients
  are ± the weighted counts per flux class, sign (−1)^{hk} up to z → −z, w → −w, and m(P) is invariant
  under those, so m(P) needs no Kasteleyn signs. Checks: square ice gives **2G/π = 0.5831** per cell
  (free-fermion ice ≅ dominoes), frozen classes give exactly **log 2/10, log 2/14** (= residual
  entropy). The bound m(P) > #R log 2 of the note's cor:entropy is much weaker than the plaquette
  certificates (fails for square ice; 0.057 vs 0.173 for the 2×4 class). Numerical pitfalls met and
  fixed: grid points on zeros of P; np.roots on (1+w)^12; float cancellation in expanded
  (1+w)^12 (frozen classes now by exact sympy factorization). Genus/ovals not computed.
- **E8, pruning**: the first-variation clauses for the inclusion-minimal maximizer are exactly the
  existing `PRUNE=1` clauses of `hb_violator_sat.py` (122× on 6×6, 2026-11-26). Nothing new to run;
  the note's remark corrected.
- **E9, charge discrepancy** (`search/hb_discrepancy.py`, logs `hb_discrepancy_w{4,5,6}.log`):
  the G-norm of the 14 cap classes (cover-invariant) is 0, 1/2, 2/3, 3/4, 4/5, 7/8, and 1 exactly for
  the frozen ones: **every non-frozen known ground state has |q(Q)| ≤ (7/8)|∂Q|**. **Bands**: column
  charge = critical-graph edge weight, so band charges are potential differences, and HB for all
  bands of all density-1/2 configurations of vertical period w ⇔ max V − min V ≤ 2w per component;
  **spread exactly 2w for w = 4, 5, 6, 7** (a stator column has charge 2w; w = 7: 5 169 s,
  `hb_discrepancy_w7.log`): HB holds for bands, sharp. Random closed walks of length ~1000 (22 tori
  w × ~1000, w = 4…7): all satisfy HB, ||q||_G ∈ [0.875, 1].
- **E10, log-concavity**: unweighted counts per flux class are log-concave along (2,0), (0,2),
  (2,±2) on all 13 classes with circumference ≤ 8, supports without holes; the weighted counts fail
  once (8×14 class).
- **Repair stress, 16×16** (2×2 sets, 60 samples): K = 2 in all. K = 3 fraction 23% (10×10),
  15% (12×12), 0% (16×16).
- Assessment and roadmap: see ROADMAP §4 "Height-function reading" and §6 rows 13–17.

### Height functions: two theorems, a path form of HB, and bounded repair with capacities (2026-11-29)

Starting point: `paper/height_functions_period2/` (a note reading the HB orientation as a charged
six-vertex model; the original is kept as `height_functions_period2_20261129.tex`, the revised
version is `height_functions_period2.tex`).

- **Flux polygon: proved** (`thm:polygon`). On a density-1/2 torus with a saturated orientation,
  the realizable flux vectors are exactly the lattice points of the right parity in the fractional
  polygon P, and P = {v : |flux across W| ≤ |W| for every non-contractible simple closed dual curve
  W}. Proof: saturated orientations relative to a fixed one are 0/1 circulations; their potentials
  on faces with integer periods form a periodic system of difference constraints, which has an
  integer solution whenever it has a real one. Checked numerically by `search/hb_flux.py` (one MIP
  per lattice point): no hole on the 80 configurations up to 300 cells; all flux sets 2-dimensional,
  none frozen; 29 fill the whole box [−C, C] × [−R, R].
- **Frozen directions** (`thm:frozen`). If P is a segment, there are two wrapping dual curves that
  every saturated orientation crosses in opposite single directions, and hence either a tight
  wrapping annulus or a nonempty tight set lying in a disc. With the tight-set census (no finite
  tight set in the 440 ground states) this proves the note's frozen-directions conjecture for them.
  Open: can a ground state contain a finite tight set (a stator block)? Can P be a point?
- **Monotone path form of HB** (`prop:monotone`). Against the reference ice orientation (all
  horizontal edges right, all vertical edges down): every subset of a box satisfies HB iff the
  stators of the box can be fed by edge-disjoint right/down lattice paths, each starting at a distinct
  dead cell or on a distinct edge entering the box from the left or from above. HB is a Hall
  condition in the upper-left quadrant ("past cone") of each stator.
- **Bounded repair with capacities** (`search/hb_repair.py`, new). The earlier second-layer tests
  checked the capacity-free Hall condition, which is only necessary. Here the exact problem: add to
  the still-life rule φ1 unit flows along paths of length ≤ K from the shortfall to the surplus so
  that every edge value stays in {−1, 0, 1}; least K by a time-layered integer program. **All 437
  density-1/2 configurations with arrays ≤ 800 cells: K ≤ 2** (0: 65, 1: 49, 2: 323), with no
  growth in the torus size (25×25: all 2; 28×28: 0 or 2). (`search/logs/hb_repair_800.log`)
- **Lean** (`GolDensity/HeightFunctions.lean`, standard axioms): the monotone flow form
  (`MonotoneFlow` ⇔ `HBOrientation`; `period2_density_of_monotoneFlow`), and the integrality step
  of the flux polygon: a circulation θ − ω₀ has a potential on the faces (`exists_potential`,
  unique up to a constant), and rounding the potential down gives an orientation with the same
  in-degrees and the same integer flux increments (`round_orientation`), periodic on a torus
  (`round_orientation_periodic`); packaged as `flux_polygon_integral`. The paper's integrality
  proof now uses this rounding instead of shortest paths.
- **Lean, second round** (standard axioms; `GolDensity/HeightFunctionsSlack.lean`,
  `HeightFunctionsPolygon.lean`, `HeightFunctionsFrozen.lean`):
  - Gauss's law and the slack identity for every orientation and finite Q, and tight sets are
    rigid (`gauss_law`, `slack_identity`, `tight_rigid`);
  - the explicit description of the flux polygon (`polygon_walks`: a period map is realized iff
    every closed dual walk crosses at least that many arcs of ω₀ from left to right, via a periodic
    Bellman–Ford potential; flux form `polygon_flux`; integral version `polygon_integral`);
  - short closed walks (length ≤ index of L) suffice (`walkCondition_of_short`);
  - frozen directions: zero-weight closed walks of classes positive multiples of ±λ, along which
    every realized orientation agrees with ω₀ (`frozen_zero_walks`, `frozen_rigid_along`), and a
    nonempty proper tight set (`frozen_tight`). Not formalized: simplicity of the curves and the
    annulus/disc description of the tight set's components.
  - Numerical check of the monotone path form: it agrees with orientation feasibility on all 4 658
    period-2 orbits of tori ≤ 20 cells.
- **Bounded repair beyond the ground states.** Every period-2 orbit on tori ≤ 20 cells (4 655,
  any density): K ≤ 2 (0: 1 657, 1: 2 614, 2: 384; `search/logs/hb_repair_all20.log`). **Stress test**
  (`search/hb_repair_stress.py`: SAT finds real 10×10 period-2 tori whose shortfall in a 2×2 set has
  no capacity-free room within distance 1, then the IP computes K): of 100 such tori, 77 need
  K = 2 and **23 need K = 3** (`search/logs/hb_repair_stress.log`, with an example). So K = 2 is not
  universal. Larger tori: 12×12 with a 2×2 set, K = 3 in 15/100; 12×12 with a 3×3 set, 2/60;
  14×14 with a 3×3 set, 3/40 (example in the log). **Never K ≥ 4**, and the K = 3 fraction does not
  grow with the torus: evidence for bounded K (the search is adversarial only at distance 1).
  The three density-1/2 orbits of the two largest kinds (tori > 800 cells, IP search up to K = 4):
  all K = 2 (`search/logs/hb_repair_big.log`, 23 h, 2026-12-01).
- **E1/E2 on all 437 ground states ≤ 800 cells** (`search/logs/hb_flux_800.log`): no hole in any
  flux set (the polygon theorem, checked by one MIP per lattice point); 363 two-dimensional (65 fill
  the whole box), 74 segments, all frozen along the direction of their tight stator rows. Corrected
  annulus test (`hb_flux.cover_annulus`: X = out-closure of the lower half of the cover, Y =
  out-closure of its complement, X ∩ Y projects injectively): tight annulus found in exactly those
  74; reach unbounded in the other 363.
- **Entropy** (E3): `p2_critical.py` (sparse eigensolver for large components) reproduces the
  growth rates 1.659, 1.463, 1.554 at vertical periods 4, 5, 6. **Period 7** (7 148 s,
  `search/logs/p2_critical_7.log`): 580 states, 846 edges, 12 components; largest (378 states) grows at
  1.667, fastest (70 states) at 1.732. log λ_w ∈ [0.38, 0.55] for w = 4…7, no linear growth: weakly
  favours bounded log λ_w (one-dimensional freedom, sliding line defects) over η > 0.
- **Residual entropy of saturated orientations** (q:rough(b); `search/hb_ice_entropy.py`,
  logs `hb_ice_entropy_14.log`, `hb_ice_lower.log`). At minimal rectangular periods the 437 ground
  states have only **14 distinct cap arrays** up to symmetry. Rigorous lower bounds (paper
  Prop. flippable cycles: k edge-disjoint directed null-homotopic cycles in one orientation of T ⇒
  entropy ≥ k log 2/|T| on all covers): an MIP finds k directed plaquettes, certificate re-checked;
  **every known ground state has residual entropy ≥ log 2/14 = 0.0495 per cell**. Cylinder transfer
  matrix (circumference ≤ 18, `hb_ice_entropy_18.log`; checked against brute force; reproduces
  Lieb's 0.4315 for square ice): 0.08–0.43. Structure: the 65 all-rotor configurations are square ice and are exactly the 65
  whose flux set fills the box (uniform rows/columns realize every flux; 65 = 65); the **74 frozen
  configurations are exactly the cap classes 2×5 and 2×7** (and doubles; checked one by one), and
  their cylinder entropies fit log 2/10 + 0.554/w and log 2/14 + 0.594/w, so the plaquette bound is
  sharp there (one bit per 2×C block).
- **E4 is vacuous on ground states**: the radius-2 rotor zone (outside which layer one is proved)
  covers every cell in 12 of the 14 cap classes and 6/7 of the cells in the 2×7 and 2×14 classes. On ground states
  layer one constrains nothing; the second layer chooses the whole orientation.
- Stopped: layer 2, R = 2, X in a 5×5 box (patch cubes): no cube finished in 22.4 h on 6 workers
  (4×4 took 1.9 h in all).

### HB is an orientation problem; HB with the rule only on Q (2026-11-28, night)

- **Orientation form.** ∂Q = 4|Q| − 2E(Q) (E(Q): orthogonal edges inside Q), so HB for Q reads
  **E(Q) ≤ #S + 2#R + 3#D**. By Hakimi's theorem (a graph has an orientation with in-degree ≤ c(v)
  iff E(X) ≤ c(X) for every X) and compactness, HB for all finite Q in a configuration ⇔ **the
  grid edges can be oriented with in-degree ≤ 1 at stators, ≤ 2 at rotors, ≤ 3 at dead cells**.
  Such an orientation is an HB flow with every edge saturated (net outflow 4 − 2·indeg ≥ 2, 0, −2),
  so it bounds the density: Lean `GolDensity/HalfBoundaryOrientation.lean`,
  `period2_density_of_orientation` (standard axioms). The density bound is a one-line count
  (in-degrees average 2). On a torus with #S = #D every orientation saturates every cell: rotors
  obey the ice rule (2 in, 2 out), stators receive 1, dead cells 3. `search/hb_orientation.py`
  (max-flow b-matching): orientations exist on all 8 324 period-2 orbits of tori ≤ 22 cells and the
  12 kinds, and all 146 density-1/2 ones are saturated. Still-life corollary: the orthogonal graph
  of the live cells of a still life is a pseudoforest (every live cell receives ≤ 1 edge).
  In this language the minimality pruning says: a minimal violator has n_v > c(v) Q-neighbours at
  every cell, and the second layer is an augmenting-path repair of an initial orientation.
- **Q-local HB** (`QLIFE=1 MARGIN=0` in `hb_violator_sat.py`): impose the period-2 rule only at
  the cells of Q, nothing outside. Still **no violator in any box up to 6×6** (62 s at 6×6; the GAP = 0
  controls find tight sets) **and 7×7** (6 266 s; 8×8 cubes take 0.5–2.5 h each locally, moved to cluster unit `74`). This is a stronger statement than HB, and for a box it is an exact
  theorem with no margin assumption (cells outside Q are free). Only the removal half of the
  pruning is valid here (adding a cell to Q would impose the rule there too), so a minimal
  violator has dead cells interior, rotors with ≥ 3 and stators with ≥ 2 neighbours in Q.
- **Strips with Life only on the strip** (k = 0: no margin): HB holds for every finite set in
  strips of width 1, 2, 3, 4 (`search/logs/hb_strip_margin0.log`) **and 5** (`csrc/hb_strip2`, sparse: 5.2·10⁸
  windows on bi-infinite walks, 2.3·10⁷ keys, 1.2·10⁹ reached (key, label) pairs of 2.3·10¹⁰, 15 passes,
  2.7 h, 18 GB; `search/logs/hb_strip2_5_0.log`); also width 1 with margin 2.
- **Tight sets of Q-local HB** (GAP = 0, 5×5 box, 72 sets enumerated by blocking clauses, 31
  typed shapes): only 2×2 stator blocks, hollow rectangular rings of stators (an a×b ring has
  E = S = 2(a + b) − 4), rings filled with dead cells (`SSSS/SDDS/SDDS/SSSS`: the 8 edge stators with a
  third Q-neighbour, +1 each, are paid by the 4 dead cells, −2 each), and unions of these with gaps.
  No rotor, and no tight set containing a rotor up to 6×6 (`ROTOR=1`; 6×6: 1 828 s). The free exterior adds the
  rings (impossible in real configurations: births outside) but nothing beyond tightness.
- **Closed: phase-wise HB.** If each generation satisfied the still-life inequality
  (E(Q) ≤ live_t(Q) + 3 dead_t(Q)), the average of the two orientations would be an HB flow (net
  ≥ 2, −2 and (2 − 2)/2 = 0 at stators, dead cells, rotors). It fails: on 357 of the 8 324 orbits of
  tori ≤ 22 cells some phase has no still-life orientation, among them 96 of the 146 density-1/2
  orbits (only one of which has unequal phase densities). The generations are not individually
  still-life-like; the averaging must be done on the flow, not phase by phase.
- **Orientations are flexible**: on the density-1/2 tori ≤ 22 cells (≤ 200 cells checked) no edge
  has a forced direction among the saturated orientations (each edge can point either way).

### Twisted tori to 40 cells; radius 2 for X in 4×4; strips (2026-11-28, late)

- **No HB violator on any twisted torus R×C+s with 31–40 cells** (R, C ≥ 3, every shear; 115
  lattices, cube-and-conquer, all cubes UNSAT; `search/logs/hb_twisted_31_40.log`). With the
  exhaustive tori ≤ 30 cells, HB holds on every period-2 configuration of every torus with at most
  40 cells (all lattices).
- **Second layer, still-life rule, R = 2: no violation for X in a 4×4 box** on locally consistent
  patches (sound for every real configuration; 256 cubes, 6 workers, 6 881 s;
  `search/logs/layer2_still_patch_cubes.log`). 5×5 running.
- **Strips** (`csrc/hb_strip.c`, the transposed `hb_vper`: rows are the walk, Q inside w columns,
  Life imposed on k more columns each side, the outer columns free): **HB holds for every finite
  set inside a strip of width 1** (k = 1: 6.6·10⁶ windows on bi-infinite walks, 2 passes), **of
  width 2** (6.0·10⁷, 7 passes, 45 s) **and of width 3** (5.5·10⁹ windows, 5.2·10⁸ on bi-infinite
  walks, 2.3·10⁷ keys, 11 passes); the constant-¼ control fails. The width-3 case needed
  streaming: windows are regenerated by DFS in every trimming round against byte maps over the
  2^28 row-pair keys and stored only at the end (the first version tried to store 5.5·10⁹ windows
  and was killed). Width 4 (8 columns, ~10¹¹ windows) is out of reach locally.
- **hb_vper2** (`csrc/hb_vper2.c`): vertical periods with sparse potentials (reached (key, label)
  pairs: 11% at p = 4, 7.4% at 5, 3.8% at 6, 2.3% at 7) and relaxations driven by the reached
  source labels (a source label fixes the left and middle column of Q; only the right column
  varies). Same words, keys, passes and reached pairs as `hb_vper` for p = 3–7; p = 7 in 4 min and
  0.6 GB (was 4.3 GB). **p = 8: HB holds for every period-2 configuration of vertical period 8**
  (6.9·10⁹ cyclic words, 9.6·10⁷ after one trimming round, 4 612 101 on bi-infinite walks,
  1 594 607 keys, 1.51·10⁹ reached (key, label) pairs of 1.0·10¹¹, 5.4·10⁹ relaxations per pass,
  20 passes; 1.8 h, 14.9 GB; the dense version would have needed about 200 GB;
  `search/logs/hb_vper2_8.log`).
- **Charge clusters percolate** (`search/charge_clusters.py`): link charged cells of the still-life
  rule at L1 distance ≤ 2R (Hall at radius R splits over sets with disjoint R-balls). At R = 2 every
  real ground state (the 12 kinds, the witnesses) has a single cluster wrapping the torus; at R = 1
  clusters are mostly ≤ 8 cells but stripe kinds wrap. So the second layer cannot be reduced to
  bounded clusters.
- Tight sets with rotors: none in the 6×6 box at margin 1 (2 756 s); 7×7 running.

### The still-life rule works away from rotors (2026-11-28)

A 21-cell plus without rotors satisfies the still-life consistency conditions (a stator has at most
3 visible stator neighbours and could have 2 live ones in each phase; a dead cell with all
neighbours visible does not see exactly 3 stators), so the still-life flow rule meets the HB node
conditions there. Lean: `GolDensity/HalfBoundaryRotor.lean`, `net_bounds_of_locally_still` (any
configuration, at a cell whose plus is unchanged by one Life step) and
`period2_need_le_net_of_rotorFree`; standard axioms, 116 audited theorems. Computation
(`search/rotor_zone.py`): on all 440 density-1/2 configurations the rule (applied to the stator set)
leaves no charge farther than distance 1 from a rotor (3 612 half-units on rotor cells, 106 746 on
their neighbours) and the least-cost repairs have paths ≤ 3. Second layer with this rule
(`RULE=still`): R = 0 control SAT; no R = 3 violation on the 12×12 torus (238 s), and **no R = 2
violation on the 12×12 torus** (258 s), where the fitted 1×4 rule already fails at R = 2.
**Fitting corrections near rotors makes it worse** (`search/hybrid_rule.py`): keeping the
still-life value on rotor-free blocks and fitting a 1×4-context correction on blocks with a rotor
halves the training shortfall (0.0105 against 0.0226 half-units per cell) but needs repair paths
up to 5 on the 440 test configurations (the plain still-life rule: ≤ 3). The proved, unfitted rule is
the best layer 1 found.
**Rotor-zone components are not self-balancing** (`search/rotor_components.py`): of 701 components
(rotors and their neighbours, 8-connected) in the 441 configurations, 25 hold more charge than room
(largest excess 1 152 half-units in a 20 160-cell component of the (10,1) witness), so charge must
leave the rotor zone for dead cells outside it; the second layer does not split by component.

**With the still-life rule, radius 2 suffices so far** (`RULE=still`, capacity-free Hall condition):

| test | R = 1 | R = 2 | R = 3 |
|---|---|---|---|
| real tori, X in 2×2 | violation (12×12) | none on 12×12, 14×14 | none on 12×12, 14×14, 16×16 |
| real torus 14×14, X in 3×3 | | | none (1 791 s) |
| patches (sound for every real configuration), margin 5 | | **none for X in 2×2, 3×3** (121 s, 1 048 s) | |

**The charge comes from a short catalogue of motifs** (`search/logs/rotor_charge_classes.log`): over the
440 density-1/2 configurations (284 727 cells), the positive charge of the still-life rule (110 358
half-units, 1 or 2 per charged cell) sits at cells of only 23 pair-window classes; the 12 largest
carry 89% (0x03532 18.6%, 0x026b2 13.7%, 0x02e99 12.6%, 0x0351a 6.8%, 0x0723c and 0x0703a 6.6%
each, ...; 0x026b0 is one of the five classes that defined A2).

So in every real period-2 configuration the charge the still-life rule leaves in any 3×3 set has
enough room within distance 2 (a theorem for that set size; edge capacities aside); the fitted
1×4 rule needed at least 4. Also: **no tight set containing a rotor in a 6×6 box** (margin 1, 2 756 s).

### Tight sets and rotors; flows through rotors (2026-11-28)

- **No HB-tight set containing a rotor** (`GAP=0 ROTOR=1` in `hb_violator_sat.py`) in boxes up to 5×5
  at margin 1, nor on the whole 6×6 torus (proper subsets; `cube_solve.py hbtorus`). Since ∂Q is
  even, 2(#S − #D)(Q) − ∂Q is even, so strict means slack ≥ 1: so far every finite region
  containing a rotor has HB slack at least 1, and equality happens only on rotor-free regions
  (with S6: in ground states only stator lines are tight). Larger boxes running.
- **Flows do need rotors sometimes** (`search/torus/hb_rotor_capacity.py`): with capacity ½ on edges
  between stators and dead cells, the least capacity needed on edges touching a rotor is 0 for
  7 099 of the 8 312 period-2 orbits on tori ≤ 22 cells, ¼ for 1 183 and ½ for 30 (e.g. on the
  (12,1,5) lattice). So "stators reach dead cells avoiding rotors" is false; rotors must conduct.

### HB holds for every configuration of vertical period 6 (C) (2026-11-28)

`csrc/hb_vper.c`: the vertical-period test of `search/hb_vperiod.py` with an implicit labelled graph
(every Bellman–Ford pass regenerates the edges from the words; labels enumerated row by row under
the pruning; int16 potentials per column-pair key and label). It reproduces p = 3, 4, 5 exactly
(same words on bi-infinite walks 160 / 2 181 / 27 347, same verdict and best weight 0; the
constant-¼ control fails). **p = 6: HB holds for every period-2 configuration of vertical period 6**
(2.4·10⁷ cyclic words, 65 806 on bi-infinite walks, 29 567 keys, 17 passes, about a minute).
**p = 7: HB holds for every period-2 configuration of vertical period 7** (4.1·10⁸ cyclic words,
318 045 on bi-infinite walks, the same count as the H1 test of `hall.vperiod_hall_test`; 129 724
keys, 1.4·10⁸ relaxations per pass, 17 passes, 4.3 GB). p = 8 would need 65 536 labels per key
(about 78 GB of potentials): out of reach in this form.

### HB holds for every configuration of vertical period 3, 4, 5 (2026-11-28)

`search/hb_vperiod.py` (`search/logs/hb_vperiod.log`). For a configuration of vertical period p, HB for
all finite Q is equivalent to an HB flow (max-flow min-cut, compactness), which can be averaged
over vertical translations, hence to the cut condition for vertically periodic Q. This is a
longest-path problem on the cyclic 3×p words (`hall.cyclic_words`, as for H1) with Q labels on the
cells: weight 2(#S − #D) in Q in the middle column minus the cut edges in the middle column and
to the right. Labels pruned at the middle column by the minimality conditions (valid for p ≥ 3).
**HB holds exactly for every period-2 configuration of vertical period 3, 4 and 5** (p = 5: 27 347
words on bi-infinite walks, 2.6·10⁶ labelled states, 3.5·10⁷ edges, 55 s; the best empty-to-empty
weight is 0, attained by stator columns). Controls: the false inequality with constant ¼
(`SCALE=4`) is detected (a positive cycle); without pruning p = 3, 4 give the same answer. These
are exact statements about infinite families, the HB analogue of the vertical-period density
theorems (but symmetric families are weak evidence for statements about finite sets).

### HB on whole tori beyond the exhaustive range (2026-11-28)

`hb_violator_sat.py` `TORUS=N` and `cube_solve.py hbtorus N`: Life everywhere on the N×N torus, Q any
set containing the origin (by translation), cut edges with wrap-around, the minimality pruning;
every solution would be a genuine period-2 configuration violating HB (Q = the whole torus would
violate the density conjecture). Control: GAP = 0 is SAT at once. **No HB violator on the 6×6
torus** (36 cells, beyond the exhaustive 30): 536 s serially, 15 s as cube-and-conquer (246 cubes,
symmetry about the origin and phase exchange, 8 workers). **No violator on the 7×7 torus** (473 s);
8×8 to 12×12 running; twisted tori R×C+s with 31–40 cells queued (`cube_solve.py hbtorus RxC+s`;
the twisted 5×7+2 torus is clean, 38 s). Resampling walks from the (10,1) and (7,4) witnesses (1 800
and 1 600 accepted moves at density 0.499) and with 8×8 windows on (4,5,1) (1 000 moves): every
repair path ≤ 3 (benign samples, see the second-layer section for adversarial ones).

*Correction to the second-layer notes:* the "large sets are easy" argument used HB itself; large
sets are the density question again (ROADMAP, track B).

### Lean: a flow gives HB; only lower bounds are needed (2026-11-28)

`GolDensity/HalfBoundaryFlow.lean`: `HBp2_of_flow` (an integer flow on the orthogonal edges, half-
units, |flow| ≤ 1, with net outflow ≥ 2 at stators, ≥ −2 at dead cells, ≥ 0 at rotors, gives HB)
and `period2_density_of_flow` (hence density ≤ 1/2). Standard axioms; 114 audited theorems. A
proof of the period-2 conjecture through HB is now exactly a construction of such a flow. Only
lower bounds matter: the repair LP of `defect_transport.py` had also imposed dead ≤ 0 and rotor = 0;
it now uses the lower bounds only (`STRICT=1` restores the old version). The second-layer SAT test
already used only the lower bounds. On the 14×14 violator the longest repair path stays 5.

### Room density for the large-set regime (2026-11-28)

`search/room_density.py` (`search/logs/room_density.log`): with the 1×4 rule, the room of a cell is
max(0, −L) and its charge max(0, L). Over 441 configurations (all density-1/2 tori ≤ 30 cells, the
12 kinds, the 14×14 violator): 3×3 windows without room occur next to charge in 278
configurations, 5×5 in 44, **7×7 and 9×9 in none**: in every configuration with any charge, every
7×7 window holds absorbing room (room-free 7×7 windows occur only where the rule leaves no charge at
all). The largest charge in a window: 6 (3×3), 16 (5×5), 28 (7×7), 46 (9×9) half-units. This is the
"positive density of room" the large-set argument needs, observed at scale 7.

### Second layer on all locally consistent patches (2026-11-28)

The fitted 1×4 rule takes only the values −1, 0, 1 (half-units) and covers 252 of the at most 272
contexts, so the charge a cell is left with, L(v) = (2, −2, 0 for stator, dead, rotor) − net0, is an
integer local function of the configuration. `search/layer2_sat.py` asks SAT for a patch (Life on
an M×M box plus a margin of R + 3) and a set X in the box whose positive charge exceeds all
absorbing room within distance R: a violation of the capacity-free Hall condition, which rules out
any repair with paths of length ≤ R.

| R | X in 2×2 | 3×3 | 4×4 | 5×5 | 6×6 |
|---|---|---|---|---|---|
| 0 (control) | violation | | | | |
| 1 | violation | violation | violation | | |
| 2 | violation | violation | violation | violation | violation |
| 3 | violation (3 s) | violation | violation | violation (64 s) | |
| 4 | **none** (18 s) | **none** (102 s) | running | | |

The R = 3 violator is an irregular, low-density patch and X is a single cell: the rule, fitted on
ground states, piles charge where the room nearby is already used. So on locally consistent
patches the 1×4 rule needs radius ≥ 4, while every real configuration tested needed ≤ 3. Either
these patches do not extend to real configurations, or real configurations exist that need 4.

**The R = 3 patch violator is a fake.** Its core (all cells within distance R + 2 of X, everything the
violation depends on) has no period-2 completion on the 20×20, 24×24, 32×32 or 40×40 torus, each
refuted in seconds (`search/layer2_extend.py`). So the patch test with a margin admits fakes, like
the window LPs. `layer2_sat.py` now has a torus mode (`TORUS=N`: Life everywhere, distances wrap,
so every solution is a real periodic configuration). Control: R = 0 is SAT on the 12×12 torus. No
R = 3 violation on the 12×12 torus (X in 2×2, 28 s), **but violations on the 14×14, 16×16, 20×20
and 24×24 tori** (X in 2×2 and 3×3; 36 s to 19 min), and at R = 2 on 12×12 to 20×20. A 14×14
violator (density 0.449, stored as `search/logs/layer2_violator_14.json`) is a genuine period-2
configuration; its least-cost capacitated repair uses paths up to length 5. So the earlier
"every real configuration repairs within 3" was an artefact of benign samples (the lesson of H1).
On patches, **R = 4 has no violation for X in 2×2, 3×3, 4×4** (margin 7; 18 s, 102 s, 1 564 s);
5×5 and 6×6 running. Since patches include every real configuration, this is sound for real ones.

**Counterexample-guided refinement** (`search/layer2_cegar.py`): refit the rule with the cells of each
violating patch as heavily weighted rows, and ask again. In 15 rounds at R = 3, X in 2×2, every
round finds a new violator and the weighted defect grows by about 3 per round: a 1×4 rule cannot
remove these defects (the barrier), and minimizing total defect does not place the charge where
it can be cancelled. The objective must be the Hall condition itself, or the context larger.

### Lean: HB implies the period-2 density bound (2026-11-28)

`GolDensity/HalfBoundaryP2.lean`: `period2_density_of_half_boundary` (if a period-2 configuration
satisfies HB, its phase-averaged density is ≤ 1/2 + ε on all large boxes) and `stillLife_HBp2`
(still lifes satisfy HB, from `stillLife_half_boundary`). The proof: the two phases have
n² + #S − #D live cells on an n×n box (`live_sum`), the box has ≤ 4n boundary edges
(`edgeBoundary_box`), so the density is ≤ 1/2 + 1/n. Standard axioms; 112 audited theorems. This is
the first piece of the skeleton of a period-2 proof through HB.

### HB tight sets in ground states (2026-11-28)

`search/hb_tight_sets.py` (`search/logs/hb_tight_sets.log`). On a torus with #S = #D a perfect flow
exists (HB with ½); Q is tight (2(#S − #D)(Q) = edges leaving Q) iff no residual edge leaves Q, so
the tight sets are the closed sets of the residual graph and every tight set of positive excess
contains a terminal strong component. Over all 440 density-1/2 configurations (tori ≤ 30 cells,
the 12 kinds): 366 have no tight set but ∅ and the torus; in the other 74 the minimal tight sets
of positive excess are full rows of stators wrapping around the torus (20 or 28 cells, excess = cell
count, boundary twice that), with a dead row on one side and a row `.a.b.a.b` on the other. So no
finite (non-wrapping) region of any of these ground states is tight: equality in HB happens only
along infinite stator lines, and a finite segment of such a line has slack 2.

### HB 8×8; long resampling walks (2026-11-28)

- **No HB violator in an 8×8 box** (margin 1; `cube_solve.py hb 8`, 378 cubes, 10 474 s on 7
  workers; the serial pruned run had not finished in 22 h).
- **Resampling walks** (`FLOOR=-8`, 1 500 accepted moves each, repaired every 100): from (16,2,7)
  on 32×32 (9 507 tries; density 0.496–0.497) every repair path ≤ 3; from (4,7,1) on 28×28 (15 957
  tries; density 0.495–0.496) ≤ 2. With the earlier tests, every real configuration tried so far
  repairs within distance 3 after the 1×4 rule.
- **Strips** 3×24, 4×16, 5×16 stopped after 21 h (3×20, 4×12, 5×10 had taken 1.3–1.6 h): SAT does
  not reach longer strips; an exact transfer matrix would (scoped: dynamic programming over pairs
  of rows, about 2^28 row pairs for width 3 before pruning, comparable to `fam_core_fast`).

### Patch dominance at n = 9 (2026-11-27)

No period-2 patch with Life on the 11×11 box around a 9×9 box has excess ≥ 16 in the box
(`search/cube_solve.py excess 9 16`, margin 1: UNSAT in all 123 symmetry-reduced cubes, 47 886 s
on 5 workers). Still lifes reach 15, so M_P2(9) = M_SL(9) = 15.

### Defect transport: a crude local rule plus short repairs (2026-11-27)

`search/defect_transport.py`. (1) Fit an edge-flow rule (|flow| ≤ 1 half-unit) whose value
depends on a block around the edge in both generations, minimizing the average violation of the
HB node conditions over every cell of the period-2 orbits of tori ≤ 22 cells. (2) On each
density-1/2 configuration of tori ≤ 30 cells and the 12 kinds (440), the least-cost correction
that makes the flow satisfy HB exactly (LP), split into paths.

| rule | entries | fit defect | test defect per cell (mean, max) | longest repair path (count) |
|---|---|---|---|---|
| 1×4 | 252 | 0.023 | 0.19, 0.50 | 0: 89, 1: 25, 2: 311, 3: 15 |
| 3×2 | 1 358 | 0 | 0.06, 0.28 | 0: 277, 2: 36, 3: 25, 4: 50, 5: 27, 6: 25 |

The witnesses (176², 144² cells): longest repair path 3 with the 1×4 rule (mean 2.0, 1.7). So on
every known ground state a crude local rule fails only by defects that can be repaired within
distance 3. The memorizing 3×2 rule generalizes worse (paths up to 6). Caveats: one least-cost
repair, not the least radius; ground states only.

### The half-boundary conjecture HB (2026-11-26)

- **Strips.** The largest excess per row of a w-wide strip with Life imposed on it and free side
  columns (rows periodic, P ≤ 8; `interface_sat.py`, `CONTROL=1 BAND=1 MARGIN=0`): w = 1: 1;
  w = 2: 2/3; w = 3, 4, 5: 1; w = 6: ≤ 1 for P ≤ 6 (P = 7, 8 did not finish in 5 min).
- **A common constant.** Boxes carry M(n) ≤ 2n (4n boundary edges), strips ≤ 1 per row (2 boundary
  edges per row): ½ per orthogonal boundary edge in both. Hence **HB**: #S(Q) − #D(Q) ≤ ½ ·
  (orthogonal edges leaving Q) for every finite Q; by max-flow min-cut, every stator sends one
  unit to the dead cells along orthogonal edges, at most ½ per edge (integrally: two edge-disjoint
  paths from each stator, at most two ending at each dead cell).
- **Least capacity on known configurations** (`search/half_flow.py`, `search/logs/half_flow.log`):
  ½ for the (10,1), (7,4) and 8×14 witnesses (¼ fails; in twelfths the 8×14 torus needs 5/12);
  among the nine small density-1/2 cycles, (4,5,1) and (4,7,1) need exactly ½ (bisection to
  0.4997), (5,5,2) needs 7/16, the others 5/12 or less; the H1 counterexample needs 7/16.
- **All small tori** (`search/torus/hb_tori.py`; capacities in eighths): every period-2 orbit on
  tori with 3–26 cells (1 300 + 7 012 + 26 512 orbits) and every still life on tori with 3–20
  cells (26 100) satisfies HB with ½; 16 + 1 106 + 6 363 orbits and 12 719 still lifes need
  exactly ½.
- **No HB violator in a box up to 5×5** (`search/hb_violator_sat.py`, Life on 1 or 2 cells of
  margin; 5×5 in 40 s). The tight block of four stators appears with `GAP=0`. 6×6 and 7×7 and margin 1
  are running.
- **HB is a theorem for still lifes.** Routing the Lean matching rule (king neighbours, quarters)
  along orthogonal edges loads some edges with ¾ on small still lifes, so a new rule is needed.
  LP over flow rules depending on the 3×4 block around each edge (vertical edges: transposed),
  minimizing the largest |flow|: exactly ½, both on the 6 709 cell constraints of the still lifes
  of tori ≤ 20 cells and on all 98 434 21-cell plus patches consistent with a still life
  (`search/hb_still_rule.py`, 10 s). Rounded to quarters the rule uses only −½, 0, ½ (596 nonzero
  of 1 236 contexts) and satisfies every patch in integers. Stored as
  `src/gol_density/data/half_boundary_rule_still.json`; `hall.verify_half_boundary_still_rule`
  and two tests (the check, and the block that makes ½ sharp).
- **In Lean** (`GolDensity/HalfBoundary.lean`, `stillLife_half_boundary`; standard axioms; all 110
  audited theorems re-checked with `scripts/print_axioms.lean`). Data from
  `scripts/gen_half_boundary_tables.py`: two 4096-bit truth tables (flow +½, −½) and the layout
  of the 21-cell plus, every relation re-derived by `decide`. The kernel check fixes the centre
  3×3 (512 cases in 8 lemmas) and bitslices the 12 outer cells (masks of 2^12 bits, lookups with
  `Matching.lut`, counts with `Matching.thr`); consistency of a patch with a still life and the
  sign of the centre's net outflow are both masks. The hand-written part: every plus of a still
  life is consistent (`consP_rd`), the patch flows are the configuration's flows (`netP_rd`), and
  the sum over Q telescopes, each boundary edge carrying at most one half-unit (`telescope`).
  537 lines; the module builds in 58 s. No upstream module was edited.

## 2026-11-14

### A2 is not closed: family (10,1), and the allowed set A3

- **Finding.** The closure run for family (10,1) (finished 2026-11-05, `fam_tight` on a core of
  100 378 987 states) reports 16 window codes on density-1/2 cycles that are outside A1. They are
  also outside A2, in three classes: **0x015aa, 0x0391c, 0x08af5**.
- **Check.** Re-run against the A2 tables with the cycles saved (5 min on 10 threads). One of the
  20 cyclic components, 144 states, is a period-2 oscillator with 144 cells per period, 72 + 72
  live cells, 32 of its 288 pair windows outside A2. Verified twice from the cycle: by
  `search/fam_cycles_check.py` (641 cycles of the family, Life in both directions, density,
  admissibility) and by the new package on a 144×144 torus (`gol_density.witnesses`).
- **Why it matters.** These three classes carry the fake found on 2026-11-09 at 3×11–3×13
  (0.501292, 0.501292, 0.501002), which was recorded as "glue-assisted". It is built from windows
  of a real density-1/2 oscillator. The other families with |a| + |b| = 11, (9,2), (8,3), (6,5),
  add nothing; (7,4) gave A2.
- **A3 = A2 + the three classes**: 1 713 windows, 161 classes. Data:
  `src/gol_density/data/allowed_A3_extra.txt`; witness: `witnesses.json`,
  `family_10_1_period_144`. The oscillator has vertical period 72 and horizontal period 144,
  out of reach of the torus and vertical-period searches.
- Evidence: `search/logs/fam_tight_A2_r11_101.log`, `search/logs/fam_cycles_check_101.log`,
  `tests/test_allowed.py`.

### The A3 staircase, locally

Coupled thin LP, glue-free A3 sector (`results/local/a3_series_3x7_10.log`):

| height | words | value | classes outside A2 in the optimum |
|---|---|---|---|
| 7 | 541 230 | 0.503676 | the three, frequency 0.0019 |
| 8 | 2 514 455 | 0.503587 | the three, 0.0115 |
| 9 | 11 801 724 | 0.502501 (bound 0.502503) | the three, 0.0036 |
| 10 | 56 027 321 | 0.502022 | none: the A2 value |

- At 3×8 and 3×9 these are the values recorded on 2026-11-07 for A2 plus the eight "dangerous"
  classes: the three genuine classes carried all of that gain.
- 3×11 and beyond: lower bounds 0.501292 (11, 12) and 0.501002 (13) from the restricted runs of
  2026-11-09, whose optima at those heights use only A3 classes. The 69-class set reaches 1/2 at
  3×14.
- **One extra window** of any class (`A3+g`, max 1): 0.503717 at 3×7 through 0x09d4e alone;
  **no gain at 3×8** (0.503587). Relative to A2 a single window helped up to 3×10.
  (`results/local/A3g1_3x7_8/`)
- **Two extra windows** at 3×7: 0.503807, through 0x0389c, 0x0d56a, 0x09d4e, 0x09d6e, 0x03b1c
  (the rest of the old set D) and 0x02732, 0x05e6c, 0x0cae5. (`results/local/A3g2_3x7/`)

### Results of 2026-11-08/09 found in the logs, not recorded before

- **Exact rational certificates from a vertex** (`search/thin_vertex_exact.py`): the coupled A2
  LP at 3×6 is exactly 39/77; the LP restricted to the 64 classes of the 3×9 A2 ∪ D optimum (all
  in A3) is **exactly 1/2 at 3×11**, with a certificate whose common denominator has 7 digits,
  verified on all 2 124 639 words. The same route failed on the A2 basis at 3×8: the float LU did
  not reduce the residual. (`search/logs/impossibility/exact/`)
- **One more window of any class** added to the 69-class base gives nothing at 3×12 (0.501292)
  and 3×13 (0.501002). (`search/logs/impossibility/restrictedD10_g1_12_13.log`)
- **Packed tables for the Lean check**: one 3×8 module went from 266 s and 19.8 GB to 42 s and
  8.1 GB; another takes 232 s and 12.2 GB. (`search/logs/thincoupled/p8_chk*.log`)

### The matching conjecture H1: exact tests on families

- New module `gol_density.hall`. For a translation family, stator sets invariant under the family
  vector are labellings of the word; the largest Hall deficiency |U| − |N_D(U)| is a longest-path
  problem on the labelled de Bruijn graph.
- **H1 holds** in (2,1), (3,1), (3,2), (4,1), (5,1), (6,1), (5,2), (4,3), (7,1), (5,3): no violator,
  finite or periodic. Largest graph: (7,1), 1.3·10⁷ labelled states, 45 s. The core sizes agree
  with the C tools (106, 432, 1 517, 2 528, 23 210, 59 365, 41 604, 25 161, 239 671, 102 153).
- **Controls**: with matching restricted to the 4 edge neighbours, or to the 4 corner neighbours,
  the test finds violators (positive cycles) in (3,1), (3,2), (4,1).
- The largest lead over a prefix of the word is 1, 0, 0, 1, 2, 2, 2, 2, 2, 2 in the order above.
- The three witness oscillators have perfect radius-1 matchings (#S = #D = 32, 10 560 and 6 912
  on their tori).

### H1 for still lifes by a local rule (new)

- **Statement.** Let L be a set of cells of ℤ² in which every cell has at most 3 of its 8
  neighbours in L (Elkies' hypothesis; every still life). There is a rule that tells each cell of
  L how to split one unit among its neighbours outside L, depending only on its 3×3
  neighbourhood, such that no cell outside L receives more than one unit.
- **The rule.** Found by LP (minimize the largest load over all admissible 5×5 patches; optimum
  exactly 1). Invariant under the 8 symmetries of the square; 72 free numbers, all in
  {0, 1/4, 1/2}. Stored in `src/gol_density/data/matching_rule_deg3.json`.
- **Verification** (`hall.verify_degree3_rule`, integer arithmetic): largest load 4/4 on all
  4 364 936 patches in which only the 8 neighbours of the centre are constrained; also on the
  4 006 830 patches with every visible cell constrained and the 245 567 still-life patches.
- **Consequences.** Hall's condition for every finite set of live cells, hence an injection from
  live cells to adjacent dead cells; #(L ∩ Q) ≤ #(cells outside L in Q or next to Q) for every
  finite Q; density ≤ 1/2 (Elkies' theorem) from a 5×5 certificate of a new kind.
- **In Lean** (`GolDensity/Matching.lean`, standard axioms): `degree3_matching` and
  `stillLife_matching`. The inner ring of the patch is fixed (256 cases) and the 16 outer cells
  are bitsliced; table lookups skip constant inputs; 16 kernel checks, 24 CPU-seconds in all.
  `Matching.hall_core` is Hall's condition; Mathlib's Hall theorem for arbitrary index types
  gives the injection. The file compiled at the first attempt apart from one tactic.
  `tests/test_hall.py` checks that the tables in the Lean file are the stored rule.
- **A fully decoupled check does not exist**: if each neighbour's outer cells are maximized
  independently, the least possible load is 10/9, so the 5×5 consistency is needed.
- **Period 2 on real data.** The same LP with pair-window contexts, on the three witnesses: each
  alone has a perfect rule with 3×3 context (5, 8 and 7 stator contexts up to symmetry); the
  three together need 5×5 context (least largest load 1.0556 with 3×3). The witnesses have only
  6, 15 and 12 kinds of stators up to symmetry at 5×5 and 7×7.

### H1 on vertical periods; local rules; the shape of the witnesses

- **H1 holds for vertical periods 3–6** (`hall.vperiod_hall_test`): every configuration of
  vertical period p, every stator set of vertical period p, finite or periodic horizontally.

  | p | cyclic words | words on bi-infinite walks | labelled edges | largest lead |
  |---|---|---|---|---|
  | 3 | 3 720 | 160 | 2 357 | 1 |
  | 4 | 50 523 | 2 181 | 27 273 | 2 |
  | 5 | 803 109 | 27 347 | 943 071 | 2 |
  | 6 | 11 736 534 | 65 806 | 6 732 029 | 2 |
  | 7 | 177 847 707 | 318 045 | 82 133 965 | 2 |

  The word counts for p = 5, 6, 7 are those of `csrc/vper_tight`. Edge-only and corner-only
  matchings fail for p = 3, 4 (controls). (`results/local/hall_vperiod_{6,7}.log`)
- **Simple local rules fail on the witnesses.** Each stator splits one unit among its dead
  neighbours; the load of a dead cell must stay ≤ 1. Weights 1/(number of stators around the dead
  cell): largest load exactly 1 over all 7 309 period-2 orbits of tori with 3–18 cells (every
  lattice a·b = N, every shear), but 1.16, 1.12 and 1.22 on the (10,1), (7,4) and 8×14 witnesses.
  Uniform weights: 1.33 on small tori. So small tori do not show the difficulty; the large
  oscillators do.
- **Matchings in the witnesses are not rigid.** In all three, every stator has at least 3 dead
  neighbours; in the (10,1) and (7,4) oscillators every one of the 25 920 and 44 352 stator–dead
  edges of the supercell lies in some perfect matching (one strongly connected component of the
  alternating graph), and no stator has a forced partner.
- **Both family witnesses are glide oscillators**: generation 1 is generation 0 shifted by half
  the word period (72 of 144; 88 of 176), and the second half of each word is the first half with
  the two rotor types exchanged. Stators, dead cells and rotors each fill one third of the (10,1)
  oscillator. Nine of the thirteen glue crystals of the archive had a glide too.
- H1 holds on all 66 982 period-2 orbits of the tori with 29 and 30 cells (31 lattices;
  `results/local/hall_tori_29_30.log`), so on every torus with at most 30 cells.

### Restructuring

- Roadmap and log archived; new `ROADMAP.md`.
- Python package `gol_density` (`src/`), C tools in `csrc/`, tests in `tests/` (75; the recorded
  values 16/31, 88/171, 21/41, 101/199, 39/77, 45/89 and the 31 classes of A1 are reproduced by
  the new code).
- The allowed sets were only in untracked `.npy` files; they are now tracked text data with their
  provenance.
- HPC work units in `hpc/` (not yet run on a cluster).

### C-d: the coupled cascade Lean chain, end to end on a small certificate (2026-12-14)

- `GolDensity/StripCheck3C.lean`: `TabCert2C.fastVertOK2C` (the FAST mask checker with the per-edge
  constant `eta − D χ(b) − cpl a b d`), `edges_of_fast2C : EdgesW T.cert`; standard axioms.
- `search/strip_lean_export3.py`, coupled cascade mode (certificate with `uD`, `CASCADE_CLASSES`, `FAST=1`):
  the cascade's step is total and exported as `some _`, so `sound_total` gives soundness; the coupling as
  dense letter tables `cpl` (= D c, via `U uD`) and `G_R`, `G_F` (`strip_cpl.to_g`), the window checks
  (`cplRow`, `closedGenRow`, `cplMaxRow`, 16 first letters a file), `TabCert2C.density`; with `ALL_ADM=1` the
  admissibility split with an empty Y and `period2_density_<name>` for every period-2 configuration.
- Test: G's 66 classes outside the 69 with their own cascade at depth 3, coupled (exact η = 0):
  K 1 440, 6 740 vertices, 12 900 edges; 10 modules, 4.3 MB; built in ~2 min;
  `Gm69c3_density` uses only `propext, Classical.choice, Quot.sound`. The ALL_ADM final step typechecks
  against a hypothetical `splitRow` hypothesis (the test set is not all admissible classes).
- Missing for unit 163's scale: a coupled version of the SYM orbit checker (`StripSym`); without it, the
  kernel checks every product vertex (≈ 4× unit 106's count per skeleton size).

### The 69's coupled cascade does not close on all windows (2026-12-15)

- Unit 162, job `s69-cascade-all-d3-coupled` (81 093 175 rows, 4 101 030 columns): η ≈ 0.01709
  (primal 0.017092, dual 0.017094, KKT 2.2·10⁻⁶ at 168 576 iterations, still running for its dual classes),
  against 0.0032972 on the 69's own windows at depth 3 (same unit). With depth 1 (local: 0.0206858
  against 2/145): the mixing cost is 0.0069 at depth 1 and 0.0138 at depth 3. The all-window value falls
  only 0.0207 → 0.0171 while the own-window value falls 0.0138 → 0.0033 → 0 (depth 4, unit 161): depth does
  not remove the cost of strips that mix 69 windows with outside windows.
- Unit 163 (the exact η = 0 certificate at depth 4, 706 467 737 cycle edges, 176 663 117 folded rows,
  8 409 coupling unknowns): phase 1 of eps3 diverges (KKT 2·10² → 9.6·10⁵ over 49 152 iterations, minimum
  slack stuck at −0.12; every phase-2 round's dual blows up to 10²²–10³⁰): no η = 0 point, as the
  depth-3 value predicts. Recommended cancelled.
- Units 106a–d complete: all 4 216 Lean blocks of the 165-class sector certificate kernel-checked (106d:
  1 054 blocks, ~19.5 GB peak each, 33 027 s). Unit 107 (the top modules and the axiom audit) is next.
- Next: which outside classes carry the mixing fake (local depth-1 dual classes, then unit 162's depth-3
  dual classes), and the 69 plus those classes as a proxy at depths 1–3 (queued locally).

### The 165-class sector theorem in Lean (2026-12-15)

Unit 107 (`lean-tops-A3x3`, 1 590 s): `StripA3x3d4Edges` (225 s), `StripA3x3aSound`, `StripA3x3d4Density`,
`StripA3x3d4Classes` (668 s, 32.8 GB), `StripA3x3d4Sector`; the audit:
`'StripRegular.A3x3d4_sector_density_half' depends on axioms: [propext, Classical.choice, Quot.sound]`.
Together with units 104–106 (export, 345 data shards, 4 × 1 054 block files): every period-2 configuration
whose windows lie in the 165 classes (A3 + 019ad, 02699, 08fa3) has phase-averaged density at most ½,
kernel-checked. With `period2_density_Out0_of_no_classes` (no window in the 165 ⇒ ≤ ½ − 1/86) the two
bookends share one class predicate; the mixed case is the open part.

### The mixing floor at depth 2 (2026-12-15)

Unit 166 job 1 (all windows, depth 2, coupled, 7 441 266 rows): η = 0.0178313 (KKT 1.0·10⁻⁷), own 0.0109409.
All-window values by depth: 0.02069, 0.01783, 0.01709 (d3, unit 162, KKT 1.5·10⁻⁶): levelling near 0.017
while the own-window values go 0.0138, 0.0109, 0.0033, 0. Fake at depth 2: 69 windows 0.660, G minus 69
0.174 (52 classes; 28 for 95 %), outside G 0.166 (207 classes; 20 for 50 %, 115 for 95 %). The 13 classes of
the depth-1 fake carry 0.13 of it. Proxies queued locally: G plus the 20 heaviest outside-G classes, with
the 69's cascade (does it reproduce the floor?) and with G's cascade (does a skeleton reading G remove it?).

### G minus 69 costs at depth 3; taller strips are weak (2026-12-15)

- Unit 166 job 2 (the 69's cascade on G's 134 classes, depth 3, coupled, 9 992 140 rows): η = 0.0067956
  (own 0.0032972); fake 90.4 % 69 windows, 9.6 % G minus 69 (61 classes; 01afc, 08ddb, 037b0 lead). At
  depth 2 the same comparison was 0.0109463 against 0.0109409. So the 69's skeleton is short even inside the
  ground-state set from depth 3 on. Units 167–169 test G's cascade.
- Taller strips (`search/strip_tall.py`: four-row bands, potentials on row triples, both windows of a column
  triple in W, excess and coupling on the upper one), depth 0: the 69 uncoupled 2/29 (ordinary 1/11), coupled
  1/59 (ordinary 1/59); all windows coupled 0.0300946 (ordinary 1/31 = 0.0322581; 679 842 tall windows,
  499 580 cycle rows, 8 409 coupling unknowns, 289 s IPM). One row of real context gains little once the
  coupling is in.
- Proxy (the 69's cascade, depth 2, coupled) on G plus the 20 heaviest outside-G classes of the depth-2
  all-window fake: 0.0128242 (own 0.0109409, all windows 0.0178313): 27 % of the gap; the floor is collective.
- The all-window extension automaton: ~~depth 1 is trivial (K = 1: every admissible strip extends by an
  admissible row)~~ **wrong, corrected 2026-12-16**: the depth-1 up automaton of all windows has K = 112 526
  states (120 s; as in [SR] §5), and on open strips of width 3, 89 507 of the 386 989 top row pairs that occur
  in admissible bands have no admissible row above (brute-force confirmed). Depth 2 did not finish locally
  (stopped after 2.3 h, determinization beyond memory).

### The coupled orbit checker (StripSymC, 2026-12-15)

- `GolDensity/StripSymC.lean`: `TabCert2C.vertOKSC` (one product vertex per orbit of {1, S, V, SV}, the
  per-edge constant `xC = eta − D χ(b) − cpl a b d`), `cplSymOK` (the coupling invariant under `swC`, `flC`
  on all 64³ letter triples, 64 rows), `edges_of_symC : EdgesW (T.certSC S)` and `density_sym`; the orbit
  lemmas of `StripSym` restated from the two facts they use (keys increase, each listed vertex least in its
  orbit). Standard axioms.
- `search/strip_lean_export3.py`: SYM=1 with a coupled cascade certificate (D → 4D, coupling × 4, asserted
  invariant); the `csym` rows go in the window-check files, `_cplsym` and `_edges` in `Final`.
  `strip-lean-export` units take `sym` with `cascade_classes`.
- Test (G minus 69, own cascade, depth 3): 2 071 representatives of 6 740 vertices (3 vertex blocks
  against 7); `Gm69s3_density` builds, standard axioms. So a coupled certificate at unit 168/170 scale
  needs about a third of the Lean vertex checks of the plain coupled mode.

### The streaming Lean exporter (2026-12-15)

- `csrc/implicit_bf.c` with `IMPLICIT_DUMP`: on certification it writes every reachable vertex as (key, h),
  h the least fixed point ≥ 0 of the max-plus relaxation (invariant under every symmetry of the weighted
  graph).
- `search/strip_lean_export3.py` with `STREAM=1` (`stream_graph`): no product arrays. Potentials d = −h,
  orbit representatives (least key of the four images) and each edge's target representative and group
  element by key arithmetic, edges regenerated per representative from the window lists and the total
  skeleton table. Memory ~16 bytes a vertex for the dump plus ~8 bytes an edge, against ~110 bytes an edge.
- Test (G minus 69, own cascade, depth 3, coupled): with and without SYM the same vertex and edge counts
  (2 071 / 4 212; 6 740 / 12 900) and byte-identical modules except the potentials; the streamed orbit
  export builds in Lean, standard axioms; the `strip-lean-export` unit with `stream`, `sym` reproduces it.
- The C checker's default table (256 slots a skeleton state) is too small for cascades on all windows
  (~600 vertices a run): `implicit_cap` in `strip-bf-check` and `strip-lean-export` units.
- Units `171` (check of `170`, 2³² slots) and `172` (streamed orbit export of `170`) are written; both wait on
  `170`, which waits on `167`–`169`.

### Units 167–169: G's cascade does not remove the mixing floor (2026-12-15)

- `167` (the 69's coupled cascade on G's windows, depth 4, exact): **no η = 0 point**. eps3 phase 1 stayed
  at min slack −0.06 and KKT ~20 for 8 chunks (65 536 iterations; feasible runs: KKT ~2 → ~0.2, slack
  ~−10⁻² → ~−10⁻³), phase 2 diverged (KKT 10¹⁹). So mixing with G minus 69 still costs at depth 4 under
  the 69's skeleton (depth 3: 0.0068 against 0.0033 own).
- `169` job 1 (G's coupled cascade on all windows, depth 2; 32.2 M cycle rows): **η ≈ 0.015774** (PDHG,
  KKT 4·10⁻⁷, primal/dual agree to 2·10⁻⁷; still running at the sync). Against G's own 0.00966 the gap is
  0.0061; the 69's cascade had 0.017831 against 0.010941 (gap 0.0069). Depth on G minus 69 removes ~12 %
  of the mixing gap: **the floor comes from the classes outside G**. Unit `170` is not submitted.
- `168` (G's own cascade, depth 4, exact): phase 1 KKT 8.1 / 6.7 / 8.5, min slack −1.4·10⁻² / −3.7·10⁻³ /
  −4.0·10⁻³ (a feasible profile); every phase-2 round ends at the iteration limit with KKT ~10⁻⁷ against
  tol2 = 10⁻⁹, **band 0, min slack −10⁻¹⁵ on C**, and the driver discarded such points (only a converged
  phase 2 was tested on all rows) and looped. Fixed in `search/strip_eps3.py`: an unconverged phase-2
  point with band 0 is tested on every row (|T^ residual| < 0.05 eps2, slack off T^ > 0.9 eps2); tested on
  G minus 69 at depth 3 with the phase-2 limit forced to 500 iterations (KKT 3·10⁻⁷: accepted, exact η = 0).
  `168` to be cancelled and resubmitted after a pull.

### Certified bounds from a point; block keys add nothing (2026-12-15)

- `strip_coupled_exact.py X0=` (with `strip_coupled_eta.py SAVE_X=`): certifies the bound a saved LP point
  gives, without a tight set: φ and g rounded to 1/Q, the exact max cycle mean of the weights is the η they
  certify (rounded up to 1/Q), checked by `csrc/cycle_mean` and in Python integers. The 69's coupled cascade at
  depth 1: η ≤ 113/8192 = 0.0137939 against the optimum 2/145 = 0.0137931; `implicit_bf` CERTIFIED,
  112/8192 NOT_CERTIFIED. Use: an exact general bound from any PDHG run (e.g. G's cascade on all windows at
  depth 2, η ≈ 0.01577, would give density ≤ 0.5079 for every period-2 configuration, against 0.50825 in Lean).
- Potentials on blocks (φ on the skeleton state and the two-row codes of the last 2 or 3 columns; sound, as
  the bottom two rows of a strip are the top two rows of the next): **no gain**. On the 69's coupled cascade
  at depth 1 the LP gains 4 (2 columns) or 249 (3 columns) φ keys and η stays 2/145; at depth 2 the 2-column
  key adds no key at all. The cascade's run state already fixes the recent letters, so the top and bottom
  streams are already balanced on blocks. Not kept.
- The depth-1 all-window fake of the 69's cascade, decoded (greedy, 84 % of the mass in 600 cycles): the
  heaviest cycles are own-window fakes (dense period-10 pure-69 strips, mean χ 0.2; G-flanked period-5/6/11
  strips); outside G carries 4 % of the windows. At depth 1 the all-window value is mostly the own-window
  fake; the floor that matters (depths 3–4) needs a deeper dual.
- Unit `169` job 1 final: η = 0.0157744 (KKT 1.0·10⁻⁷, 27 955 s); the fake is 65.4 % 69 windows, 13.3 % G
  minus 69, 21.3 % outside G (260 outside classes, 186 shared with the 69's depth-2 fake; the outside sets of
  unit `173` cover 36 / 61 / 82 / 95 % of its outside mass for k = 20 / 56 / 115 / 207). Job 2 (G's own
  windows at depth 3) at ≈ 0.002187 (primal/dual agree to 10⁻⁶), below the 69's own 0.0032972 at depth 3.
- Unit `168` cancelled after ~9 h (`results/strip-cascade-G134-own-d4-cpl-exact/NOTE.md`): six phase-2 rounds,
  each clean (band 0, min slack −10⁻¹⁵, KKT down to 1.9·10⁻⁸) and discarded; not resubmitted.
- Unit `173` (partial, 2026-12-15): the 69 + X_k cascade at depth 2, coupled. Own windows: 0.0107527 (k = 20),
  0.0104110 (k = 56), against 0.0109409 (k = 0); the own fakes are pure 69. All windows: 0.0163406 (k = 20,
  KKT 9.7·10⁻⁸; 8.8 M rows, 63 min), ≈ 0.01566 (k = 56, running), against 0.0178313. Gap (all − own):
  0.0069 → 0.0056 → ≈ 0.0052. The k = 20 fake still has 17.4 % of its windows outside G (232 classes); 37 % of
  that is on X20 itself (now in the skeleton, with depth 2) and the rest moved to further classes (053b9,
  08b7d, 0175e, ...). Depth 2 on the added classes removes the gap only gradually; the decisive test is depth
  4, where the 69's own value is 0.
- Unit `169` job 2 (G's own windows at depth 3): ≈ 0.0021877 (KKT 2.9·10⁻⁷).

### Units 173–174: class addition lowers the floor only slowly (2026-12-16)

Coupled values (unit 173 depth 2, unit 174 depth 3; the k = 0 row is units 162/166):

| skeleton | own d2 | all d2 | own d3 | all d3 |
|---|---|---|---|---|
| the 69 | 0.0109409 | 0.0178313 | 0.0032972 | 0.0170920 |
| 69 + X20 | 0.0107527 | 0.0163406 | 0.0041100 | ≈ 0.01587 (KKT 3.5·10⁻⁵, running) |
| 69 + X56 | 0.0104110 | 0.0156578 | 0.0026093 | queued |
| 69 + X115 | 0.0087406 | 0.0148551 (KKT 1.1·10⁻⁶, time limit) | – | – |

- All windows: about −0.001 per doubling of k at depth 2, and depth 2 → 3 lowers the 69 + X20 value by only
  ≈ 0.0005 (the 69's: 0.0007). Own fakes stay pure 69. **Class addition does not reach 0 at an affordable
  size**: the floor is collective, the fake re-forms on outside classes not in the skeleton.
- Reading: on all windows the cascade never rejects, so it gains nothing by pruning; it gains by giving the
  potentials information (how deep the row pair extends inside the 69). (The 69's cascade at depth 1,
  0.0207, against 1/31 for the coupled LP without a skeleton. A first version of this entry compared it with
  the all-window extension automaton at depth 1 as if that had one state; it has 112 526, see the
  correction below, and its value is not known.) Outside regions get no such information. Next test: a second cascade run side by side (`SKEL2_CLASSES`, a
  product of total automata, so sound). The cascade of the 2 969 non-G classes does not build (still at
  depth 1 after 11 min, 10 GB: determinizing extension inside such a large set blows up); local proxy on G +
  the fake's 207 outside classes: the 69's cascade alone (K 916, 154 k rows) against its product with the
  cascade of the 207 (K 11 502, 2.3 M rows), depth 1, running.

### Correction: all-window extension at depth 1 prunes; depth 2 adds almost nothing locally (2026-12-16)

- `S.extension_skeleton(all windows, 1, 'up')`: K = 112 526 (the 12-15 entry claiming K = 1 was wrong). On
  all windows a rejecting extension skeleton is sound (every row pair of a period-2 configuration extends),
  so depth-1 extension is a real constraint there, not only information.
- Local test (`scratchpad prod/local_ext.py`; width-5 top row-pair blocks, 16⁵): 386 989 occur as tops of
  admissible bands (interior columns 1–3); 297 482 have a row above (depth 1), 297 450 two rows (depth 2,
  checked on the interior). Locally, depth 2 removes 32 blocks beyond depth 1: on all windows the extension
  constraint is essentially a depth-1 phenomenon at this width.
- Proxy for the all-window floor: G + the 207 outside classes of the depth-2 fake (341 classes, 4 543
  windows): the 69's coupled cascade at depth 1 gives 0.0206798 (all windows: 0.0206854), fake 74.8 % 69,
  17.4 % G minus 69, 7.8 % outside G (all windows 75 / 17 / 8). The depth-1 floor can be studied locally on it
  (154 k rows, 15 min).

### The cascade note [CA]; first diagnostics of the floor's fake; forbidden-factor pruning (2026-12-16)

- **[CA]** (`paper/period2_09_cascade_roadmap/`) evaluated in ROADMAP section 4e: class addition and depth
  are not a route (≤ 0.0012 of η per doubling of K); decode the floor's fake and add the information that
  separates it. Proofs checked (vertical gluing via the Markov chain on row pairs; [thm:exact] = [SR
  thm:complete] made explicit). Tasks D.\*, I.\*, Y.\*, V.\* in ROADMAP item 13.
- **Diagnostics** (`search/strip_fake_diag.py`) on the saved dual of the 69's coupled cascade on all windows
  at depth 1 (η = 0.020685, 19 792 support edges; 3 000 greedy cycles carry 99.9 % of the mass; their mixture
  has mean χ 0.020734). The product numbers skeleton states in `strips.Skeleton` order, not run ids: the
  script rebuilds that numbering (0 mismatches on 200 cycles).
  - D.2 (**wrong, see the correction below**: the downward test had its arguments swapped): ~~34.4 % of the mass is on cycles that do not extend~~ (top row pair with no admissible row above
    16.7 %, bottom pair with none below 28.1 %); 41.0 % with two rows. Mixed cycles: 68.7 % of the mass,
    27.5 % non-extendable; pure-69 cycles: 31.3 %, 7.0 %. Contribution to the mean: extendable +0.01122,
    non-extendable +0.00951. Least forbidden width of the non-extendable mass: **4: 0.278**, 5: 0.027,
    6: 0.019, 7–12: 0.019, none ≤ 12: 0.001. Width 3 catches nothing: the fake puts no mass on the 17 322
    product edges (1 090 windows) whose top triple has no row above or bottom triple no row below.
  - D.1: 69-window mass by distance to the nearest restart (columns, either stream): 0: 0.080, 1: 0.170,
    2: 0.125, 3: 0.077, 4: 0.050, 5–12: 0.083, ≥ 20: 0.412. Within 2d + 2 = 4: 0.503 ([CA conj:thinslab]
    asks ≥ 0.8). The far part is the period-10 pure-69 own fakes (χ = +0.2, the heaviest cycles).
  - D.3: sep_n = 0.0000 / 0.0000 / 0.0000 / 0.0009 / 0.0065 / 0.0060 / 0.0056 / 0.0055 for n = 1..8, total
    variation 0 / 0.0001 / 0.0003 / 0.068 / 0.213 / 0.366 / 0.495 / 0.577; top words `555a5`, `aaa5a`,
    `aaa55` (n = 5), `5aaa`, `a555`, `f55f` (n = 4); after restarts the order is 4 (`aa5a`, `55a5`, `55aa`).
- **Forbidden-factor automata** (`search/strip_forbid.py`, option `FORBID=w` of `strip_coupled_eta.py`):
  against the 44 919 admissible windows, D_3 forbids 1 211 of 4 096 triples (1 157 with no row above, 1 157
  with none below), D_4 34 499 of 65 536, D_5 751 094 of 1 048 576; Moore-minimized automata 85 / 734 / 5 655
  states. Sound on all windows (a finite check per forbidden factor for Lean).
  - Proxy G + X207, the 69's cascade at depth 1, coupled: with D_4, K 916 → 2 221 but cycle rows only
    154 k → 162 490; **η ≈ 0.019380** (PDHG, KKT 5·10⁻⁷) against 0.0206798: −0.0013, 19 % of the gap to
    the own value 2/145.
- **Unit `177`** (written): the depth-2 and depth-3 all-window duals (sparse dumps, new in
  `strip_coupled_eta.py` for products above 5·10⁶ edges; loaders in the decoder and the diagnostics).
- **D_5 and stripe memory on the proxy, depth 1** (coupled, the 69's cascade; all against 0.0206798 without
  factors and the own value 2/145 = 0.0137931):

  | factor | proxy G + X207 | G's windows only | rows (proxy) | fake: 69 / G−69 / outside G |
  |---|---|---|---|---|
  | none | 0.0206798 | 0.0186657 | 154 k | 0.748 / 0.174 / 0.078 |
  | D_4 | 0.0193800 | – | 162 k | 0.786 / 0.167 / 0.047 |
  | D_5 | **0.0185185 = 1/54** | **1/54** (HiGHS IPM, 0.018518518518) | 246 k | 0.852 / 0.148 / 0 |
  | D_4 × last four letters over {5, a} (`WORDS` = the 32 words of length 5) | 0.0163744 | running | 217 k | 0.738 / 0.161 / 0.101 |

  Own windows with D_4: 2/145 (unchanged). **With D_5, the proxy's 207 outside classes cost nothing at
  depth 1**: the outside part of the mixing excess was made of row pairs with no admissible row beyond
  them. What remains is mixing between the 69 and G's other 66 classes, inside the 165 (whose sector
  theorem is proved). All-window sizes: depth 1 1.07 M product edges (none), 1.33 M (D_4), 4.88 M (D_5);
  depth 2 7.94 M, 7.76 M (D_4: fewer), 13.2 M (D_5), 37.5 M (D_6, K 66 563).
- **Later the same day (local; coupled, the 69's cascade):** own windows with the stripe memory at depth 1:
  2/145 (unchanged); G's windows with D_5 × memory: 0.0138237; proxy with D_5 × memory: **0.0143029**
  (300 k rows; fake 0.867 / 0.115 / 0.019): 93 % of the depth-1 gap closed. Depth 2: proxy with D_4 0.0150197
  (1.51 M rows), proxy with D_5 ≈ 0.012178 (1.74 M rows, KKT 7·10⁻⁷), G's windows with D_5 0.0109289 (fake
  pure 69). Sizes on all windows with D_5 × memory: depth 2 13.8 M (last 4 letters) / 15.2 M (last 6); depth 3
  97.5 M / 99.8 M, against 86.2 M plain.
- **Unit `175`** (proxy, the X207 secondary cascade at depth 1): 0.0159685 (2.31 M rows), below [CA]'s
  "proceed" threshold 0.0172; all windows at depth 1 ≈ 0.016625 (23.7 M rows, settling). It works, but costs
  15× the rows; the D_5 × memory pair reaches 0.0143 on the proxy for 2×. (A secondary cascade also informs
  G's windows, so its gain is not only "outside depth".)
- **Exact pipeline with the factors**: `FORBID` in `strip_group_cert.py` (between the skeleton and `WORDS`),
  in `strip_bf_implicit.py` (also read from a certificate's `forbid` field), recorded by
  `strip_coupled_exact.py`, and the `forbid` parameter of the `strip-union` and `strip-bf-implicit` kinds.
  Test: G minus 69 (66 classes), its own cascade at depth 3 × D_5 × the 32 stripe words of length 5,
  coupled, SYM + LEAN_FOLD + eps3: K 12 023, exact η = 0 in round 0 (denominator 2²⁶); `implicit_bf` with
  FORBID and WORDS: CERTIFIED after 12 sweeps; without FORBID the skeleton does not match (control).
- **Units `179`** (depth-3 values with D_5 × the last six stripe letters: own, G, all) and **`180`** (the
  depth-4 exact attempt with both factors on all windows, eps3 stop rule).

### Correction: the downward extension test (2026-12-16)

- `search/strip_fake_diag.py` called the downward column builder with its arguments swapped, so every
  "bottom pair has no row below" figure above was wrong (the self-test only used letters that pass either
  way). `search/strip_forbid.py` has its own, correct tables: the D_w values stand. The diagnostic now
  cross-checks its width-4 test against `strip_forbid.forbidden(4)` on 2 000 random words (agrees, both sides).
- Corrected depth 1 (all windows, the 69's cascade, η 0.020685): **23.8 %** of the mass non-extendable by one
  row (top 16.7 %, bottom 17.9 %), 29.2 % by two; all on mixed cycles (pure-69 cycles: 0); contribution to
  the mean **−0.00606** (extendable +0.02680): the non-extendable cycles are the sparse balancers. Least
  forbidden width: 4: 0.077, 5: 0.076, 6: 0.051, 7: 0.017, 8–12: 0.016, none ≤ 12: 0.002.
- Proxy, depth 2, with D_5 (η 0.0121770, KKT 3·10⁻⁷; fake 0.855 / 0.092 / 0.054): greedy cycles 99.7 %; no
  mass at widths ≤ 5 (consistent with D_5); 15.9 % on non-extendable mixed cycles (least width 6: 0.102, 7–12:
  0.055), contribution −0.0014. D.1: 43 % of the 69 mass within 2d + 2 = 6 columns of a restart, 43.5 % with
  none within 20 (pure-69 cycles, 37 % of the mass: the depth-2 own fakes). D.3: sep₅ 0.0005, sep₈ 0.0012
  (total variation 0.065 / 0.30): an order of magnitude below depth 1 without D_5.
- Proxy at depth 2 without factors (running, KKT 10⁻⁴): ≈ 0.01778–0.01789, against all windows 0.0178313: the
  proxy is faithful at depth 2 too.
- **Cluster, later sync:** unit `175` job 2 (all windows, the 69's cascade d1 × X207's d1, 23.7 M rows):
  **0.0166251** (400 000 iterations, KKT 2.4·10⁻⁷); job 3 (69 d2 × X207 d1, 57 M rows) at ≈ 0.01481–0.01490
  after 1.3 h (KKT 9·10⁻⁵), against 0.0178313 without the second cascade. Unit `174` job 4 (69 + X56, all
  windows, d3, 151 M rows): ≈ 0.01508–0.01513 (KKT 5·10⁻⁵) after 8 h; with `173`, the frontier point
  decides nothing ([CA]) — recommended cancelled. Local proxy at depth 2 without factors stopped at
  0.017830 / 0.017857 (KKT 2.7·10⁻⁵): faithful to all windows (0.0178313).

### Units 178–181: pruning lowers the floor by ~0.005 but it stays flat; no η = 0 point at depth 4 (2026-12-17)

Coupled, the 69's cascade; own = the 69's windows; all = the 3 103 classes. PDHG values.

| depth | factors | own | G's windows | all windows | all, no factors |
|---|---|---|---|---|---|
| 1 | D_5 | 2/145 | 1/54 | **1/54** (`178`; 4.9 M edges) | 0.0206854 |
| 2 | D_5 | 0.0109409 (none) | 0.0109289 (local) | 0.0129348 (`178`) | 0.0178313 |
| 2 | D_5 × last 4 stripe letters | – | – | 0.0127134 (`178`) | |
| 3 | D_5 | 0.00330 (none) | 0.0059821 (`178`) | 0.0120940 (`178`, KKT 10⁻⁵) | 0.01709 |
| 3 | D_5 × last 6 stripe letters | 0.0032255 (`179`) | 0.0059468 (`179`) | 0.0118859 (`179`, KKT 10⁻⁵) | |

- **Depth 1**: on all windows too, D_5 makes the outside classes free (the fake has 25 classes, all in G).
- **Depths 2–3**: the outside cost comes back and grows (all − G: 0, 0.0020, 0.0060), while all windows go
  0.0185 → 0.0129 → 0.0121: the floor is ~0.005 lower than without pruning and **as flat in depth** (−0.0008
  from 2 to 3, as −0.0007 before). The fakes use outside classes thinly again: 467 (depth 2) and 759–772
  (depth 3) outside classes, 10–12 % of the windows, none above 0.9 % (026f0, 052fc, 027b0, 01f2c, 08f67, …).
- Mixing with G minus 69 under the 69's skeleton still costs at depth 3 (G 0.0059 against own 0.0032).
- **`181`** (G's windows, the 69's cascade × D_5 × last 6 stripe letters, depth 4, exact; K 224 315, 91 M cycle
  edges, 22.8 M folded rows): phase 1 stuck at min slack −0.039 (KKT ~10) through 65 536 iterations, phase 2
  never rounding-ready: **no η = 0 point**. So the 69's skeleton does not close G even with the factors
  (unit `167`: the same without them).
- **`180`** (all windows, same skeleton, depth 4; 683 M cycle edges, 171 M folded rows, 958 M nonzeros): the
  stop rule after 16 384 phase-1 iterations (min slack −0.70, KKT 225 → 700): **no η = 0 point**, as `181`
  implied.
- **`176`**: the 69 + X115 all-window depth-2 point saved (η 0.0148553; `s69x115_all_d2_x.npy`, 24 MB, in
  `runs/`), for the X0 bound (V.1).
- **`175`** job 3 (69 d2 × X207 d1, all windows) stopped by the time limit at 0.014930 / 0.014927 (KKT
  3.5·10⁻⁶).
- **Local, depth 2, D_5 × last 6 stripe letters** (coupled, the 69's cascade): own 0.0109409 (= without
  factors), G's windows 0.0109290, proxy 0.0120106 (fake 0.859 / 0.091 / 0.050), against all windows with D_5
  × last 4 letters 0.0127134: memory adds ~0.0002 at depth 2.
- **Decodes of the pruned all-window fakes** (`search/strip_fake_diag.py`, now building only the product
  graph; it reproduces the depth-2 proxy decode exactly):
  - depth 2, D_5 (unit `178`, η 0.0129348): 6 777 greedy cycles carry 99 %; pure-69 cycles 22.8 % of the
    mass, all extendable; mixed 77.2 %, of which **26.5 %** of the total does not extend by one row; least
    forbidden width 6: 0.181, 7: 0.016, 8–12: 0.062, none ≤ 12: 0.006.
  - depth 3, D_5 × last 6 stripe letters (unit `179`, η 0.0118859): greedy cycles carry 60 % only; pure-69
    22 %; non-extendable **26.0 %** (width 6: 0.152, 7: 0.019, 8–12: 0.084), contribution −0.0048 (the
    balancers again; extendable +0.0230). D.1: 72 % of the 69 mass within 8 columns of a restart, 23.5 %
    with none within 20. D.3: separation ≤ 0.0013 at every order n ≤ 8, plain and after restarts (stripe
    words 55, aa, 555): with the memory there is no top/bottom statistic left to separate.
- **Pruning automata**: D_6 forbids 14.06 M of 16.8 M words, minimized 34 795 states; D_7 244 M of 268 M,
  188 082 states (12 min to build). Sizes with the 69's cascade on all windows at depth 2: D_5 13.2 M
  product edges, D_6 37.5 M (K 66 563), **D_7 158 M** (K 320 004, 83 M on cycles). The exact one-row
  extension (D_∞, [CA] I.5's coarsest abstraction) has 112 526 states in each direction; its product with
  the cascade did not finish building in 10 minutes: not affordable as a factor.
- **Certified bounds from points, end to end** (V.2): a `strip-coupled-eta` job can now run
  `strip_coupled_exact.py X0=` on the point an earlier job saved. Test (G's windows, the 69's cascade × D_5
  × last 4 stripe letters, depth 1): point 0.013822967 (KKT 10⁻⁶), exact bound 115983/2²³ = 0.013826251
  (3·10⁻⁶ above), potential check PASS; `implicit_bf` CERTIFIED (23 sweeps); the same certificate claiming
  3/2²³ less: NOT_CERTIFIED.
- **Units written**: `182` (all windows, depth 2, D_6 and D_7: does wider pruning keep lowering the floor?);
  `183` (certified general bounds: all windows, depth 2 D_5 × 4 letters, expected density ≤ 0.50636, and
  depth 3 D_5 × 6 letters, ≤ 0.50594; against 0.50825 in Lean; it supersedes `176`'s 0.50743).

### Pruned certificates in Lean; the depth-2 fake decoded with two rows (2026-12-19)

- **Depth-2 decode of the pruned all-window fake** (unit `178`'s dual, η 0.0129348; 6 777 cycles carry 99 %):
  non-extendable by one row 26.5 %, by two rows **37.9 %**; contributions: extendable by one row +0.01685,
  not −0.00373; by two rows +0.01653 / −0.00341, so the extra 11.4 points that fail only at the second row
  are neutral (+0.0003), not balancers. D.1: 60 % of the 69 mass within 6 columns of a restart, 28.5 % with
  none within 20. D.3 (exact enough at 99 % coverage): sep ≤ 0.0006 at every order n ≤ 6, total variation
  0.0003, 0.0011, 0.0020, 0.021, 0.099, 0.20 for n = 1..6: the top and bottom statistics differ diffusely,
  over many words, each by little.
- **Two-row forbidden factors** (`strip_forbid.forbidden2`, `ROWS=2`): weak at small width. D_3² = D_3;
  D_4² forbids 34 571 of 65 536 (D_4: 34 499); D_5² 758 258 of 1 048 576 (D_5: 751 094). The second row's
  constraint is wide, not local.
- **The pruning factor in split form** (`FORBID_SPLIT=1`): D_w^up × D_w^down, each minimized (D_5^up: 3 013
  states). F_down(w) is F_up(w) read on flipped pair letters (checked at w = 4, 5). Same pruning; skeleton
  19 % larger at depth 2 on all windows (K 18 555 against 15 619). Wired into strip_coupled_eta,
  strip_group_cert, strip_coupled_exact (certificate field `forbid_split`), strip_bf_implicit and the
  diagnostics.
- **Lean soundness of pruning** (`search/strip_lean_forbid_sound.py`): D_w^up is sound by one
  `StripRegular.SimCert` against the constant automaton (the configuration's own row above is the witness;
  on all windows 18 986 joint states, 219 217 edges, none dying), and the certificate's skeleton by a
  `ProdCert` (every state to the D_w^up state of the word and of its flip). The coupled exporter
  (`strip_lean_export3.py`) now takes the bound format of `strip_coupled_exact.py X0=` (η > 0), carries η
  into the potentials (explicit and streaming paths) and the certificate, builds the split factor into the
  skeleton, takes `halive` from the pruning soundness, and states the period-2 theorem with `+ η/(2D)`.
  **End-to-end test** (G's windows, the 69's cascade × split D_5 × last four stripe letters, depth 1): exact
  bound 115983/2²³, `implicit_bf` CERTIFIED; Lean export in the FAST, SYM and SYM + STREAM modes, each
  building (`Gpf1_density`, `Gpf1F_sound`: standard axioms only); the η > 0 period-2 proof steps checked
  separately. Test modules not kept in the library. (macOS file names are case-insensitive: a prefix ending
  in `s` collides, `StripXsBlk0` = `StripXSBlk0`.)
- **Units**: `184` (unit `183` with the split factor: the Lean-exportable bounds), `185` (Lean export of
  `184`'s depth-2 bound, `period2_density_Bnd2`; submit after `184`).

### D_6 nearly closes the depth-2 gap; the test moves to depth 3 (2026-12-19, unit `182` first job)

- **Unit `182`, all windows, depth 2, the 69's coupled cascade × D_6**: η = **0.0114569** (K 66 563, 37.5 M
  product edges, 25.4 M on cycles; 8 177 s). Against D_5 0.0129348, no pruning 0.0178313, and the 69's own
  windows 0.0109409: the outside classes now cost **0.0005** at depth 2 (0.0020 with D_5, 0.0069 without).
  Dual mass: the 69 0.912, G minus 69 0.050, outside G 0.038 (746 classes; 01bbd 0.117, 03d98 0.067,
  07278 0.065 lead).
- **Decode** (`strip_fake_diag.py`, 4 519 cycles, 95.7 % of the mass): pure-69 cycles 58.8 %, all
  extendable; mixed 41.2 %, of which only **5.7 %** cannot extend by one row (with D_5: 26.5 %); least
  forbidden width 7: 2.6 %, 8: 1.3 %, 9–12: 1.9 %. One-row pruning has nearly saturated at depth 2: even the
  exact one-row extension could remove at most 5.7 % of the mass.
- So at depth 2 pruning turns all windows into nearly the 69's own problem. At depth 3 the own value is
  0.0032 and the all-window value with D_5 0.0121: unit `186` (G's and all windows, depth 3, D_6) asks
  whether D_6 closes that gap too. If it does, depth 4 with D_6 is a proof attempt (own windows reach η = 0
  at depth 4); if not, the depth-3 mixed strips are extendable and need I.3 or several-row joint extension.
- **D_6 is cheap at depth 3 and 4** (skeleton states, the 69's cascade on all windows; `strip_forbid.forbid_factor`):

  | depth | cascade | × D_5 | × D_6 joint | × D_6 split |
  |---|---|---|---|---|
  | 2 | 5 030 | 15 463 | 66 563 | 95 987 |
  | 3 | 34 135 | 44 644 | 96 299 | 125 860 |
  | 4 | 213 122 | 223 749 | 276 392 | 306 081 |

  The factor's states are absorbed by the deeper cascade's run memory, so the depth-4 attempt with D_6 is
  ~1.3× unit `180`. Exact pipeline with D_6 (G minus 69, own cascade, depth 3, coupled, SYM + LEAN_FOLD +
  eps3): K 63 723, exact η = 0; `implicit_bf` with FORBID=6 CERTIFIED (16 sweeps); without FORBID the
  skeleton does not match (control). Split form (K 93 193): exact η = 0, CERTIFIED (17 sweeps). A joint-form
  certificate would also lift to the split form for Lean without a
  new solve: φ(c, u, d) = φ(c, m(u, d)), m the minimization map.
- **Units `187`** (G's windows, depth 4, D_6, exact; the bracket) and **`188`** (all windows, depth 4, D_6,
  exact; the proof attempt), both in split form (Lean-exportable; +11 % at depth 4), to submit if unit `186`
  shows D_6 closing the depth-3 gap.
- Unit `187`'s size, built locally: 104.8 M product edges (90.0 M on cycles), 22.5 M folded rows, 126 M
  nonzeros, 26 GB resident after the fold: the same as unit `181` (D_5 × the last six stripe letters).
  Stop rule tightened to 0.02 for `187`/`188` (unit `181` sat at min slack −0.039, KKT growing, for 12 h).
- Unit `186`, G's windows at depth 3 with D_6, early (24 k iterations): primal 0.00366, dual 0.00517 (D_5:
  0.0059821; own 0.0032255). Unit `184`, split D_5 × W5 at depth 2: 0.012658 at 84 k iterations (joint:
  0.0127134), as a refinement should.

### G's other classes, not pruning, hold the depth-3 gap (2026-12-19, unit `186` job 1; unit `182` job 2 partial)

- **Unit `186`, G's windows, depth 3, the 69's cascade × D_6**: η = **0.0054825** (KKT 3·10⁻⁷; D_5 0.0059821,
  D_5 × W7 0.0059468; the 69's own windows 0.0032255). Pruning removes ~15 % of G's depth-3 excess.
- **Unit `182` job 2 (D_7, all windows, depth 2), cancelled at 28.9 k iterations**: primal 0.010972, dual
  0.010982, against the 69's own 0.0109409: at depth 2 pruning removes practically all of the outside cost.
- **The D_6 depth-2 decode, completed**: two-row non-extendable 9.5 %; contributions −0.0007 (one row),
  −0.0012 (two rows); D.1 64 % of the 69 mass with no restart within 20 columns (the depth-2 fake is mostly
  the 69's own fake); separation ≤ 0.001 for n ≤ 7.
- **The G-window depth-3 D_6 fake, decoded** (3 023 cycles, 99.9 %): pure 69 44 %, mixed 56 %, non-extendable
  only 1.1 % (pruning is exhausted here). The mixed cycles are long (periods 125–420): **69 runs, mostly
  over 30 columns, cut by short bursts (1–5 windows) of G's other classes**, which are 6.3 % of the windows
  (53 classes; top 14 carry 64 %, top 24 80 %: 01afc, 08ddb, 0da6d, 037b0, 0e472, 03a1d, ...). Each burst
  restarts the 69's cascade (`results/local/G_d3_f6_fake_Gminus69_classes.json`).
- **Enlarged cascades stay affordable** (skeleton × D_6, joint; all windows):

  | cascade | classes | depth 3 | depth 4 |
  |---|---|---|---|
  | the 69 | 69 | 96 299 | 276 392 |
  | 69 + top 14 of G minus 69 | 83 | 112 710 | 393 071 |
  | 69 + top 24 | 93 | 128 783 | 466 774 |
  | 69 + all 53 in the fake | 122 | 198 114 | – |
  | G | 134 | 184 634 | 939 141 |

- **Unit `189`**: G's windows at depth 3 with D_6 and the 69 + top 24, the 69 + top 14, and G's cascade. If
  the 69 + top 24 comes near 0.003, the depth-4 attempts move to it. Units `187`/`188` (the 69's cascade) are
  now expected to stop on the rule.
- **Unit `184`, depth-2 certified bound** (the 69's coupled cascade × split D_5 × the last four stripe
  letters, all windows; point 0.012655885 at KKT ~1e-7): exact max cycle mean of the rounded point
  0.012661028, **η ≤ 212417/2²⁴ = 0.012661040: density ≤ 0.506330520** for every period-2 configuration
  (unit `176`'s earlier bound: 0.50743; Lean so far: 0.50825); the driver's potential check PASS;
  `implicit_bf` locally **CERTIFIED** (27 sweeps, 21 s); control at η − 2⁻²⁴: still 285 k relaxations per
  sweep after 1 100 sweeps (not certifiable). Unit `185` exports it to Lean.
- **Unit `187`** (the 69's cascade × split D_6, G's windows, depth 4, exact): **no η = 0 point**, by the stop
  rule after 16 384 phase-1 iterations (min slack −0.027, KKT 4.4 → 8.2; unit `181`: −0.039, 7.0 → 10.5).
  Phase 2 of round 0 converged on its rows but its point violated rows outside C by 2·10⁷ eps2 and phase 3
  diverged. As predicted by unit `186` (G's depth-3 excess not removed by pruning). Unit `188` cancelled after
  its build: 858 M product edges (749 M on cycles), 187 M folded rows, 1.05·10⁹ nonzeros (unit `180`: 766 M,
  171 M, 0.96·10⁹), so a depth-4 attempt with the 69 + top 24 (1.7× the skeleton) is ~1.5·10⁹ edges.
  The stop rule now ends `strip_group_cert.py` with a line `NO ETA = 0 POINT (stop rule)` and exit code 3
  instead of a traceback, and the strip-union record carries `stopped` (tested with an injected stop).
- **Unit `185`** (Lean export of the depth-2 bound): 15 s; implicit_bf's fixed point (26 sweeps), 3 300 442
  orbit edges on 237 224 vertex representatives (938 641 vertices), the pruning soundness (D_5^up 3 014
  states; simulation 18 986 joint states, 219 217 edges; product check 18 555 states); 2 shards, 47 block
  files, 0.04 GB of source; top theorem `StripRegular.period2_density_Bnd2`. **Unit `190`** builds it all and
  audits the axioms.
- Early values (still converging): unit `189`, G's windows at depth 3, the 69 + top 24 × D_6: primal 0.003709,
  dual 0.003790 at 67 k iterations (the 69's cascade 0.0054825, own 0.0032): **the burst classes carry most of
  G's excess**. Unit `186` job 2, all windows at depth 3 with D_6: primal 0.00916, dual 0.00979 at 21 k
  iterations, so outside G costs ~0.004 at depth 3 (at depth 2 ~0.0005): outside classes cut the 69's runs at
  depth 3 too. Its decode (when done) names them.

### Where the excess sits; memory across deaths (2026-12-19)

- **The G-window depth-3 D_6 fake, completed decode**: non-extendable 1.1 % (two rows 3.0 %), contributions
  ~0; D.1 52 % of the 69 mass with no restart within 20 columns; **D.3 separation ≤ 0.0002 for n ≤ 7, also
  right after restarts** (so [CA]'s D.3 test does not flag memory across deaths).
- **χ around bursts** (mixed cycles, 56 % of the mass; distance to the nearest non-sector window): χ −0.05 on
  the burst, +0.03, +0.06, **+0.25** at distances 1–3, then alternating ±0.2 to distance 6 and about 0 beyond;
  symmetric before and after the burst. The cumulative excess reaches +0.0096 per unit mixed mass by distance
  3 and settles at +0.0041: **the excess is an interface effect**, within ~5 columns of each burst.
- **The all-window depth-3 D_5 fake (unit `178`)**, same analysis: non-sector windows 24 % (G minus 69 12.3 %,
  65 classes, 7 for half, 32 for 95 %; outside G 11.7 %, 758 classes, 25 for half, 89 for 80 %, 176 for
  95 %); G's top 24 burst classes of the G-window fake cover only 49 % of the G-minus-69 mass here (03738,
  08bf7, 00edb, 01bfc, 05fe8 enter next to outside windows). Class addition does not scale to all windows.
- **Memory across deaths** ([CA] I.3, `strip_cascade_skel.scarred_cascade`, `RECENCY=L:J:label` in
  `strip_coupled_eta.py`): the cascade's state with the columns since the last restart at depth ≤ J (to L) and
  a label of that restart (none; j the shallowest restarted depth; run1 the dying run's depth-1 component).
  Total and deterministic (sound on any window set), a refinement (η can only drop). Sizes on G's windows at
  depth 3 with D_6 (product edges): none 11.4 M, 4:1:none 11.8 M, 6:1:none 13.3 M, 6:3:j 15.6 M, 10:1:none
  26.0 M, 10:3:j 44.8 M, 6:1:run1 31.5 M (K 2.9 M). Own windows at depth 1: 2/145 unchanged (no deaths in
  the own fake). **Unit `191`** measures 6:1:none, 6:3:j, 10:1:none, 6:1:run1 against 0.0054825 (none) and
  ~0.0037 (burst classes in the cascade).
- **Unit `190` failed** at the pre module `StripBnd2` (the shards built: 7.1 / 6.6 GB): "maximum recursion depth
  has been reached" at `def Bnd2First`, the list of first transitions (64 rows of up to 65 pairs, 3 184
  pairs), which elaborates past Lean's default `maxRecDepth` 512; the test certificates had short lists.
  Reproduced locally on the literal alone; fixed in `strip_lean_export3.py` with `set_option maxRecDepth
  100000 in` on the three list literals (`First`, `H1`, `R1`; the repository's other modules use the same
  setting); the module docstring now states η. Rebuilt locally from a fresh export: shards 44–101 s
  (6–6.5 GB), `StripBnd2` 117 s, `StripBnd2FData` 173 s, one block of each kind 64–280 s (7–13 GB).
- Unit `189` job 1 (the 69 + top 24 on G's windows at depth 3): ~0.00374 (primal 0.0037366, dual 0.0037483
  at 112 k iterations).
- **`period2_density_Bnd2` built and audited locally** (the whole chain from a fresh export with the fix:
  2 shards, 2 pre modules, 47 blocks at 44–280 s and 6–14 GB each, 3 tops; about 75 min on 12 cores):

  `StripRegular.period2_density_Bnd2 : ∀ x : Config, life (life x) = x → ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ v,
  phaseAvgDensity x 2 v n ≤ 1/2 + 849668 / (2 · 67108864) + ε`, depending on `propext`, `Classical.choice`,
  `Quot.sound` only. **Every period-2 configuration has density at most 0.506330520** (849668/2²⁶ =
  212417/2²⁴, the symmetry folding's factor 4); the previous Lean bound was 0.50825.
- On the cluster, the generated modules of unit `185` predate the fix and both `185` and `190` were recorded
  complete; **`185b`** (new id) regenerates them, and `190` reruns on resubmission: a failed lean-blocks unit
  is no longer complete (`units._complete`: all modules and the audit ok).
- Unit `185b` regenerated the export (14 s). The resubmitted `190` (commit 471f216) still said "already
  complete": the runner read the stored `complete` flag instead of recomputing it. Now recomputed for every
  previous result (`units._previous_result`); of all synced runs only `lean-all-Bnd2` changes. Resubmit `190`.
- **Unit `191` job 1, memory across deaths 6:1:none** (columns since the last depth-1 restart, to 6; +17 %
  edges) on G's windows at depth 3 with D_6: **η = 0.0045789** (none 0.0054825; own 0.0032255): 40 % of
  G's excess removed without naming a class. **Unit `189` job 1**, the 69 + top 24 burst classes:
  η = 0.0037359 (dual mass: 69 0.952, G minus 69 0.048).
- **Unit `189` cancelled** after the 69 + top 24 (0.0037359) and part of the 69 + top 14 (~0.0047–0.0050), to
  start unit `193` (memory across deaths on all windows). `results/strip-cascade-S69gx-f6-d3/NOTE.md`.
- **Memory across deaths through the exact pipeline** (`RECENCY` read by every cascade builder via
  `strip_cascade_skel.recency_from_env`; recorded in bound certificates as `recency` and read back by
  `strip_bf_implicit.py` and `strip_lean_export3.py`; a `recency` parameter for the strip-union,
  strip-bf-implicit and strip-lean-export kinds, which now also pass `forbid`/`forbid_split`). Tests:
  - η = 0: G minus 69, own cascade × 6:1:none × split D_6, depth 3, SYM + LEAN_FOLD + eps3: cascade K 3 414
    (1 440 without), exact η = 0; `implicit_bf` with the memory CERTIFIED (15 sweeps); without it the
    skeleton does not match (control).
  - Bound: G's windows, depth 1, the 69's cascade × 6:1:none × split D_5 × the last four stripe letters:
    **η = 2/145 = the 69's own value** (without the memory 0.0138237); exact bound 231411/2²⁴, `implicit_bf`
    from the certificate's fields CERTIFIED (35 sweeps); Lean export (FAST, SYM, STREAM) and build:
    `Grc1_density` and `Grc1F_sound` with standard axioms only (test modules removed).
  - The SYM export needs a symmetric coupling: a point from the interior-point solver with crossover is a
    vertex and is not (export refused); PDHG's iterates stay symmetric (the cluster's method).

### The fake that memory leaves, and the phase of the counter (2026-12-19)

- **Where unit 191's memory fake keeps its excess** (G's windows, depth 3, D_6, 6:1:none, η 0.0045789;
  greedy cycles 0.996 of the dual; totals reproduce η): pure-69 cycles 0.618 of the mass at mean χ +0.0029
  (contribution +0.0018; without memory 0.440 at +0.0072, +0.0032), mixed cycles 0.382 (0.560). Mixed
  columns by the nearer burst: at the burst −0.0027, after 1–12 +0.0016, before 1–12 +0.0016, after 13–40
  +0.0003, before 13–40 +0.0021 (without memory −0.0033, +0.0036, +0.0031, −0.0028, +0.0017). So the memory
  takes the excess out of the pure runs that balance the mixed ones, and the mixed excess is now on both
  sides of the burst and far from it. χ by signed distance alternates in sign out to 12 columns
  (+3 +0.17, +4 −0.20, +5 +0.16, … +10 −0.13, +11 +0.10; −3 +0.28, −4 −0.34, −5 +0.17): stripes of period 2.
- **Lift screen** ([CA] prop:screen) of that fake: top-minus-bottom imbalance (total variation) of the keys
  (skeleton state, letter, feature): the factor already in 0.0015 (balanced, as it must be); saturation at 10
  / 20 0.016 / 0.069; columns since a restart at any depth (cap 6) 0.0085; **parity of the columns since the
  last restart 0.085, mod 3 0.119, mod 4 0.138**; distance to the next restart (cap 3 / 6 / 10) 0.010 / 0.027
  / 0.051 (it would need a non-deterministic factor). On the fake without memory, the factor that removed
  16 % of η screened at 0.022.
- **`RECENCY=L:J:label:P`**: past L the counter runs on modulo P (`scarred_cascade(P=)`); checked on 60 000
  random steps against the columns since the restart (P = 1, 2, 4: no mismatch). At depth 1 on G's windows
  (D_5) the memory alone already gives the own value 2/145, so the test needs depth 3: unit `195`.
- **Unit `190` (lean-all-Bnd2) ☑ on the cluster**: after `185b`'s regenerated export and the runner fix, every
  module built (51; blocks 280–680 s, peak 24 GB at `StripBnd2`), and the axiom audit: `StripRegular.
  period2_density_Bnd2` depends on [propext, Classical.choice, Quot.sound]. **Every period-2 configuration has
  phase-averaged density ≤ 1/2 + 212417/2²⁵ ≈ 0.506330520**, kernel-checked (previous Lean bound 0.50825).
- Unit `191` job 2 (6:3:j: counter after restarts at any depth, labelled by the depth): settling at
  0.0043138 / 0.0043152 (KKT 1.4·10⁻⁶), against 0.0045789 for 6:1:none: labels and shallower restarts add
  ~0.0003.
- **The lift screen does not rank factors.** A random binary label (not a function of the word) screens at
  0.267, above every real candidate (parity 0.085; mod 3–12: 0.12–0.21, growing with the number of keys), so
  the imbalance measures how finely the keys split, not what a factor removes. The calibrated version (re-weight
  the fake's own cycles, lifted, to balance the refined keys and the coupling; its maximum would be a lower
  bound on the refined η) is infeasible already for the memory that is known to remove 16 % (residual of the
  old weights 0.045 against 0.0012): the LP replaces the fake's cycles, it does not re-weight them. So screens
  only say "cannot help" (a balanced lift); the size of a factor's effect needs the LP (unit `195`).
- **D.3 on unit 191's memory fake**: top and bottom word processes agree to sep ≤ 0.0002 for every word length
  1–8, also right after restarts; D.2: 0.4 % of the mass on non-extendable cycles (least width 7), χ
  contribution −0.0003. D.1: 70 % of the 69-window mass has no restart within 20 columns on either stream.
  What separates the top and bottom processes is long-range: relative positions of events more than 8
  columns apart (the phase of a run relative to a burst is one such statistic).
- Depth 1 on G's windows with D_5: the memory counter alone, mod 2 and mod 4 all give the own value 2/145
  (0.0137931); depth 1 cannot test the phase.
- **SYM=1 for the floating coupled LP** (`strip_coupled_eta.sym_fold`): the LP is invariant under the
  generation swap s and the vertical flip v (as in `strip_sym.py` for the exact pipeline); on the coupling
  columns s acts by g_T(w) = g_T(s w) and v by g_rot(w) = −g_rot(rot v w) (v rot v = rot⁻¹, whose term is
  rot's with g_rot⁻¹ = −g_rot ∘ rot) and g_flip(w) = g_flip(v w) (all relations asserted on the codes). One row
  per edge orbit, columns by signed orbits; the point and the dual are expanded back (x = P y; an orbit row's
  dual spread evenly). Tests: the 69's own windows, depth 1, D_4 × 6:1:none:2: 180 573 → 45 715 rows, 70 308 →
  17 940 columns, η 0.0137931 both (IPM 159 s → 13 s), the expanded point certified by `strip_coupled_exact`
  (231411/2²⁴); G's windows, depth 1, split D_5 × stripe memory × 6:1:none, PDHG to KKT 5·10⁻¹⁰: 297 025 →
  77 214 rows, 11 072 iterations in 63 s against 10 752 in 245 s unfolded, the same η, and its point through
  the exact bound, `implicit_bf` (CERTIFIED) and the SYM Lean export. Units `193`–`195` now set SYM=1.

### Depth 3: memory, parity, the all-window fake decoded; the next bound (2026-12-20)

- **Unit `186` ☑** (the 69's coupled cascade × D_6, depth 3): G's windows 0.0054825; all windows **0.0098442**
  (PDHG KKT 1.1·10⁻⁶ at its 150 000-iteration cap), dual saved.
- **Unit `184` ☑**: its depth-3 point gives the certified bound η ≤ 198161/2²⁴ = 0.011811316, density ≤
  0.505905658 (exact max cycle mean of the rounded point, potential check PASS). Not exported to Lean: the D_6 ×
  memory setup (unit `196`) should give ≈ 0.5043.
- **Unit `191`** (G's windows, depth 3, D_6; memory across deaths): 6:3:j 0.0043127, 10:1:none 0.0043595;
  6:1:run1 (the label is the dying run's depth-1 component) reached 0.003989 / 0.004004 (KKT 1.5·10⁻⁵) when the
  10-hour limit stopped it, so its dual was not saved. Per product row (cycle rows, G's windows):

  | memory | rows | η | share of the gap to own (0.0032) closed |
  |---|---|---|---|
  | none | 9.7 M | 0.0054825 | 0 |
  | 6:1:none | 11.2 M | 0.0045789 | 40 % |
  | 6:3:j | 13.1 M | 0.0043127 | 51 % |
  | 10:1:none | 21.5 M | 0.0043595 | 49 % |
  | 6:1:run1 | 25.7 M | ≈ 0.0040 | ≈ 65 % |
  | 6:1:none mod 2 | 34.3 M | ≈ 0.0045691 | 40 % |

- **Unit `195`** (running unfolded: it started before the SYM pull): the parity of the counter past L, 6:1:none:2,
  is at 0.0045685 / 0.0045697 (KKT 1.3·10⁻⁶, 157 k iterations) against 0.0045789 without it: **nothing**, at 3×
  the rows. The period-2 alternation of the memory fake's χ with the distance to a burst is not what separates it.
- **Unit `193`** (all windows, 6:1:none, unfolded): 0.0089190 / 0.0089210 at 112 k iterations (KKT 2·10⁻⁶),
  against 0.0098442: memory removes 0.00093 on all windows, the same as on G's windows (0.00090). The excess
  of all windows over G's windows (≈ 0.0043) is untouched by it.
- **Unit `182`'s D_7 job** (all windows, depth 2; cancelled at 28 864 iterations): 0.010972 / 0.010982 (KKT
  2.4·10⁻⁴), against D_6 0.0114569 and G's windows 0.0109289. At depth 2, D_7 brings all windows to G's value.
- **Decode of `186`'s all-window dual** (depth 3, D_6; `strip_fake_diag.py`, 43 min, 8 GB): 1 638 greedy
  cycles carry only 56 % of the mass (the D.3 separations, 0.001–0.003 at every order, are therefore not
  reliable: the partial mixture is not balanced). Pure-69 cycles 28 %, mixed 72 %. **Non-extendable by one row
  8.7 %** (least forbidden width 7: 2.5, 8: 3.0, 9: 1.7, 10: 0.8, 11: 0.7, 12: 0.07), **by two rows 18.7 %**;
  χ contributions: extendable +0.0145, not −0.0010; by two rows +0.0161 / −0.0026. So at depth 3 the strips that
  fail only at the second row are balancers as well (at depth 2 they were neutral, +0.0003). D.1: 52 % of the
  69-window mass lies within 5 columns of a restart, 29 % has none within 20.
- **Reading.** Over G's windows the all-window excess is 0.0005 at depth 2 (D_6; ≈ 0 with D_7) and 0.0044 at
  depth 3: from depth 2 to 3 G's windows fall by 0.0054 and all windows by only 0.0016. Depth informs the
  sector runs, and the all-window fake keeps restarting the cascade with outside bursts. Memory across deaths
  does not reach that excess; wider pruning reaches a part of it (8.7 % of the mass by one row, more by two), but
  D_7's product is 4× D_6's at depth 2 (≈ 0.6 G edges at depth 3), and the exact one-row extension does not build.
- **Unit `196` written** (V.1): all windows, depth 3, split D_6 × RECENCY 6:3:j, SYM, point saved, then the
  exact bound. Local chain test on G's windows at depth 2 (split D_5 × 6:3:j): SYM PDHG 0.0109292 (no memory:
  0.0109289, so memory does nothing at depth 2 on G's windows), exact bound 5731/2¹⁹, `implicit_bf` CERTIFIED,
  SYM Lean export exit 0 (test modules deleted).
- **Unit `197` written** ([CA] I.3): 6:1:run1 again with its dual, and 6:3:run1, on G's windows, folded.
- **PDHG checkpoints** (`PDHG_CKPT=path`, `PDHG_CKPT_EVERY=s`, default 3600; `strips._pdhg`, Halpern PDHG): the
  iterate (operator space), the duals, the iteration count and the primal weight are saved atomically, and a
  run that finds the file resumes from it (shapes checked), so a solve longer than one job continues in the
  next submission of the same unit. Test (G's windows, depth 1, split D_5 × 6:1:none, folded): stopped at
  3 000 iterations, resumed at the 2 880 checkpoint, converged to 2/145 at 12 032 (fresh: 10 880).
- **Memory of the floating build** (G's windows, depth 3, D_6 × 6:1:none, 13.3 M edges, to the first PDHG
  iteration on the CPU): folded 7.2 GB peak, unfolded 15.1 GB (≈ 540 and 1 130 bytes per edge). All windows at
  depth 4 (≈ 8× depth 3, ≈ 1.3 G edges) would need ≈ 0.7 TB folded: one node, nothing else on it.
- **D_7 at depth 3 on all windows is affordable**: the 69's cascade × D_7 (joint) is K 351 230, 22.1 M vertices,
  275 M edges, 2.0× D_6 (135 M; at depth 2 the ratio was 4.2×: deeper cascade states already fix more of the
  last six letters); product arrays 14.9 GB peak, 15 min locally. Unit `198`: D_7 alone and × 6:3:j, folded.

### The sea and the gas: [SG] evaluated; the depth-3 bound certified; seas grow with their surroundings (2026-12-24)

- **Units `193`, `194`, `196`, `197`, `198` ☑** (filed in `results/`):

  | windows, depth, skeleton (with the 69's cascade) | η | dual mass: the 69 / G minus 69 / outside G |
  |---|---|---|
  | all, 3, D_6 × 6:1:none (`193`) | 0.0089162 (KKT 1.2·10⁻⁶) | .8508 / .0715 / .0776 |
  | all, 3, split D_6 × 6:3:j (`196`) | 0.0086828 (KKT 1.0·10⁻⁶) | |
  | all, 3, D_7 (`198`) | 0.0085543 (KKT 1.3·10⁻⁶) | .8790 / .0583 / .0626 |
  | all, 3, D_7 × 6:3:j (`198`) | **0.0078399** (KKT 2.0·10⁻⁶) | .8887 / .0500 / .0612 |
  | G, 3, D_6 × 6:1:run1 (`197`) | 0.0039919 | .9744 / .0256 / 0 |
  | G, 3, D_6 × 6:3:run1 (`197`) | **0.0037372** | .9804 / .0196 / 0 |
  | G, 4, D_6 × 6:1:none (`194`) | 0.00037 primal, 0.00066 dual, both rising (KKT 2.9·10⁻⁴ at the 120 000-iteration cap: **not converged**) | .8918 / .1082 / 0 |
  | G, 4, D_6 (`194`) | 0.00237 primal, 0.00247 dual (KKT 1.0·10⁻⁴: not converged) | .8734 / .1266 / 0 |

- **Certified bound (unit `196`)**: η ≤ 72927/2²³ = 0.008693576, so **every period-2 configuration has
  phase-averaged density ≤ 0.504346788** (exact maximum cycle mean of the rounded point; potential check on
  151 937 158 cycle edges). Unit `200` exported it to Lean (`implicit_bf` CERTIFIED after 63 sweeps; 15 shards,
  394 block files, 0.51 GB of source; theorem `StripRegular.period2_density_Bnd3`). The kernel check is unit
  `205`; until it ends the Lean bound is still 0.506330520.
- **Sea values** ([SG def:sea]; `SEA_CLASSES=T.json` in `strip_coupled_eta.py`: only edges on cycles whose windows
  all lie in T, in the product of the larger set):

  | T | inside | depth 1, D_5 | depth 2, D_5 | depth 3, D_6 |
  |---|---|---|---|---|
  | the 69 | itself (no pruning) | 2/145 | 0.0109409 | 0.0032972 |
  | the 68 of them in G | G | 2/145 | 0.0109290 | **0.0024721** |
  | the 69 | all windows | 2/145 | 0.0109409 | **0.0032835** |
  | G⁺ | all windows | 1/54 | 0.0109409 (D_6: the same) | 0.0055905 |

  *Correction (2026-12-24, later).* This entry first read the G row as the sea of all 69 and concluded that D_w lowers
  the core's own value to 0.0025. That was wrong: **`0x09d4e` is in the 69 but not in G** (G = 134 classes, 827 of the
  core's 835 windows; G⁺ = G + `0x09d4e`), and `SEA_CLASSES` intersects T with the windows read. It came out because
  the own value with D_6 (0.0032255, below) lay above the supposed sea value, which is impossible for one window set.
  Checked at depths 1 and 2: the run automata of the two products agree state for state; at depth 1 all 52 core cycle
  edges missing from the sea in G read `0x09d4e`, at depth 2 896 of 1 116 do and the others leave vertices that G's
  product does not reach. On G⁺ at depth 2 (D_5) the value is 0.0109409, the 69's own. So the sea of the 69 grows only from 0.0032255 (alone) to
  0.0032835 (inside all windows), `0x09d4e` costs about 0.0008 at depth 3, and values on G must not be compared
  with the 69's own values. For the same reason the "excess per outside window" below, which subtracts values on G,
  counts `0x09d4e` as an outside class. Memory saving: `product_build` has an
  optional fourth argument EMIT (explore every vertex, store only edges reading a window of T); checked against
  the full build on G's windows at depth 2 (the same 487 689 edges).
- **Excess per outside window (Q.4)**, from the saved duals: (η − η on G's windows with the same factors) / share of
  windows outside G. Depth 2: D_5 0.021, D_6 0.014. Depth 3: D_5 0.052, D_6 0.049, D_6 × 6:1:none 0.056, D_7
  0.049, D_7 × 6:3:j 0.058. A difference of optima is only a proxy for the slope. **It does not fall when pruning
  or memory is added, and it is about three times larger at depth 3 than at depth 2**: what those factors removed
  is the number of bursts, not the gain per burst. The slope LP on all windows (unit `209`) tests this properly.
- **Slope LP** (`SLOPE_BASE=T.json SLOPE_M=M`): minimize η + λ/M with weights χ − η − λ·1[outside T]. Check on G's
  windows at depth 1 with D_5, T = the 69, M = 50: λ = 0.0357759, η = 0.0137931, V(1/50) = 0.0145086, dual
  outside share 0.02.
- **U.3, additive certificates** (`search/strip_additive.py`; proxy G + X207, 341 classes, depth 1, IPM optima):
  the 69's cascade alone 0.0206796, G's alone 0.0183732, X207's alone 0.0271473; sums: the 69 + the 69 0.0206796
  (control), the 69 + X207 **0.0205796**, the 69 + G 0.0181685. The product of the 69's and X207's cascades gives
  0.0159685. The sum keeps 2 % of the product's gain: closed.
- **N.1, live-suffix restarts** (`search/strip_suffix_skel.py`; `SUFFIX=1`, `SUFFIX_X=1` side by side with the
  cascade). States 1 083 / 9 342 / 220 690 at depths 1–3. Own values 2/145 and 0.0109409 (the cascade's); on G's
  windows at depth 1 it gives **1/50**, with or without D_5, against the cascade's 0.0186657 and 1/54. It is not a
  refinement: the cascade's restart is itself information. Depth 3 is unit `206`.
- **N.2, look-ahead counter** (`search/strip_lookahead.py`, `LOOKAHEAD=M` with `RECENCY`): the potentials also see
  how many columns remain until the run's next restart, capped at M. Cap 1 / 2 / 4 / 6 multiplies the cycle edges by
  1.6 / 3.1 / 10 / 23 (G's windows, D_5). SYM folding works for it (28 043 of 107 595 rows, the same optimum,
  13 s against 204 s). Depth-1 values with D_5 (IPM optima; own value 2/145 = 0.0137931):

  | memory, look-ahead | G's windows | proxy G + X207 |
  |---|---|---|
  | none | 0.0185185 | 0.0185185 |
  | none, cap 1 | **0.0138040** | **0.0138164** (118 927 folded rows) |
  | 4:1:none | 0.0137931 | – |
  | 6:1:none | – | 0.0137931 (212 201 folded rows) |

  Without D_5, cap 1 gives 0.0138138 on G's windows. So at depth 1 one column of look-ahead does the work of a long
  memory at half the rows; both reach the own value, so depth 1 cannot rank them. Depth 3 decides: units `210` (G)
  and `211` (all windows). For Lean and the exact pipeline, cap 1 has a deterministic form: the term that depends on
  "the next letter restarts" can be charged one column later by a skeleton that remembers the previous state.
- **Q.1 at depth 4: the sea of G's 68 core classes closes inside G's product** (unit `212`, D_6, exact pipeline with the new
  parameter `sea_classes`): **an exact η = 0 certificate**, exact slack 0 on all 52 532 287 cycle edges, found in
  7.6 minutes (13 147 283 folded rows, |T̂| = 147 865, denominator 2²⁶, round 0). It covers every strip that ends up
  reading only those windows, whatever G-windows it read before. So the residue of unit `194` (G's windows,
  depth 4: 0.0004–0.0007) is not the background: it comes from strips that keep reading G-windows outside the 69,
  which memory and look-ahead can reach.
- **The sea of all 69 closes inside the all-window product** (unit `213`, 835 windows): **an exact η = 0 certificate** in 12 minutes (13 404 538
  folded rows, 53 561 225 cycle edges, |T̂| = 172 535, exact slack 0 at round 0). At depth 3 the all-window sea was
  0.0032835, so the background is not an obstruction at depth 4 with D_6, whatever windows were read before. The floating solve (unit `201`) had not separated the value from
  0 after 35 000 iterations (KKT 5·10⁻³) and was cancelled.
- **Y.2 / U.1, domino coupling** (`search/strip_domino.py`): 3 × 4 blocks along a strip and 4 × 3 blocks across two
  strips are equally frequent after a quarter turn, with the skeleton state of the middle row pair matched. Unknowns:
  a potential per product edge, γ per domino, α(window, bottom state) and β(window, top state). It contains the
  window coupling; control with γ replaced by a function of the first window: 2/145 on the 69's windows and 1/54 on
  G's with D_5, the known values.

  | windows, depth | window coupling | domino coupling | cycle edges before → after the filter |
  |---|---|---|---|
  | the 69, 1 | 2/145 | 2/145 | 21 k → 5 k |
  | the 69, 2 | 0.0109409 | **0.0107527** | 325 k → 18 k |
  | the 69, 3 (D_6) | 0.0032255 | **0.0028443** | 5.5 M → 0.15 M |
  | the 68 in G, 3 (D_6) | 0.0024350 | **0.0017968** | 5.5 M → 0.14 M |
  | G, 1 (D_5) | 0.0185185 | **0.0155039** | 68 k → 21 k |
  | G, 1 (D_5), look-ahead 1 | 0.0138040 | **2/145** | – |
  | G, 2 (D_5) | 0.0109289 | **0.0104528** | 694 k → 183 k |
  | G, 3 (D_6) | 0.0054825 | **0.0044224** | 9.7 M → 1.7 M |
  | all, 1 (D_5) | 0.0185185 | unit `215` | → 3.4 M edges, but 36.8 M steps |

  - At depth 1 it closes 64 % of G's gap to the own value without any memory.
  - *The filter* (every edge, step and domino needs partners; iterated with the cycle condition) is sound by itself,
    since only edges used with positive frequency count, and it is implied by the LP. It is the first cheap form of the
    joint vertical extension that a total cascade gives up (I.5).
  - At depth 3 it closes 35 % of the gap to the value of G's 68 core classes alone (0.0024350): as much as memory
    6:1:none, but from different information. The two are combined in unit `217`.
  - *Cost*: the first version had one row per pair of consecutive edges: 2.4 per edge on G's windows, 11 on all
    windows. What follows an edge depends only on its first letter and its target vertex, so the pairs merge into
    steps from (letter, vertex), with the same optimum (0.0155039, 0.0107527, 2/145 again). From depth 2 on the run
    state nearly determines the previous letter: 24.6 M steps for 24.2 M edges on all windows at depth 2 with D_6,
    1.70 M rows on G⁺ at depth 3. So the domino LP is about as large as the window LP.
  - *Symmetry folding* (`SYM=1`, 3.6–4× fewer rows). The first version was wrong and gave η = 0 and −1: on vertical
    dominoes the flip top–bottom acts as the flip left–right of the transpose. After the fix the folded LP has the
    same row values as the full one on random symmetric points, and the same optima (2/145, 0.0107527, 0.0155039).
  - *All windows at depth 1 with D_5: 0.0155039*, the value on G's windows. As with the window coupling (1/54 on both),
    the outside classes add nothing at depth 1.
  - *G⁺ at depth 3 with D_6, no memory: 0.0045332*, dual mass 0.95 on the core. The core's own domino value on G's 68
    classes is 0.0017968 (window coupling 0.0024350).
  - *Soundness.* Take a configuration on a torus, all windows admissible. Write H(D) for the number of times strips
    read the 4-column pattern D, V(D) for the number of 4 × 3 blocks (window T above window B, sharing a row pair) whose
    transpose is D. Summing the strip rows around every strip gives Σχ + Σα + Σβ + Σ_D H(D) γ(D) ≤ Nη, since u
    telescopes (after enough turns the run states are periodic). At each site the strip of T contributes α(T, s) and the
    strip of B below it β(B, s) with the same s, because the state is a function of the shared row-pair word; so the
    vertical rows give Σα + Σβ ≥ −Σ_D V(D) γ'(D). Now average over the 16 images under the square's symmetries and the
    exchange of generations. Σχ does not change, the averages satisfy H̄ = V̄ (the transpose permutes the images), and
    V̄ is constant on the orbits of the flips and the exchange, so Σ V̄ γ' = Σ V̄ γ (γ' is the orbit mean of γ plus a
    term of mean 0). Hence the average of Σχ is ≤ Nη.
  - *The filter needs no theorem of its own.* An edge removed because its key (T, s) has no partner is removed as well
    by α(T, s) = −M, which no vertical row forbids; keys whose partners are all removed follow in the next round with a
    smaller M′ (β = +M′ on the dead side, α = −M′ on the live one); edges off all cycles are handled by u. So a
    certificate on the filtered graph extends to a potential certificate on the whole graph.
  - *Exact bounds* (`EXACT=out.npz`): γ, δ, β rounded, α the least value the vertical rows allow, then the exact
    maximum cycle mean of the step graph (Howard, then an integer Bellman–Ford check). Tested: 520229/33554432 on G at
    depth 1 (LP 0.0155039), 3608013/335544320 on the 69 at depth 2 (LP 0.0107527), both certified.
- **Partner filter** (`PARTNER=1`, `partner_filter` in `search/strip_coupled_eta.py`): keep a cycle edge only if a
  remaining edge has the same three letters and state of the shared row pair on the other side, above and below;
  iterate with the cycle condition. Same values with and without it (the 69 at depths 1, 2; G at depths 1, 2 and with
  look-ahead; proxy at depth 1). Edges kept: the 69 at depth 3 149 k of 5.5 M; G at depths 1 / 2 / 3 25 k of 68 k,
  248 k of 694 k, 2.42 M of 9.68 M; all windows at depths 1 / 2 98 %.
- **N.2, second half: the cascade read from both sides** (unit `214`, `MIRROR=1`): the 69's own windows at depth 1 with
  a right-to-left run at depth 1 give 0.0107692, about the value of depth 2 (0.0109409), at 160× the edges of depth 1
  and 10× those of depth 2. The rule asked for less than 0.0033: closed.
- **N.2 at depth 3** (unit `210`), G's windows, D_6: cap 1 without memory gives 0.0049902 (KKT 9.9·10⁻⁷) against
  0.0054825: a gain of 0.0005, just above half of 6:1:none's 0.0009. Kept, by the rule. With 6:3:j memory it gives
  0.0040369 against 0.0043127, with 6:3:run1 memory 0.0036476 against 0.0037372. The better the memory, the less
  look-ahead adds, so N.2 is closed: the remaining job (cap 2) was dropped, and `211` stops after its depth-2 value.
- **Own values of the 69 at depth 3** (unit `207` and local IPM runs with the partner filter): 0.0032973 without
  pruning, 0.0032256 with D_5, 0.0032255 with D_6, 0.0030531 with D_7. Without `0x09d4e`: 0.0024350 with D_6, below its
  sea value in G's product (0.0024721), as it must be.
- **Memory does not close G at depth 4** (unit `204`): with 6:3:j the primal value rises from 0.00008 to 0.00031 and the
  dual from 0.00026 to 0.00045 between 47 000 and 93 000 iterations. The exact attempt on G⁺ (unit `219`) had minimum
  slack −0.009 after phase 1 and was stopped. By the rule of Q.2: change the core of the skeleton.
- **Q.2: the cascade of G⁺ as the skeleton.** Restarts then happen only at windows outside the ground-state classes.
  G⁺'s windows, window coupling, partner filter:

  | skeleton (cascade of) | depth 1, D_5 | depth 2, D_5 | depth 3, D_6 | rows at depth 3 |
  |---|---|---|---|---|
  | the 69 | 0.0185185 | 0.0109409 | (0.0038881 with 6:3:run1) | 2.4 M |
  | G⁺ (135) | **0.0134401** | **0.0093492** | **0.0032952** | 0.78 M |
  | the 165 | 0.0134128 | 0.0104586 | – | – |
  | G + X207 | 0.0138600 | – | – | – |

  - With dominoes: 0.0088514 at depth 2 (D_5).
  - Memory 6:2:j changes nothing at depth 2 (the same 66 926 edges and the same value): after the partner filter no strip
    on G⁺'s windows restarts. At depth 3 the optimal dual has 0.998 of its mass on the core.
  - On the 69's windows alone G⁺'s cascade gives 0.0092936 at depth 2, less than their own cascade (0.0109409).
  - The cascade of all 3 103 classes did not finish building at depth 1 within two minutes.
- **All windows with G⁺'s cascade** (unit `222`), depth 1, D_5: window coupling 0.0142495 (1/54 with the 69's cascade, best
  before 0.0166251), dual mass 0.833 / 0.080 / 0.087 (the 69 / G minus the 69 / outside G). With dominoes **0.0133780**
  (exact: η ≤ 6284505/469762048), dual mass 1.000 on the 69. The 69's own value with the same factors is 0.0133779. **So at
  depth 1, with these factors, the problem on all 3 103 classes reduces to the core.**
- **How far G⁺ reduces to the core at depths 2 and 3** (G⁺'s cascade, dominoes, D_6):

  | windows | depth 1 (D_5) | depth 2 | depth 3 |
  |---|---|---|---|
  | the 69 | 0.0133779 | 0.0087703 | 0.0024491 |
  | G⁺ | 0.0133779 | 0.0088067 | 0.0026330 |
  | all 3 103 | 0.0133780 | 0.00950–0.00954 (`222`, converging) | unit `224` |

- **G⁺ closes at depth 4, in floating point** (unit `221`; G⁺'s cascade, D_6, window coupling, no memory): η = 8.8·10⁻¹⁰ (dual
  7.4·10⁻⁸, KKT 2.5·10⁻⁷, 7 872 iterations) on 438 401 272 cycle edges, 11 292 957 after the partner filter. **The sea of G⁺
  inside the all-window product is 0 too** (unit `225`): 4.6·10⁻¹⁰, dual 8.2·10⁻⁸, KKT 2.9·10⁻⁷, on 439 730 271 cycle edges
  (12 315 520 after the filter); the product has 330 359 645 vertices. Neither is certified exactly.
- **All windows at depth 2 exceed G⁺ by about 0.0007.** An early dual (KKT 2·10⁻³) has 0.955 of its mass on the core, 0.016 on
  the rest of G and 0.029 outside G, spread over 561 outside classes (half in 47, 90 % in 216). G⁺ plus those 47 gives
  only 0.0088785 (unit `227`), a tenth of the excess; with the 216 it gives 0.0093399, three quarters. So many outside classes
  act together. (The depth-3 and depth-4 runs of the small proxy, unit `228`, were stopped in favour of the next item.)
- **A matrix-free solver for all windows** (`csrc/implicit_orbits.c`, `search/strip_implicit_lp.py`). The product graph is
  generated modulo the generation swap and the vertical flip (one vertex per orbit, compact edges), vertices off all cycles are
  trimmed, and the window-coupled LP runs on the GPU as gathers and scatter-adds: 20 bytes of indices per row. The window term is
  used directly: sums of g(Tw) − g(w) are exactly the functions with sum 0 on every dihedral orbit. Sizes for all windows with
  G⁺'s cascade × D_6 (vertex orbits, rows): depth 2 1 108 710, 14 671 050; depth 3 8 167 655, 155 772 049; **depth 4 101 186 614,
  2 224 241 448** (8.9·10⁹ edges unfolded; built in 4 minutes with 10 threads and 25 GB). Speed on one H200: 0.005 s per iteration at
  depth 2, 0.043 s at depth 3.
  - Checks: G⁺ at depth 1 with D_5 0.0134404 (known 0.0134401); all windows 0.0142478 (known 0.0142495).
  - `WARM=point.npz:d` starts from the point of a smaller depth. The deeper automaton refines the coarser one, so φ, h and the
    window term are pulled back and every row keeps its slack (checked: worst violation 4.69·10⁻⁶ before and after).
  - Exact bounds: `search/strip_implicit_cert.py` rounds to multiples of 2⁻³⁰, keeps the symmetries and the zero sums exactly, and
    `csrc/orbit_bf.c` looks for a fixed point of integer potentials on the folded edges. Test at depth 2: η ≤ 0.010197944 on
    14 671 050 edge orbits in 60 s (LP value 0.01017–0.01019).
- **D_6 already at depth 1 removes the outside windows.** Window coupling, all windows, depth 1: 0.0142478 with D_5 (8.7 % of the
  dual outside G⁺), **0.0133762 with D_6, all of the dual on the 69**. At depth 2 with D_6: 0.01017–0.01019 against 0.0093178 on G⁺,
  3 % of the dual outside. So stronger pruning can do what the domino coupling does.
- **At depth 3 outside windows cost much more than G⁺.** All windows, G⁺'s cascade, D_6, window coupling (unit `230`, stopped at KKT
  7·10⁻⁵): **0.00833–0.00838**, against 0.0032952 on G⁺. The excess over G⁺ grows with the depth: 0 (depth 1), 0.0009 (depth 2),
  0.0051 (depth 3). The hope that the all-window value stays near the core's is wrong from depth 2 on. An outside window restarts
  every run of G⁺'s cascade, so depth informs the G⁺ stretches only. A depth-4 run with these factors (unit `233`, not submitted)
  would improve the bound but not reach 0.
- **What removes the excess at depth 2** (all windows, window coupling; G⁺ alone 0.0093178; X = G⁺ plus the 47 outside classes with
  half of the outside mass in `222`'s dual):

  | skeleton | rows (folded) | value | outside share of the dual |
  |---|---|---|---|
  | G⁺ at depths 1–2, D_6 | 14.7 M | 0.01018 | 0.030 |
  | the same, D_7 | 32.8 M | 0.00990 | – |
  | the same with D_6, beside a separate depth-1 cascade of X | 81.7 M | 0.00947–0.00954 | 0.009 |
  | **mixed cascade: depth 1 follows X, depth 2 follows G⁺**, D_6 | 22.1 M | **0.00960** | 0.019 |
  | **X's cascade at both depths**, D_6 | 37.1 M | **0.00923–0.0093** | 0.006 |

  The same comparison at depth 3 on the 2 327 windows of X only (unit `235`; G⁺ alone 0.0032952; neither solve is fully converged, so the
  interval from primal to dual is given): G⁺'s cascade 0.00436–0.0045, mixed cascade (depth 1 from X, below from G⁺) **0.00351–0.00366**.

  On all windows at depth 3 the mixed cascade does not do it: after 56 000 iterations 0.0077 (primal, rising) and 0.0088 (dual, falling),
  against 0.00833–0.00838 with G⁺'s cascade (unit `237`, stopped).

  With X's own cascade the all-window value at depth 2 is that of G⁺'s windows alone. Larger sets get expensive: the cascade of G⁺ plus the 216
  classes has 1.04·10⁹ rows at depth 2 (1.02·10⁹ with D_5). At depth 3 X's cascade has 435.5 M rows (unit `238`).
  The mixed cascade (`CASCADE_DEEP=G⁺:2` with `SKEL_CLASSES=X`) takes two thirds of the excess for 1.5 times the rows. At depth 3 it costs
  only 15 % more rows (178.3 M against 155.8 M); with the 216-class set at depth 1 324.3 M.
- **The exact one-row pruning is small when read one-sided.** "A row above exists", over all admissible windows, is an automaton with
  177 774 states, 112 525 after minimization (`csrc/ext_rows.c`; a second construction in numpy accepts the same words). It is the limit of
  D_w^up. The joint automaton for above and below did not build. The solver now reads the bottom row pair upside down, so the top pair is
  tested above and the bottom pair below with the same table (`EXT=1`); φ stays a function of the skeleton state and is odd under the
  flip. With two rows above there are more than 6·10⁷ states. Rows on all windows at depth 2: 391 M without D_6, so it is only for proxies.
- **D_w works through memory, not through pruning** (unit `235`, G⁺'s cascade at depth 2 on the 2 327 windows of X, window coupling;
  primal to dual):

  | pruning | rows | φ unknowns | value |
  |---|---|---|---|
  | none | 0.85 M | 33 651 | 0.01009–0.01015 |
  | D_6 | 0.87 M | 41 122 | **0.00950–0.00951** |
  | exact one-row pruning, φ unchanged | 3.04 M | 32 440 | 0.01004–0.01016 |
  | D_6 and the exact pruning | 3.10 M | 40 802 | 0.00951–0.00955 |

  The exact pruning (the limit of D_w) forbids more than D_6 and gains nothing within the solver's accuracy; D_6 gains 0.0006 because φ
  may depend on its state. At depth 3 the same: exact pruning without D_6 0.0072–0.0078, D_6 0.00436–0.0045. So wider D_w or two-row
  pruning should be judged by what φ can remember, and `EXT` is closed.
- **Depth 3 on all windows with X's cascade** (unit `238`, 435.5 M rows, 2026-12-25): after 44 000 iterations 0.0058 (primal, rising) and
  0.0073 (dual), against 0.00833–0.00838 with G⁺'s cascade. Better, but X's extra classes do not bring it to G⁺'s 0.0033. The dual (at KKT
  1.8·10⁻³): 0.836 on the 69, 0.057 on the rest of G⁺, 0.039 on X minus G⁺, 0.053 on the 216-class set minus X, 0.014 elsewhere; half of the
  mass outside X needs 58 classes. The next sets grow the product too fast (1.04·10⁹ rows at depth 2 with 216 classes).
- **Cost counting: closed** (`search/strip_weighted_skel.py`, unit `240`). A depth-1 cascade without restarts: the state keeps, per pair of
  cells of the row above, the least number of outside windows needed so far (min-plus subset construction, capped). With cap 0 (the cheapest
  rows only; 1 033 states for the row above) beside G⁺'s cascade at depth 2: 0.00989–0.01002 on all windows for 33.7 M rows, against 0.01018
  for 14.7 M. Cap 1 has 117 990 states already for the 69.
- **The dual uses few states.** In `238`'s dual 99 % of the mass lies on 0.3 % of the rows; 30 000 of 430 044 states hold 98.9 % of it and
  span 16 M rows. **Truncated cascade** (`CASCADE_KEEP`, `search/strip_keep.py`): remember only listed run prefixes, else fall back to the
  shorter prefix; sound for any list. Prefixes with mass ≥ 3·10⁻⁵ / 10⁻⁵ / 3·10⁻⁶ / 10⁻⁶: 10.8 / 16.0 / 25.1 / 35.0 M rows. But the LP moves its
  fakes to the forgotten runs: with 3·10⁻⁵ the value is **0.01156**, 99.3 % of it on the 69 (unit `241`). So the lists must be grown:
  `search/strip_refine.py` samples strips from the dual, reads them with the full cascade (any classes, any depth; the joint automaton is
  never built) and adds the prefixes that occur. Checked against the exact state masses of `238`'s dual. Unit `242` runs the loop.
- **The loop works** (unit `242`, all windows, depth 3, X's classes; 30 000 iterations per round, so primal and dual still 0.0005 apart):

  | round | rows | run prefixes at depth 3 | primal – dual |
  |---|---|---|---|
  | 0 | 35.0 M | 36 115 | 0.00825–0.00864 |
  | 1 | 39.3 M | 40 295 | 0.00766–0.00816 |
  | 2 | ≈ 41 M | 42 437 | 0.00738–0.00794 |
  | the full cascade (unit `238`, stopped at KKT 1.1·10⁻³, checkpoint kept) | 435.5 M | 357 746 | 0.0064–0.0076 |

  **Exact bound from round 2** (`search/strip_implicit_cert.py`, 41 310 875 edge orbits checked in integers, 96 s): **η ≤ 4542373/2²⁹ =
  0.008460829 on all 3 103 classes, density ≤ 0.504230415**, from a point at KKT 5.5·10⁻⁴. An exact computation, not a Lean theorem; the
  kernel-checked bound stays 0.504346788.

  A round takes 7 minutes. G⁺'s full cascade (155.8 M rows) gives 0.00833–0.00838. Now possible: the 351-class set Y (G⁺ + 216) at depth
  3, whose full cascade has 1.04·10⁹ rows at depth 2 already, starts at 31.0 M rows (unit `243`); X's classes at **depth 4 on all windows**
  start at 61.8 M rows against ≈ 6·10⁹ in full (unit `244`). `search/make_loop_unit.py` writes such units.
- **Where the excess sits** (20 000 strips of 400 columns from the dual of `244`, round 0, η ≈ 0.0076): 6 % of the windows lie outside G⁺, in
  bursts of 2.5 columns on average, with mean χ −0.133. Between them stretches of G⁺ windows: those of 17–32 / 33–64 / 65–128 / 129–400 columns
  collect Σχ = 0.79 / 1.23 / 1.21 / 0.77 each, so the gain does not grow with the length. It is a gain at the ends, about +1 per stretch
  against −0.33 per burst: the skeleton does not carry what the G⁺ stretch knows across the burst. Hence `CASCADE_PARTS` (2026-12-25):
  several cascades side by side, e.g. G⁺ deep and a broad set shallow (check: the default cascade written as parts gives the same
  41 310 875 rows).
- **Truncated loops on all windows, 2026-12-25** (primal – dual after 30 000 iterations per round; rows):

  | loop | round 0 | round 1 | round 2 | rounds 3, 4 |
  |---|---|---|---|---|
  | X, depth 3 (`242`) | 0.00825–0.00864 (35 M) | 0.00766–0.00816 (39 M) | 0.00738–0.00794 (41 M) | stopped |
  | Y (351 classes), depth 3 (`243`) | 0.01034–0.01053 (31 M) | 0.00900–0.00952 (49 M) | 0.00859–0.00921 (61 M) | stopped |
  | **X, depth 4** (`244`) | 0.00743–0.00785 (62 M) | 0.00672–0.00723 (75 M) | 0.00642–0.00698 (83 M) | 0.00630–0.00689 (88 M), **0.00617–0.00678** (91 M); stopped, levelling off |
  | G⁺ depth 4 beside Y depth 2 (`245`) | 0.00822–0.00847 (110 M) | stopped (144 M) | | |

  Depth helps; more classes at the same size do not, because a larger class set says less about the core's runs.
- **Marked strips** (`search/strip_marked.py`, `MARKS=classes.json`; new, 2026-12-25). A row pair is read with two marks per column: is the
  window centred on its upper row (it needs the row above) outside G⁺, and the one centred on its lower row? In a strip the middle row's
  marks are its own windows; those of the rows above and below are guessed. A marked extension automaton (164 784 states for G⁺)
  accepts (word, marks) iff some row above has its windows outside G⁺ exactly at the marks: it never restarts, and φ sees its state and
  the marks. So neighbouring strips have to agree on where outside windows *are*, not only where they are forced. Sound as a relational
  skeleton ([SG prop:relational]): the marks are a function of the configuration and the same in both strips that contain a row pair.
  [SG prop:columns] does not apply, since the marks are tied along the row. Checks: 0 of 31 429 steps of genuine strips rejected with
  their true marks; 295 words with one mark changed judged as by a direct search over all rows above. **Units `246` and `247` did not test this**: the run lists came from walkers whose marked
  component had been running for 80 columns, so its states after a start were not listed, it was set back at every step and never woke
  (rows exactly 4 × the unmarked cascade's, same vertices). Their values (0.01026–0.01060 truncated; 0.01006–0.01068 with G⁺'s full
  depth-2 cascade) are those of the unmarked cascade (0.01018) and say nothing about marks. Fixed: `strip_refine.py` lets walkers forget
  (`FORGET`), replays the lists and reports how often the component is awake; the builder stops if it never is. Depth 2 is also a weak
  test (floor 0.0093178 against 0.01018), so the first real test is unit `249`: the proxy X47 at depth 3 (0.00436–0.0045 without marks,
  floor 0.0032952), 113.2 M rows, awake in 99.3 % of the steps.
- **The sea of G⁺ closes exactly at depth 4** (unit `229`, 2026-12-25, 4.6 h): **an exact η = 0 certificate** for G⁺'s 135 classes (1 583
  windows, every known ground-state class and the whole core) inside the all-window product: G⁺'s cascade at depths 1–4 × D_6 (952 795
  states; the plain form, so a Lean export would need it again with the split form), window coupling, no memory. All 439 730 271 folded steps that lie on cycles of the sea were checked exactly (3 540 432 tight
  equations, rational solve, slack exactly 0). It says: a recurrent strip system that reads only G⁺'s windows has no excess, whatever its
  past contained, so every period-2 configuration with only G⁺'s windows has density ≤ ½. Before: the 69 only (unit `213`). What remains
  for the conjecture is the price of the windows outside G⁺. **Checked independently** (unit `250`: the unfolded product,
  `strip_bf_implicit.py` with `SEA_CLASSES`, every step reading G⁺'s windows, CERTIFIED after 213 sweeps); there is no Lean version yet.
- **Marked strips, first values** (2026-12-25). Depth 1, all windows (unit `251`): the unmarked control gives 0.0133769, equal to G⁺'s own
  windows, so there is nothing to gain there; with marks 0.0133736–0.0133780, as it must be (a check of the code: 22.5 M rows, D_6, two
  rounds). Proxy X47 at depth 3 (unit `249`, 113.2 M rows, 60 000 iterations, KKT 8·10⁻⁴): 0.00411–0.00491, not converged; the unmarked control
  read 0.00453–0.00517 at KKT 6.3·10⁻⁴ and settled at 0.00436–0.0045. Unit `252` continues from the checkpoint. A corrected depth-2 run on
  all windows would have at least 152 M rows; it waits for `252`.
- **New exact bound: η ≤ 13831/2²¹ = 0.006595135, density ≤ 0.503297567** (units `248`, `255`, 2026-12-25; every admissible window class).
  Skeleton: X's cascade (182 classes) at depths 1–4 truncated to the run lists `hpc/units/data/X47_d4_keep.npz` (grown by unit `244`),
  × split D_6, 225 979 states; window coupling. 200 000 iterations on 91.4 M rows (η 0.0065875 – 0.0066208, KKT 3.3·10⁻⁵), rounded to
  multiples of 2⁻²³ (2⁻³⁰ gives 0.006595518, the same up to the step of the bisection). Checked twice in integers: on all 91 371 338 edge orbits
  (`strip_implicit_cert.py`), and independently on the unfolded product, 23 547 010 vertices and 387 027 228 steps
  (`strip_bf_implicit.py`, CERTIFIED after 63 sweeps). Not a Lean theorem yet: the export is unit `253`, the kernel check unit `254`; the
  proved bound is still 0.504346788 (`period2_density_Bnd3`).
- **What the dual still violates: flip invariance of longer words** (2026-12-25; `csrc/orbit_defect.c`, `search/strip_split.py`). A row pair is
  the top pair of one strip and the bottom pair of the next, so in a configuration the law of a row-pair word is invariant under the
  vertical flip (after folding). φ(state, letter) enforces this only for (state, next letter). Unit `248`'s dual (η = 0.00659): defect
  0.0001 there, but **0.084 with one more column of memory** (sampled: 0.13, 0.21, 0.37, 0.58 with 1, 2, 4, 8 more columns, noise 0.06, 0.08,
  0.10, 0.16). It is concentrated: at depth 1 splitting 32 of 66 749 states separates 80 % of what two classes can separate, at
  depth 4 9 792 of 225 979 states 90 %. The loops `241`–`245` grew their lists by frequency, not by defect. New loop: read the exact
  two-step masses off the dual, split the states whose entries have opposite defects, lift the primal and dual point (both lifts are
  exact), solve on. Units `256` (from depth 1) and `257` (from `248`'s point).
- **Splitting works** (2026-12-25, all windows; primal value after each round, rows):

  | loop | start | 1 | 2 | 3 | 4 | 5 | 6 |
  |---|---|---|---|---|---|---|---|
  | `256`, from G⁺ at depth 1 | 0.013377 (4.9 M) | 0.012702 | 0.012126 | 0.011702 | 0.011015 | 0.010111 (5.9 M) | 0.009619 (6.8 M) |
  | `258`, from 256's round 5, more states per round | 0.010111 | 0.009558 (7.5 M) | running (10.3 M) | | | | |
  | `257`, from `248` | 0.006588 (91 M) | 0.00560–0.00564 (103 M) | running | | | | |

  At 5.9 M rows it passes G⁺'s full depth-2 cascade (0.01018, 14.7 M rows). Checked end to end on 256's round 5: exact bound
  η ≤ 5498121/2²⁹ = 0.010241048 on the folded graph, and CERTIFIED by the independent checker on the unfolded product (3.7 M vertices, 32.3 M
  steps), which with `SKEL_TABLE` also verifies that the table refines D_6 and rejects exactly what D_6 rejects.
- **Splitting, cost-aware loops** (2026-12-25; `GROW`: states ranked by separated defect per added row, a set relative growth per round; states
  that are their own mirror image are split too; primal values, all windows, KKT 1–3·10⁻⁵, no exact bounds):

  | unit | rows per round | values (rows) |
  |---|---|---|
  | `256`, later rounds, no cost ranking | | 0.00728 (13.0 M, r9), 0.00659 (17.7 M, r10); stopped |
  | `258`, later rounds | | 0.00691 (23.2 M), 0.00614 (36.6 M, r5); stopped |
  | `259`, from 256's start | +6 % | 0.01256 (r1), 0.00697 (8.1 M, r10), 0.00496 (14.5 M, r20), 0.00400 (23.2 M, r28), 0.00291 (44.3 M, r39); running |
  | `260`, from 256's round 10 | +12 % | 0.00564 (19.9 M), 0.00443 (25.1 M, r3), 0.00350 (35.5 M, r6), 0.00262 (56.4 M, r10), 0.00225 (71.1 M, r12); running |
  | `257`, `261`, from `248` | +8 % | 0.00559 (102.6 M), 0.00494 (121.1 M), 0.00424 (131.1 M); stopped, the depth-4 cascade is a poor start |

  Against the number of rows the last ten rounds follow rows^−0.50 (`259`) and rows^−0.63 (`260`), but e + C/rows fits them as an equally simple
  form with e = 0.0012–0.0017. **The data do not say whether the limit is 0.** Extrapolated by the power law, 539 M rows give 0.0006–0.0008.
- **New exact bound: η ≤ 2294597/2³⁰ = 0.002137010, density ≤ 0.501068505** (units `260`, `267`, 2026-12-25; every admissible window class).
  Unit `260`'s round 13 (243 327 states, 79 772 319 edge orbits; primal 0.002103, dual 0.002130): all edge orbits in integers, and CERTIFIED by the
  independent checker on the unfolded product after 58 sweeps, which also verifies that the table refines D_6 and rejects exactly what D_6 rejects. Before: 0.503297567
  with 91 M edge orbits.
  **In the form Lean needs** (unit `268`): `search/strip_table_split.py` takes the product of the table with D_6^up × D_6^down (275 862 states, +13 %, 80 086 739 edge
  orbits) and checks the condition of `ProdCert.stOK` for every state and letter. Rounded to 2⁻²³: **η ≤ 2247/2²⁰ = 0.002142906, density ≤ 0.501071453**,
  CERTIFIED independently (48 sweeps). `strip_lean_export3.py` now takes such tables (`SKEL_TABLE`; unit parameter `skel_table`); the state records were explicit
  data already, and the soundness proof reads only the two factor states of each state. Export: unit `269`. A Lean theorem since unit `271` (below).
- **Refinement on active rows only, and why its zero means nothing** (2026-12-25; `search/strip_active_refine.py`, unit `263`). In 259's round 21,
  100 k of 15.4 M rows carry 99.9 % of the dual mass, so the loop kept only the ~6 M rows with the least slack, split, solved, and dropped again.
  Restricted values: 0.00430, 0.00375, 0.00319, 0.00264, 0.00209, 0.00096, 0.00000 in 7 rounds (KKT 1.3–7·10⁻⁴; the primal limit of ±0.5 per
  round is active for 1 000–2 300 potentials in the last two). Dropped rows never came back, so these are lower bounds only. On all rows of
  the same automata (unit `265`): round 5's potentials hold only from **η ≈ 0.154**, against the restricted 0.0021; round 7's automaton has 539 M rows,
  of which 6.8 M were in its LP. The zero is therefore no evidence for η = 0. At round 5 the restricted dual, about 0.0017 on an automaton with 186 M
  rows, is above the 0.0012 that `260`'s trend gives at that size: splits ranked by active rows cost too many full rows.
  Unit `264`, the first form of this check, is void: these certificates carry no h, and the early stop meant for warm starts ended every trial
  after one sweep ("no bound found"). `strip_implicit_cert.py` now turns that stop off for cold starts. Unit `266` solves the full LP of round 7's automaton.
- **Full LP of the actively refined automaton** (unit `266`, 539 131 356 rows): 0.001567 (primal), 0.001626 (dual), KKT 5.9·10⁻⁵ after 30 000 iterations. `260` has
  0.00175 at 113 M rows and its trend gives 0.0006–0.0008 at 539 M. Splitting must see the cost and the violation on all rows.
- **Correction: three rows are enough in the limit.** Notes and status reports of 2026-12-25 said that a value stalling above 0 would show the limit of strip height 3
  to be positive. That is false: by `prop:thin` (Lean `Thin.tendsto_c2thin`) the three-row values converge to the largest density of an invariant measure on period-2
  orbits as the memory grows, since the top and bottom row pairs then have the same law and strips glue into a planar configuration. The
  limit is 0 if and only if the conjecture holds. The numbers therefore measure how fast the memory pays, and the open question is whether the value 0 is reached at finite memory.
- **Lean builds were starved by the shared file system** (2026-12-25). Every `lake build` runs `git diff` in each package and opens thousands of Mathlib files; the
  server gives about 2 300 opens/s at 15 ms. With two Lean units at once blocks took 2 500 s instead of 700 s, with seconds of CPU time. `lean-blocks` units
  have a new parameter `local`: the needed modules and the packages are copied to the node's own disk (48 s), built there, and finished modules copied back.
- **Lean accepts explicit automata** (units `269`, `270`, 2026-12-25). `StripRegular.Bnd5F_sound`, the soundness of the split automaton of `260`'s round 13, is proved
  (axioms propext, Classical.choice, Quot.sound). The first export stopped with a KeyError: `forbid_skeleton` numbers its states as they are first visited, and the
  converter and the proof generator visit them in different orders; the exporter now fixes the order and checks the stored states. On local disk a vertex block
  file takes 69 s (700 s and more over NFS). Unit `254` (0.503297567) was stopped after 207 of 797 block files, all good, in favour of `271`.
- **The new bound is a Lean theorem** (unit `271`, 2026-12-25): `StripRegular.period2_density_Bnd5`, every period-2 configuration has phase-averaged density
  at most ½ + 71904/2²⁶ = ½ + 2247/2²¹ = 0.501071453. All modules built (912 block files, 58 min with 48 jobs on local disk); axioms propext, Classical.choice,
  Quot.sound. The excess over ½ is a quarter of the one in `period2_density_Bnd3`, which took 3.9 h.
- **GPU failure** (2026-12-25, 07:11): GPU 0 of lh2500 reports "GPU requires reset" two minutes after unit `272` started on it; the cluster's health check drained
  the node. Unit `272` hung in its first round without an iteration and was cancelled at 08:06; it says nothing about larger steps. Unit `260` runs on another GPU and is not affected:
  0.001547 (142 M rows), 0.001459 (160 M), 0.001384 (179 M) in rounds 18–20, exponent −0.49 since round 17.
- **Exact bound from round 20: η ≤ 3003/2²¹ = 0.001431942, density ≤ 0.500715971** (2026-12-25; run on the CPUs of the interactive session while the node was drained). `260`'s round 20
  (435 746 states) × D_6^up × D_6^down = 469 057 states, potentials rounded to 2⁻²³, all 179 435 902 edge orbits in integers, start h = 0; CERTIFIED by the independent
  checker (56 196 287 vertices, 769 539 675 steps, 53 sweeps). In the form Lean needs, not yet exported. Not a Lean theorem.
- **Exact bound from round 24: η ≤ 9997/2²³ = 0.001191735, density ≤ 0.500595868** (2026-12-25; same steps, 21 min on 9 CPUs). 643 190 states with split D_6, 284 709 824 edge orbits in
  integers; CERTIFIED independently (85 562 297 vertices, 1 205 933 207 steps, 54 sweeps). `260` read 0.001298 (201 M rows), 0.001235 (226 M), 0.001168 (253 M), 0.001112 (284 M) in rounds 21–24 and was then
  stopped (its runner is paused inside the job), because the drained node takes no new job and its GPU was needed. Not a Lean theorem.
- **What the fake at round 20 is made of** (`csrc/orbit_sample.c`: walks of the dual lifted to strips of three rows; a sample, not a proof).
  (a) *Not strips that fail to extend.* Forbidden words of a row pair, per column: 5·10⁻⁵ for one further row (all of width ≥ 7, as D_6 requires), 2.2·10⁻⁴ for two rows, 2.3·10⁻⁴ for
  three rows (18 events only), against η = 1.4·10⁻³. At depth 3 without splits 18.7 % of the mass failed at two rows. Longer or taller pruning is therefore closed as a main route.
  (b) *A sea with defects.* 4.9 % of the windows lie outside G⁺ (8.3 % outside the core), 12 433 different ones, 208 of them carry half of that mass; the share was between 0.049 and 0.065 in the eight rounds measured (1, 4, 7, 10, 13, 16, 18, 20).
  (c) *The excess per outside window* M = η / share: 0.109, 0.062, 0.053, 0.042, 0.036, 0.033, 0.030, 0.028 at 20, 28, 40, 56, 80, 113, 142, 179 M rows. The sea of G⁺ alone has value 0 at
  finite memory (`229`), so η = 0 needs M ≤ 0 with that memory. On tori genuine configurations have M ≤ −0.05 (O.1, small tori only), so M can cross 0 at finite memory; the present
  rate (M + 0.05 ~ rows^−0.11 since round 13) would need of the order of 10¹⁰ rows. Splitting alone will not get there at this rate.
  (d) *The sea is nearly closed by the splits alone.* The LP of round 20's automaton on G⁺'s windows only (5 277 165 rows, on CPUs, started from round 20's point) read 0.00019 (dual; primal −2·10⁻⁵,
  KKT 2.1·10⁻⁴) after 2 752 iterations, when it was stopped, still falling: at most about 0.0002 of the 0.00138, and compatible with 0. The rest is in the strips that use outside windows, so new
  memory should go to the defects, not to the depth of the G⁺ cascade.
- **Deep memory on one row pair only: sound, but useless** (2026-12-25; `search/strip_onesided.py`, `csrc/pair_orbits.c`). Averaging the certificate inequality over a configuration and its
  vertical flip needs only that the potentials of the two row pairs of a strip cancel in that average, so the top pair may run in a deep automaton and the bottom pair in a coarse one; the rows
  then grow with the number of states, not of pairs. On G⁺'s windows (automata of `260`): base on both sides 0.01339 (the known value, the control), round 1 on both sides 0.00357–0.00360 with
  378 k folded rows, round 1 on top and base below **0.01093** (261 k), round 4 on top 0.0109. The gain needs the memory of both row pairs jointly. (Moderate memory on both sides plus a deeper top was
  not converged when stopped.) Without any joint vertex the relaxation gains nothing at all: the chain on the coarse states is already flip-invariant.
  On the same windows round 8 on both sides is at most 0.0002 (dual, KKT 2.7·10⁻⁴) with 1.25 M rows: the splits close the sea early.
- **D_6 is a poor use of rows; weak pruning, splits and chosen words do better** (2026-12-25; all windows, depth 1, G⁺'s cascade; floating values; runs in `$RUNS/local-weak-pruning`).
  Base problem: 642 694 rows without pruning, 637 964 with D_4, 1 379 544 with D_5, 4 935 814 with D_6; values 0.01860, 0.01663, about 0.0140 (KKT 3·10⁻⁴), 0.01338. The split loop from D_4
  reads 0.01276 at 1.03 M rows, 0.01040 at 2.18 M, 0.00883 at 3.86 M, 0.00803 at 5.93 M; from D_6 (`256`) 0.01270 at 5.0 M, 0.01011 at 5.9 M, 0.00876 at 7.9 M, 0.00804 at 10.0 M.
  So the saving is 5 × at first and 1.7 × at 0.008.
  *Why it shrinks:* the dual of D_4's round 13 uses row-pair words that cannot be continued, 0.0011 per column (one row) and 0.0023 (two rows), and they are few: 500 words carry 80 % of the first kind.
  `search/strip_words.py` forbids just the words that sampled strips of the dual use (`csrc/orbit_sample.c`; any width, one to three rows; every word checked again in Python). From round 13
  (3.86 M rows, 0.00883): 416 words (counted with their images) give 0.00825 at 4.47 M rows, 1 448 words 0.00796 at 5.50 M; splits alone 0.00854 at 4.46 M and 0.00803 at 5.93 M. Exponents of value against
  rows: words 0.46 and 0.30, splits 0.23. The loop with small doses of both (`mix`: +8 % by splits, at most 100 words a round) reads 0.00770 at 5.31 M rows, 0.00687 at 7.32 M, 0.00570 at 10.8 M,
  0.00482 at 15.4 M, 0.00421 at 21.0 M, 0.00387 at 23.3 M; `260` had 0.0049 at 22.4 M, 0.0044 at 25.1 M, 0.0040 at 28.2 M and 0.0033 at 39.9 M. The lead is about 1.2 × in rows there and shrinking.
  For Lean this needs a new soundness argument for the reject table: a finite list of words, each with no continuation by k ≤ 3 rows, instead of D_6.
- **What single splits are worth, and why choosing them better does not help much** (2026-12-25; `search/strip_split_gain.py`). Weak duality with the old dual, lifted to the split automaton,
  bounds the drop of η by a sum over the split states, the credit of each. In `260`'s rounds 2, 9 and 20 (20, 45, 159 M rows) half of the credit sits on 5, 5 and 4 % of the added rows, 80 % on 17, 27 and
  25 %; neither defect, nor mass, nor cost of a split predicts its credit per defect. A loop that splits by +60 %, solves roughly, keeps the splits with 85 % of the credit and then solves (`trial`,
  with words) should therefore have been far cheaper. It was not: 0.00998 at 2.02 M rows, 0.00812 at 4.18 M, 0.00769 at 4.90 M, 0.00694 at 7.76 M, 0.0065 at 9.30 M (KKT 8·10⁻⁵), on `mix`'s curve or slightly above.
  The credit is an upper bound taken one split at a time, and what a split does not earn now is needed later. Three ways to choose the memory give nearly the same value at the same rows, so the curve seems to
  belong to the problem, not to the heuristic.
- **Two unit tests failed inside SLURM jobs only** (`test_units.py`): they script the time left, and the runner asks once more when `SLURM_JOB_END_TIME` is set. `tests/conftest.py` now removes the job variables for the session.
- **Splitting on X = G⁺ + 47 outside classes, 45 rounds** (2026-12-25; `hpc/tools/start.sh`, D_4, splits + words, 2 327 windows). 0.01348 at 0.05 M rows, 0.00963 at 0.15 M, 0.00527 at 0.56 M, 0.00395 at 1.05 M,
  0.00266 at 2.00 M, 0.00219 at 2.48 M, 0.00203 at 3.14 M, 0.00175 at 4.56 M, 0.00150 at 5.21 M (dual 0.00151). Exponent 0.37 (rounds 4–12), 0.45, 0.66 (20–32), 0.47 (30–44): a square-root law as on all windows, no
  sign of reaching 0 by splits at this size. On G⁺'s windows alone the table of round 44 gives at most 0.0004 (3·10⁻⁵ primal, 3.7·10⁻⁴ dual, not converged), so at least three quarters of the excess need defects, although
  X's fake spends 38 % of its columns more than 64 columns away from one. The run was set up as the test whether defects allow an exact 0; unit `239` had already come much closer to that
  answer (X's own cascade at depth 4: primal 1.4·10⁻⁵, dual 6.5·10⁻⁴, still falling), with 480 M rows. The sizes differ by a factor 92, and the square-root law of the splits would give 0.00016 at 480 M rows, so this does **not** show that the cascade is the better memory. `239` is being continued
  from its checkpoint with a primal weight of 5·10⁻⁵ instead of 10⁻⁵ (`$RUNS/local-X47-d4`).
  The first 1 500 iterations moved nothing (dual 6.7·10⁻⁴, no restart yet).
- **Sizes with X's cascade × D_6** (2026-12-25, rows folded). Depth 2: X 2.19 M, G⁺ + 216 classes 5.81 M, all windows 37.05 M. Depth 3: X 36.9 M, G⁺ + 216 84.9 M. Depth 4: X 479.7 M. A solve takes about 125 bytes a row
  on the GPU in double precision (60 GB for 479.7 M rows), so all windows at depth 4 (≈ 6·10⁹ rows) need about 400 GB in single precision: four H200s, not one. 
- **Splits need about 15 times fewer rows than the cascade, on X** (2026-12-25; `$RUNS/local-Xcascade-d3`). X with its own cascade at depth 3 (36.9 M rows, 30 000 iterations, KKT 7.5·10⁻⁴): between 0.0019 and 0.0027;
  the splits passed 0.0027 at 2.0 M rows and 0.0019 at 3.8 M. The primal figure rose from 0.0004 (KKT 3.7·10⁻³) to 0.0019 while the dual one fell from 0.0041 to 0.0027. So the 1.4·10⁻⁵ of unit `239`, at a similar stage, is no evidence
  that X closes at depth 4: its value is only known to be below about 7·10⁻⁴. Continuing `239` with a primal weight of 5·10⁻⁵ made the dual figure worse (6.7 → 7.3·10⁻⁴ in 3 300 iterations, no restart); stopped, the original checkpoint is untouched.
  G⁺ + 216 at depth 3 was stopped after 9 000 iterations without a result (KKT 8·10⁻³). Sizes of G⁺ with its own cascade: 0.60 M (depth 2), 10.9 M (depth 3, value 0.0032952). 
- **Calibration: splits on G⁺ alone, where 0 is reached at depth 4** (2026-12-25; `$RUNS/local-weak-pruning/Gplus`, D_4 + splits + words, 40 rounds, KKT mostly 2·10⁻⁶). 0.01347 at 0.03 M rows, 0.00841 at 0.09 M, 0.00527 at 0.19 M,
  0.00446 at 0.27 M, 0.00324 at 0.35 M, 0.00288 at 0.65 M, 0.00277 at 0.90 M, **0.00277 still at 1.37 M**, 0.00248 at 1.42 M, 0.00238 at 1.54 M. Against G⁺'s own cascade: depth 3 has 0.0032952 with 10.9 M rows, the splits with about 0.34 M (a factor 32);
  depth 4 has 0 with 147.6 M rows; the splits are at 0.0024 with 1.5 M. So long plateaus occur also where 0 is reachable at finite memory: a plateau on X or on all windows says nothing about the limit.
- **X's excess: the background closes, the defects do not (yet)** (2026-12-25; `hpc/tools/seawarm.sh`: the table of a round of the loop on X, solved on G⁺'s windows alone, started from that round's own point; 60 000 iterations).

  | round on X | rows on X / on G⁺ | X | G⁺ alone | difference |
  |---|---|---|---|---|
  | 30 | 2.00 M / 1.26 M | 0.00266 | 0.00198 | 0.0007 |
  | 38 | 3.14 M / 2.01 M | 0.00203 | 0.00102–0.00106 | 0.0010 |
  | 45 | 5.21 M / 3.28 M | 0.00150 | 0.00038–0.00045 | 0.0011 |

  The figure "at most 0.0004" given above for round 44 came from a point with KKT 3·10⁻⁴ and was no upper bound (a dual point that is not feasible bounds nothing); the same caveat holds for the "≤ 0.0002" of `260`'s rounds 8 and 20 on G⁺.
  The background falls faster than X's value and may reach 0 at a few times 10⁶ rows, against 147.6 M rows of G⁺'s own cascade; the memory grown on X serves G⁺ better than the one grown on G⁺ alone (0.0024 at 1.54 M rows).
  What the outside windows add does not shrink over these rounds. The loop on X continues from round 45.
  Its rounds grow by 8 % whatever growth is allowed: the splits taken (3 388 orbits; 15 103 more are solver noise on 0.7 % of the mass, add no state and cost nothing) resolve 99 % of all flip defect visible with one more column.
  There the size of a round is set by the defect, not by `GROW`; to go faster, split twice between solves.
- **X falls faster beyond 5 M rows** (2026-12-25, rounds 46–54, KKT 1–4·10⁻⁵): 0.00141 at 5.61 M rows, 0.00130 at 5.91 M, 0.00109–0.00113 at 6.87 M, 0.00102–0.00104 at 8.37 M, 0.00091–0.00095 at 9.68 M, 0.00087 at 12.30 M, 0.00081–0.00083 at 12.66 M,
  0.00078 at 16.24 M, **0.00053–0.00056 at 16.46 M**. `260` had 0.0011 at 284 M rows on all windows, X at 6.9 M. From round 30 on a power law with a *negative* limit fits better than one with limit 0 (residuals 0.035 at −0.001, 0.073 at 0, 0.183 at +0.0004),
  which is how a value that reaches 0 at finite memory looks; weak evidence, no proof.
- **Most of a round's growth was wasted: the first 2 % of added rows hold nearly all of the separable mass.** On X after round 52: 92 % of it at +2 % rows, 96 % at +10 %, 99 % only at +28 %; after round 54: 97 %, 98.5 %, +16 %. The rounds that took +28 % gained little (12.66 → 16.24 M rows: 0.00082 → 0.00078), those with
  +1–3 % much. From round 55 growth is capped at 3 % (round 55 uncapped, 19.06 M rows, was stopped). On all windows (`260`, round 24) the first 2 % hold 41 %, +10 % 62 %, against the 12 % steps used there: smaller steps should pay there too.
- **X with growth capped at 3 %: the excess collapses** (2026-12-25, 20 000 iterations a round, numerical): 0.00050–0.00052 at 16.96 M rows (round 55), 0.00049–0.00051 at 17.47 M, 0.00044–0.00045 at 18.00 M, 0.00028–0.00038 at 18.55 M (KKT 9·10⁻⁵), **0.00022–0.00027 at 19.10 M (round 59)**.
  The table of round 59 (467 566 states) gives 12.3 M rows on G⁺, 47.9 M on G⁺ + 216 classes and 269.5 M on all windows, fewer than `260`'s round 24 (284 M). So a second route is open: close a small window set, carry its table to a larger set, split on, and so up to all windows.
  Then a plateau again: 0.00021–0.00024 at 19.68 M (60), 0.00020–0.00022 at 20.28 M, 0.00019–0.00020 at 20.89 M, 0.00017 at 21.52 M (63, KKT 1·10⁻⁴). Not 0 so far.
- **Memory grown on X does not serve windows outside X** (2026-12-25; `hpc/tools/ext.sh`, new option `WARM_GROW` of `search/strip_implicit_lp.py`: start on a larger window set from the point of a smaller one). The tables of early rounds of the loop on X, KKT 1–11·10⁻⁵:

  | table of round | G⁺ | X | G⁺ + 216 | all windows |
  |---|---|---|---|---|
  | 4 (0.08 M rows on X) | 0.0116 | 0.0116 | 0.0129 (0.18 M) | 0.0141 (0.94 M) |
  | 8 (0.19 M) | 0.0087 | 0.0088 | 0.0113 (0.43 M) | – |
  | 12 (0.42 M) | 0.0060 | 0.0062 | 0.0101 (0.97 M) | – |

  The gap between X and G⁺ + 216 grows, 0.0013 → 0.0025 → 0.0039. So "close a small set, then carry its table over" is no shortcut: the memory has to be grown on the windows it is meant for. Test running: 3 % steps on all windows, from round 8 of the loop
  `D4` (1.89 M rows, 0.01115), against its 15 % steps (0.0095 at 2.91 M, 0.0088 at 3.86 M, 0.0080 at 5.93 M). G⁺ + 216 with the table of round 63 (54.9 M rows) did not converge in 20 000 iterations (KKT 2·10⁻²): no value.
- **Small steps gain nothing on all windows** (2026-12-25, loop `D4g3`, 44 rounds of 3 %): 0.00880 at 3.40 M rows, 0.00840 at 4.56 M, 0.00824 at 5.28 M, 0.00805 at 5.94 M, 0.00780 at 6.88 M. Ahead of the 15 % steps at 3.4 M (0.0092), level with them at 5.9 M.
  So the faster fall on X after round 54 is not explained by the step size, and the separable mass of a split says little about its worth on all windows.
- **All windows need 18 to 31 times the rows of X for the same value** (2026-12-25; interpolated between rounds; all windows: `mix` above 0.0039, `260` below):

  | excess | 0.0062 | 0.0048 | 0.0040 | 0.0035 | 0.0028 | 0.0021 | 0.00165 | 0.0014 | 0.00112 |
  |---|---|---|---|---|---|---|---|---|---|
  | X, M rows | 0.42 | 0.85 | 1.02 | 1.39 | 1.88 | 3.09 | 4.76 | 5.65 | 6.80 |
  | all, M rows | 9.5 | 15.6 | 22.4 | 35.5 | 51 | 80 | 125 | 174 | 279 |
  | ratio | 22 | 18 | 22 | 26 | 27 | 26 | 26 | 31 | 41 |

  X leaves the square-root law near 6 M rows. If the ratio stays at 25–40, all windows leave it near 0.2–0.3·10⁹ rows and reach X's 0.00017 (21.5 M) at 0.5–0.9·10⁹: one or two H200s in double precision (125 bytes a row). An extrapolation, not a result. Unit `276` tests it.
- **X at the end of the day** (2026-12-25; the GPU job ended at 16:32): 0.00017 at 22.18 M rows (round 64, KKT 1.6·10⁻⁵), 0.00014–0.00017 at 22.85 M, 0.00014–0.00016 at 23.54 M (66, KKT 8·10⁻⁵). Falling slowly, not 0. To go on: `hpc/tools/mix.sh $RUNS/local-weak-pruning/X47 0.03 0.35 80 90`
  with `BC=hpc/units/data/Gplus_dualX47.json TOL=5e-6 MAXIT=20000 LOG2CAP=26` (remove the file `stop` first); at 0, `hpc/tools/exact0.sh`.
- **X, last round** (67): 0.00012–0.00015 at 24.26 M rows (KKT 6.7·10⁻⁵, 20 000 iterations). Not 0.
- **Letter memory is almost free once the splits are deep, and it pays** (2026-12-25; `with_letters` in `search/strip_mirror.py`, `LETTERS=n` in `search/strip_split.py`). A vertex of the product graph knows the last two columns, so letting every
  state also know the last n letters multiplies the states but hardly the rows. Rows, and values where solved (numerical; started from the round's own point):

  | table | rows | 3 letters | 4 letters | 5 letters | 6 letters |
  |---|---|---|---|---|---|
  | X, round 8 | 0.185 M (0.00881) | 0.191 M (0.00867–0.00868) | 0.235 M (0.00800–0.00803) | 0.388 M | |
  | X, round 20 | 1.05 M (0.00395) | 0.00378–0.00382 | | | |
  | X, round 26 | 1.62 M (0.00303) | 1.628 M (0.0027–0.0028, KKT 1.3·10⁻⁴) | 1.70 M (**0.00212–0.00216**, KKT 4.3·10⁻⁵; exact ≤ 0.002236) | 1.94 M | |
  | X, round 45 | 5.21 M (0.00150) | 5.22 M | 5.34 M (0.00085 / 0.00103, KKT 1.8·10⁻⁴, not converged; exact ≤ 0.00151) | | |
  | X, round 67 | 24.26 M (0.00012–0.00015) | | 24.58 M | 25.40 M | 27.31 M |
  | all windows, `mix` round 13 | 23.34 M (0.00387) | 24.02 M | 32.46 M | | |
  | all windows, `260` round 24 | 284.7 M (0.00111) | | **298.8 M** | 397.6 M | |

  The splitting loop reached 0.0021 on X only at about 3 M rows. **Exact at round 26**: the bound from the potentials is 18755/2²³ = 0.002236 with 4 letters (1.70 M rows) against 105193/2²⁵ = 0.003135 without (1.62 M), 29 % lower. **Not shown at round 45**: the run with 4 letters did not converge on CPUs (8 000 iterations, the two sides not closing, neither of them a bound), and the exact
  upper bound from its potentials is 25333/2²⁴ = 0.001510, against 12907/2²³ = 0.001539 without the letters (`strip_implicit_cert.py`). The run at round 26 read 0.00212 / 0.00216 at KKT 4.3·10⁻⁵ (8 000 iterations).
  At round 8, where the letters cost 27 % more rows, they are no better than splits. The splits are ranked by the mass that one more step of memory separates; a likely reading (not tested)
  is that they miss what only shows after two or more further steps. The gain on all windows has not been measured: an attempt at `mix`'s round 13 (32.5 M rows) was too slow on CPUs. Unit `277` measures it at 284.7 → 298.8 M rows and then goes on splitting
  (it replaces `276`, which was cancelled before it started); unit `278` tries X with 5 and 6 letters. It is plain memory, so exact certificates and the Lean form need nothing new.
- **Mirror coupling: a small gain** (2026-12-25; `search/strip_mirror.py`, options `MIRROR`, `MIRROR3` of `search/strip_implicit_lp.py`, off by default). Averaged with its mirror image a pattern reads every word as often as the reversed word, so
  r(w) − r(reversed w) may be added for every word w. The window coupling contains this for 3 columns. The fakes break it from 4 columns on (total variation between the law of row-pair words and of their reversals, sampling noise in brackets; X, round 44:
  4 letters 0.005 (0.002), 5: 0.020 (0.003), 6: 0.044 (0.003), 8: 0.110 (0.007)). Whole strips, words of n columns, with the same automaton with and without the terms: X round 8, n = 4: 0.00867–0.00868 → 0.00836–0.00838; n = 5: 0.00800–0.00803 → 0.00749;
  round 12, n = 4: 0.00607–0.00612 → 0.00599–0.00600. Two parallel split loops: 0.00780 → 0.00755–0.00764 at 0.24 M rows, 0.00722–0.00728 → 0.00685–0.00689 at 0.30 M. So 2–7 %. Round 26: 0.0024–0.0025 with, 0.0027–0.0028 without, both not converged.
  A first reading of 20 % at round 26 was wrong: most of it came from the 3 letters of memory that the test needs, as the control without the terms showed. Not used for now, since Lean would need a new averaging lemma. Tests: the terms cancel on
  random words and strips with their mirror images, also for memory of varying length (`tests/test_strip_mirror.py`).
- **Lean export of density ≤ 0.500595868** (unit `273`, run in the interactive session: 865 s on 9 threads): 113 shards, 2 820 block files, 3.75 GB of source, 643 190 states in the product check. Not kernel-checked yet. Queued for the return of lh2500: `274` (test of the export),
  `275` (full check, starts only if `274` succeeds), `276` (all windows to 10⁹ rows; later replaced by `277`).
- **Starting points across window sets** now have a test (`tests/test_strip_warm.py`). It found that without `WARM_EDGES` the point's automaton was rebuilt on the new window set; it is now rebuilt on the point's own. All runs above gave `WARM_EDGES`.
- **Merging states again would save little**: with φ of `260`'s round 17 rounded to a grid of 0.1 the coarsest automaton that respects it has 270 452 of 338 714 states,
  with 0.03 311 953 (D_6 alone: 34 795). Not pursued.
- **Active-set solves** (`search/strip_active_lp.py`, unit `262`): the first test, with 361 k rows, was unbounded; with 5 of 9.1 M rows the
  restricted optimum of 259's round 12 held on all rows at +2·10⁻⁵ (0.006206, KKT 3·10⁻⁵; full solve 0.006230), but took 109 s against 43 s. Not used.
- **Marked strips, closed for now**: unit `252` read 0.00406–0.00453 (KKT 4.7·10⁻⁴, 99 648 iterations) when it was stopped, against 0.00436–0.0045
  without marks: a gain of at most a few 10⁻⁴ for 8 times the rows. Splitting is far cheaper.
- **Exact bounds can go to the Lean export**: `XD_OUT=` of `search/strip_implicit_cert.py` writes the certificate in the export's format;
  `strip_bf_implicit.py` certified a converted depth-1 certificate (η = 14375035/2³⁰ on G⁺'s windows, split D_6) independently.
- **Two bugs found on the way.** (a) The product of the skeleton and the one-row automaton overflowed 32-bit keys from depth 3 on; the
  symmetry check of the skeleton maps caught it, and the product now checks itself. No reported value used it. (b) The solver's primal weight
  collapsed in the first restarts (to 10⁻⁶ at depth 3) and needed tens of thousands of iterations to recover. `OMEGA0`, `OMEGA_MIN`
  (start and floor) fix this.
- **What an outside window can pay for** (`MARGIN`, unit `226`; depth 1, D_5, dominoes): the largest μ such that
  χ + μ·[window outside G⁺] has a certificate is 0.0226 at η = 0.0133782 and 0.0461 at η = 0.02. On G⁺ with T = the core: 0.0133780
  at depth 1; at depth 2 0.00008 at η = 0.0088068.
- **Coarser domino states cost most of the gain**: with α, β split into a function of (state, letters) and one of the window, G⁺ at
  depth 1 has 0.0134339 (full 0.0133779, window coupling 0.0134401), the 69 at depth 2 0.0091531 (full 0.0087703).
- **The deepest component cannot follow the core only**: with the depth-2 component of the 69 in G⁺'s cascade the value at
  depth 2 is 0.0101351 on G⁺ and on the 69 (against 0.0088067 and 0.0087703).

- **Size.** All windows with G⁺'s cascade and D_6: 54.3 M cycle edges at depth 2, 528 M at depth 3. Depth 4 would have about
  5·10⁹, too many to store as one LP on this node.
- **Two ways to shrink the skeleton that fail.** (a) The 69's cascade at full depth × G⁺'s at a smaller one: at depth 3 on
  G⁺, 69(3) × G⁺(2) has 70 M edges against 43 M for G⁺(3); at depth 2, 69(2) × G⁺(1) gives 0.0101355 against 0.0088067.
  (b) Starting the depth-j component only after the previous one has survived L columns: the product on G⁺ at depth 2 grows
  (392 k, 450 k, 605 k and 1.24 M vertices for L = 0, 2, 4, 8), since every deep state is also reached by long runs.
- **Domino LP, lighter form**: with the symmetries folded, γ = M(orbit) + c(D) − c(hD) on strips and M(orbit) + e(D′) − e(vD′)
  on vertical dominoes, so 8 and 5 entries per row instead of 6 and 19 (same optima in five tests). The exact bound now
  starts from the LP's own u and is checked step by step.
- **Factors on G⁺ with the 69's cascade, depth 3, D_6** (unit `217`): dominoes 0.0045332, 6:3:run1 0.0038881, both
  0.0033386.
- **Slope of G's windows** (unit `203`, depth 3, D_6, T = the 69, M = 50): V(1/50) = 0.0045077 with η = 0.0043120,
  λ = 0.0098 (KKT 1.5·10⁻⁶). The other jobs of the unit were dropped in favour of `212`/`213`.
- **O.1** (`search/genuine_slope_sat.py`, T = G⁺): exact on 4 × 4 (best ratio −1/7) and 4 × 6 (−1/8); 6 × 8 gives
  −0.05 again (Σχ = −2, 40 outside windows). Batch over 111 tori of 24 to 108 cells (sheared ones included, 40 min per query;
  `results/genuine-slope-tori/queries.jsonl`): Σχ ≥ 0 with an outside window is excluded on 30 tori and undecided on 81; Σχ ≥ −1 with
  20 outside windows the same; Σχ ≥ −2 with 40 is realized on 6 × 8 and on 5 × 14, excluded on 18. No torus beats −0.05 and none
  reaches Σχ = 0 with an outside window. Stopped, since the larger tori only time out.
- **The depth-3 bound is a Lean theorem** (unit `205`): `StripRegular.period2_density_Bnd3`, every period-2 configuration has
  phase-averaged density at most ½ + 72927/2²⁴ = 0.504346788. All modules built (3.9 h with 24 jobs, blocks 500–990 s and up to
  15.2 GB each), axioms [propext, Classical.choice, Quot.sound]. Before: 0.506330520.

### Letters inside the split loop: X = G⁺ + 47 classes reaches 0 (2026-12-25, night; one V100, `hpc/tools/mixl.sh`)

- **Set-up.** `mix.sh`'s loop on X from the D_4 base problem (splits up to +25 % rows, words from the dual), but every split also gives all states the last n letters:
  n = 3 from the start, 4 from 0.4 M rows, 5 from 3 M. The runs of the H200 node are not visible from this one, so the loop started from nothing. Files in
  `/scratch/maom_root/maom/$USER/gol-density/runs/gl-X47-letters` (Great Lakes scratch).
- **Values** (primal; floating, KKT ≤ 10⁻⁵ unless noted) against the loop without letters:

  | excess | 0.0062 | 0.00264 | 0.0020 | 0.0015 | 0.00107 | 0 |
  |---|---|---|---|---|---|---|
  | without letters, M rows | 0.42 | 2.0 | 3.14 | 5.21 | ≈ 7–8 | not reached (0.00012–0.00015 at 24.26) |
  | letters in the loop, M rows | 0.34 | 1.13 | 1.68 | 3.07 | 3.90 | **4.92** (−1.0·10⁻⁵ / −1.8·10⁻⁵), 5.74 (8·10⁻⁸ / 1·10⁻⁶) |

  In between: 0.00029–0.00034 at 4.10 M rows (KKT 5·10⁻⁵, iteration limit). The end is a collapse, not a power law: 0.00107 → 0.0003 → 0 with 26 % more rows.
- **Exact bound on X** (`hpc/tools/exbound.sh`, round 38): **η ≤ 1881/2²⁶ = 0.000028029, density ≤ 0.500014015** for every period-2 configuration whose windows lie in X's classes;
  all 5 737 435 edge orbits in integers.
- **Is the table sound?** Checked because a wrong table could fake a 0. (a) `search/strip_table_genuine.py`: 35 096 period-1 and period-2 configurations from random soups on tori, 3 160 736 row pairs read
  in both directions, from both sides and in both orders of the generations: none rejected. (b) `search/strip_words_recheck.py`: all 30 forbidden words of the loop (up to the flip) confirmed by a second, separately
  written search (4 by one row, 24 by two, 2 by three).
- **The bound is certified independently** (`search/strip_bf_implicit.py`: 4 529 376 vertices, 23 021 654 step edges, 73 sweeps). The checker had accepted only tables that reject what D_w rejects, and the loops with
  chosen words (`mix.sh`, `mixl.sh`) reject more. It now takes the words (`TABLE_FORBID=4 TABLE_WORDS='dir/split*.npz'`), checks each one again itself, builds D_4 × "none of the words" and demands that the table
  rejects exactly what that rejects; without the word list it refuses this table (control). `exbound.sh` writes D_6 into its file by default; for these loops call it with `FORBID=4`.
- **X is closed: exact η = 0** (`hpc/tools/exact0.sh` on round 38, 21 min on the V100 node). Density ≤ ½ for every period-2 configuration whose pair windows lie in the 182 classes of X = G⁺ + 47
  (`hpc/units/data/Gplus_dualX47.json`). Centre LP: 5 400 207 folded rows, 349 s; 308 425 tight steps, rank 148 027, common denominator 2²⁶; all 20 541 665 step edges on cycles checked in integers by the maker.
  **CERTIFIED by the independent checker** (4 529 376 vertices, all 23 021 654 step edges, 124 sweeps; the coupling sums to 0 on all 318 D4 orbits; table = D_4 × the 60 words, each word checked again).
  Files: `results/strip-X47-letters-exact` (certificate, table, words, logs; the certificate numbers the states as first visited: `search/strip_table_renumber.py`). Not in Lean.
  All 47 outside classes lie outside the 165-class sector, and 30 of the 165 are not in X: neither sector contains the other. This is the first closed set with classes outside the 165 that an all-window dual asked for.
  It also answers whether defects can be priced at finite memory: for these 47 classes, yes, at 5 M rows, where X's own cascade at depth 4 (480 M rows) was undecided.
- **All windows, letters in the loop** (`gl-all-letters`, V100, KKT ≤ 10⁻⁵ unless noted). With 3 letters: 0.00936 at 2.74 M rows, 0.0082 at 4.32 M (KKT 2·10⁻⁵), 0.00678 at 6.60 M, 0.00629 at 8.09 M: about 10 % fewer rows than `mix`
  (0.00687 at 7.32 M, 0.00570 at 10.8 M). The fourth letter for every state costs +75 % rows there (X: about +10 % at the same excess) and gives 0.00553 at 16.4 M: **worse** than `mix` (0.00482 at 15.4 M).
- **Selective letters do not help either** (`LETTER_SHARE=0.9` of `search/strip_split.py`: only states with 90 % of the dual's mass know 4 letters, the others 2; sound for any choice, test in `tests/test_strip_mirror.py`). From the same round 14:
  0.00574 at 12.3 M rows, 0.00506 at 18.3 M, against `mix`'s 0.0057 at 10.8 M and 0.0048 at 15.4 M. The heavy states change from round to round, so letters are paid for again each time.
- **But the letters pay off a few rounds later, on all windows too.** Four letters in every state, then splits only (+12 % a round, from the 16.4 M rows above): 0.00492 at 18.8 M rows, 0.00428 at 21.4 M (KKT 2·10⁻⁵), 0.00391 at 24.5 M,
  **0.00355 at 27.9 M**, against 0.0042 at 21.0 M, 0.0039 at 23.3 M and 0.0035 at 35.5 M without. Exponent 0.7–0.8 (without letters 0.5–0.6). On X it was the same: no gain in the round that adds the letter, then a fall with exponent above 1.
  A test of a new kind of memory must therefore run several split rounds before it is judged. (The selective version was stopped after two rounds, so it is not ruled out by this measure.)
- Further rounds on all windows: 0.00319 at 31.8 M, 0.00285 at 36.2 M (KKT 1.5·10⁻⁵), 0.00257 at 41.2 M, 0.00231 at 46.8 M (2·10⁻⁵), 0.00212 at 53.0 M (1.5·10⁻⁵), 0.00195 at 59.9 M. Without letters 0.0021 took 80 M: 1.5 × fewer rows. Exponent 0.83 at 47 M, then 0.7 in the last two rounds.
  A fifth letter costs 2.3 × the rows here (round 24: 53.0 → 122.7 M), against 1.1 × on X.
- **The X sector is a Lean theorem** (2026-12-26, unit `280`, 330 modules, none failed, 01:40; then the three modules of the sector form): `StripRegular.X47s_sector_density_half`, density ≤ ½ for every period-2 configuration whose pair windows all lie in the 182 classes;
  axioms propext, Classical.choice, Quot.sound. The class list in the theorem was compared with `Gplus_dualX47.json`: equal.
- `search/strip_letter_loop.py` is the loop as one restartable program (unit `281`, all windows with five letters on an H200, from the last round of this run). Tested on X for two rounds.
- **X's closed table carries over to more windows, partly** (2026-12-26). The table of round 38 (825 517 states, exact 0 on X's 182 classes), without a new state, on
  - X ∪ the 165-class sector (212 classes, `X47_union_165.json`, 9.05 M rows): **−9·10⁻⁶ / −14·10⁻⁶ at KKT 5·10⁻⁶, that is 0**. **Exact: η = 0** (`hpc/tools/exact0.sh`, 25 min on the V100; 308 425 tight steps, denominator 2²⁶), and CERTIFIED by `strip_bf_implicit.py` (5 581 326 vertices, 31 987 900 step edges, 92 sweeps). Files: `results/strip-X47-union-165-exact`, table in `results/strip-X47-letters-exact`;
  - G⁺ + 216 ∪ the 165 (379 classes, `X216_union_165.json`, 20.8 M rows): about 0.0011 from above, 0.0005 from below after 20 000 iterations (KKT 6·10⁻⁴), so not 0. All windows with the letters loop read 0.0018 at 67.6 M rows (round 26, KKT 1.6·10⁻⁵).
  - All 3 103 classes: 177.9 M rows, too many for 16 GB, not run.

  The letters loop on the 379 classes from this point (start 0.00115 / 0.00089 at KKT 2.6·10⁻⁴): 0.00068 / 0.00058 at 23.4 M rows (10⁻⁴), 0.00032 at 26.3 M (1.1·10⁻⁵), 0.00020 at 29.5 M (10⁻⁵), 0.00014 / 0.00015 at 33.1 M (1.2·10⁻⁵), 0.00009 / 0.00011 at 37.2 M (1.7·10⁻⁵, not converged). Round 6, one step of 28 % (the allocation ends at 07:50): 0.00002 / 0.000045 at 48.1 M rows (KKT 2.5·10⁻⁵, the two sides not closed), so close to 0 but not shown to be 0. Round 7 (28 %): 0.000009 / 0.000026 at 62.2 M rows (1.7·10⁻⁵); after 11 000 more iterations 0.000008 / 0.000025 (1.7·10⁻⁵), so probably a small positive value, not 0. No exact certificate was tried to the end. Saved in `runs/u379-seed` (not in git).
  Few chosen words are found from round 3 on (2–14 samples a round): what is left is memory, not non-extendable words. Round 5's table on all windows: 272.6 M rows (936 045 states). Unit `282` starts all windows from this loop's last table, to be compared with `281`.

### A lean LP sweep: 17 bytes a row, all windows with five letters on one V100 (2026-12-26, second session; V100 16 GB, 5 cores, 100 GB)

- **Why.** The PyTorch operator of `strip_implicit_lp.py` needs about 125 bytes a row (index arrays, scaled vectors, temporaries), so 16 GB end near 10⁸ rows; all windows with the table of the 379 classes have
  415.6 M. A row is determined by its source vertex and one letter, so `csrc/implicit_rows.cu` (driver `search/strip_fast_lp.py`, `FAST=1`) keeps per row only the letter with a flag for the first row of a vertex (1 byte), the target (4), the multiplier, its Halpern
  anchor and the squared row scaling (single precision, 12), and does residual, multiplier step, Aᵀμ and the Halpern combination in one sweep. Columns stay in double precision (about 60 bytes a vertex).
- **Same iteration.** X, round 20 (0.82 M rows), 960 iterations from zero with five restarts: primal 0.000274339 and dual 0.001829720 / 0.001829723 in both, omega and restarts equal (`tests/test_strip_fast.py`).
- **Speed and size.** 379 classes, round 8 (80.5 M rows): 0.046 s an iteration and 3.1 GB on the card; the old operator took 0.100 s at 62.2 M rows (0.13 s expected here) and about 10 GB.
- **Memory that does not pay** (`search/strip_coarsen.py`, a measurement on round 26 of all windows, 67.6 M rows, 233 117 states; no new LP solved). States with equal transition rows differ only in something the automaton forgets with the next letter; merging such a family
  costs at most what its members' φ differ by, weighted with the dual's mass. 1 % of this sum pays for 20 % of the states, 3 % for 25 %, 30 % for 37 %. So one merging pass can save about a quarter of the states, not a factor. Use: shrinking a closed table before the exact stage and the Lean export; in the loop only if the five-letter
  table shows a larger share.
- **Exact stage without a sparse matrix** (`search/strip_fast_exact.py`): centre LP by the sweep, tight rows as integer equations in (h, φ, f) on the folded rows, exact elimination in C++ (`csrc/tight_solve.cpp`; `tests/test_tight_solve.py`: 8 random systems, consistent and contradictory), then `csrc/orbit_bf.c` on every row in integers. Control: X's round 38, whose exact certificate is known (below).
- **Control on X (round 38): exact η = 0 again**, `hpc/tools/exact_fast.sh`, 395 s, of which 149 s were a phase 1 that changed nothing (674 678 candidate rows after it, 674 707 at the warm point; it is now skipped when a warm point is given). Phase 2: 42 944 iterations, 144 577 tight rows with residual 6·10⁻¹⁵, all other rows at slack EPS2, in the
  first round. Exact solve: rank 64 178, longest row 459, denominator 2²⁶, 18 s. All 5 737 435 row orbits checked in integers. The theorem itself was already certified independently with the older certificate (`results/strip-X47-letters-exact`); the new certificate is **CERTIFIED** by `strip_bf_implicit.py` as well (4 529 376 vertices, 23 021 654 step edges, 70 sweeps).
- **379 classes, round 8: 0 in floating point.** 80 459 813 rows, 1 193 761 states: η = 1.3·10⁻⁸, dual −8.6·10⁻⁷, KKT 3.0·10⁻⁶ after 25 856 iterations; worst row violation 1.8·10⁻⁵. Its exact stage starts from 7 835 136 rows with slack below 10⁻².
- **All windows, five letters, round 1** (`gl-all5`): 149 281 958 rows, 874 128 states, η 0.00144 (primal), 0.00154 (dual), KKT 9·10⁻⁵ after 6 000 iterations, so not converged. The four-letter trend would give about 0.0010 at that size; on X and on all windows the gain of a letter came a few rounds after it, so this decides nothing yet.
- **Most of the fifth letter is not used** (`search/strip_coarsen.py` on solved tables). Giving up 0.1 % of what the memory is used for (the sum of mass × spread of φ within families of states with equal transitions) removes 79 % of the states of X's closed table (round 38), 64 % of the 379 classes' (round 8) and 53 % of the five-letter all-window table
  (round 1), but only 13 % of the four-letter all-window table (round 26). At 1 %: X 825 517 → 168 222 states, 5.74 → 4.00 M rows; 379 classes 1 193 761 → 425 875, 80.5 → 53.6 M; all windows 874 128 → 310 296, 149.3 → 96.0 M. The solved point is carried along (`CARRY`): multipliers of merged rows add up and stay a circulation (imbalance ≤ 8·10⁻⁷), no row
  lost; `tests/test_strip_coarsen.py`. **Not yet shown:** that the merged tables keep their values; their solves are queued. If they do, the loop can refine generously and merge back (`MERGE=`, `LPERIOD=` in `strip_letter_loop.py`); the test is X from round 31 (2.54 M rows, 0.00174; the loop without merging reached 0 at 4.9 M).
- Tests: `test_ctools` ran into a 25-minute limit on the crowded node after 7 of its tests; the rest runs again in parts.
- **Merging in eight passes** (the budget spread over the passes, because families only become equal after others are merged): 1 % takes X's closed table from 825 517 to 51 797 states (5.74 → 2.49 M rows), the 379 classes' from 1 193 761 to 127 955 (80.5 → 26.7 M), the five-letter all-window table from 874 128 to 298 678 (149.3 → 94.5 M). Merging only states over the
  same state of D_4 × the forbidden words, which the independent checker and the Lean export need (`TABLE_FORBID=`, `TABLE_WORDS=`), costs nothing on X (168 222 states after the first pass either way).
  **What the estimate does not say:** it weighs φ with the mass of the current dual. On X the merged φ (means) violates 6 % of the rows by more than 10⁻³, up to 3.0, mostly rows without mass; whether another φ on the merged table brings the value back to 0 is decided only by solving it. Queued.
- **Exact stage of the 379 classes, phase 2** (7 835 136 candidate rows): the split into 609 684 tight and 7 225 452 slack rows was visible in the objective (−72.25452 = −10⁻⁵ × slack rows) after 85 000 iterations; the KKT error then falls slowly, 7·10⁻⁷ at 100 000 and 2–3·10⁻⁸ at 150 000. New runs stop at 10⁻⁶ if the split is clean (`TOL2A`).
- `test_ctools`: the rest passed in parts (13 and 5 tests), and the slow part with `test_vertical_period_8` ended with 60 passed (3 h 29 min on the crowded node).
- **The 379 classes' table is genuine**: the table half of `strip_bf_implicit.py` alone (14 s) finds all 1 193 761 states reachable, over 1 515 of the 1 559 states of D_4 × the 128 forbidden words of its lineage (each word checked again), rejecting exactly what that product rejects. The word lists are `results/strip-X47-letters-exact/words_split.npz` and the loop's own `split*.npz`.
- Unit `285`: the sector form of the 212 classes (`U212_sector_density_half`), chained after the block check `284`.
- **379 classes: exact η = 0.** `exact_fast.sh`, round 8: phase 2 ended at 500 000 iterations (KKT 4.2·10⁻⁸) with 609 684 tight rows, none between, and every other one of the 80 459 813 rows at full slack; rank 252 222 of 276 131 unknowns, longest row 956, denominator 2²⁶, exact solve 119 s; `orbit_bf` CERTIFIED all
  80 459 813 edge orbits in integers (72 sweeps, 6 s). 2 h 59 min, nearly all of it phase 2, which now stops earlier. Files: `results/strip-X216-union-165-exact`. The independent checker: **CERTIFIED** (36 542 083 vertices, 274 571 444 step edges, 98 sweeps, 3 096 s with 3 threads).
- **The φ columns took most of an iteration, not the rows.** `contract` (torch's `index_add_` over states × 16) was 38 of 50 ms on the 379 classes and 20 of 34 ms on all windows. Two kernels (`phi_expand`, `phi_contract`, with the at most four images of each reduced column listed) take 0.2–0.3 ms:
  **50.4 → 11.7 ms an iteration at 80.5 M rows, 33.8 → 13.2 ms at 149.3 M**, equal checksums to 14 digits, `tests/test_strip_fast.py` passed. (A first version listed the wrong index; found in review before it ran.)
- **All windows, five letters**: round 2 (177 479 235 rows) 0.00114 / 0.00123, round 3 (210 724 487 rows) 0.00091 / 0.00100, each after 6 000 iterations at KKT 9·10⁻⁵. The dual value falls by a factor 0.80 and 0.81 for 1.19 times the rows: exponent −1.3 on the dual, against −0.7 to −0.8 with four letters. X fell from 0.0013 to 0 over a factor 1.45 in rows, the
  379 classes from 0.00115 over a factor 3.9. By that analogy, and only by it, all windows would close between about 260 and 700 M rows.
- **Merging after closing: eight passes fail, three hold.** Three passes with the same budget of 1 %: X at 4.0 M rows −5.5·10⁻⁶ / 1.3·10⁻⁵ (KKT 1.8·10⁻⁵), the 379 classes at **53.6 M rows** 1.3·10⁻⁶ / 1.1·10⁻⁵ (KKT 1.3·10⁻⁵), so 0 within tolerance; both tables lie over D_4 × the words. Eight passes: the 379 classes' closed table merged to 26.7 M rows solves to **0.0025** (dual 0.00252, KKT 5.5·10⁻⁵), where the loop had 0.0003 at that size; X's closed table merged to 2.49 M rows to 0.0022 / 0.0027 (KKT 4.8·10⁻⁴). At η = 0 the optimal dual is far from unique, so one dual says little about what memory is needed.
- **Merging above 0 keeps the value.** All windows, round 1, merged from 149.3 to 94.5 M rows: **0.00144 / 0.00147** (KKT 3.5·10⁻⁵), the value of the unmerged table (0.00144 / 0.00154, less converged). X in the loop (`gl-mergeX`): 0.00143 / 0.00148 at **1.91 M rows**, where the loop without merging needed about 3.1 M for 0.00154, and 2.5 ms
  an iteration. So: merge in every round while η is above 0, not once at the end.
- **`gl-allM`, the all-window loop with merging**: round 3 of `gl-all5` merged 210.7 → 149.2 M rows (978 764 → 392 656 states), split to 176 932 756: **0.00071 / 0.00078** (KKT 7·10⁻⁵, 10 000 iterations, 206 s). `gl-all5` itself reached 0.00071 / 0.00079 in round 4 at 249 969 146 rows. X with merging: round 3 0.00086 / 0.00085 (converged) at 1.83 M rows, round 4 0.00044 / 0.00048 at 2.11 M.
  Later rounds (primal / dual): `gl-allM` 0.00059 / 0.00064 at 190 208 871 rows, 0.00042 / 0.00047 at 207 824 460 (before each split merged to 160.5 and 175.3 M); `gl-all5` 0.00057 / 0.00063 at 296 387 359, 0.00036 / 0.00044 at 351 351 604. X with merging: 0.00020 / 0.00022 at 2 250 542 rows (round 7); rounds that give all
  states the letters again (4 and 7) gain a factor 2, the rounds between them little. 379 classes with merging (`gl-U379M`, from round 3 merged to 25.1 M rows): 0.00002 / 0.00012 at 30.1 M, 0.00001 / 0.00007 at 31.1 M (KKT 1.0·10⁻⁴ and 5.6·10⁻⁵, so not converged).
- **X with merging closes at 2.39 M rows** (`gl-mergeX`, round 11: −1.9·10⁻⁶ / 8.1·10⁻⁶ at KKT 1.0·10⁻⁵; round 10 0.00010 / 0.00011 at 2.37 M), against 4.92 M without: a factor 2.1. From round 10 on every round gives all states the five letters back (`LPERIOD=1`) and the merge takes out what the dual does not use; the rounds without letters
  (8 and 9) had lost ground (0.00020 → 0.00046 → 0.00040). (These tables are not kept over D_4 × the words, so they are a test, not a certificate.)
- **All windows, later rounds** (primal / dual, KKT 7–9·10⁻⁵): `gl-allM` 0.00027 / 0.00034 at 308 603 211 rows (letters given back), 0.00016 / 0.00023 at 345 040 131; `gl-all5` 0.00025 / 0.00032 at 416 381 988, 0.00015 / 0.00024 at 493 406 320.
- **All windows without merging, round 9**: 0.00012 / 0.00017 at 584 275 519 rows (6 000 iterations, KKT 2.1·10⁻⁴).
- **The merging loop on the 379 classes stalled** (`gl-U379M`, dual value 9.0, 9.7, 9.5·10⁻⁵ at 33.6, 38.8 and 42.4 M rows; the loop without merging had 1.1·10⁻⁴ at 37.2 M and 4.5·10⁻⁵ at 48.1 M). First guess, **wrong**: the solver's start, because merged states get averaged φ that violate rows by up to 8.5. A start from the potentials before the
  merge (states matched by walking both tables together) gave the same iteration, the same stall and the same dual value 9.4·10⁻⁵ on round 5's table, so that is the table's value; the code was taken out again. The cause is the budget: 1 % of Σ mass × spread is 2·10⁻⁵ there, **18 to 39 % of the value in every round**, against 1.1 to 2.2 % on all windows
  (0.7 to 5 % on X until it was nearly closed). Since then a merge gives up at most 2 % of the dual value (`MERGE_ETA`, `strip_coarsen.py`).
- **Later rounds.** `gl-all5` round 10: 692 204 195 rows (16.0 of 16.4 GB on the card), 0.000026 / 0.000012 after 6 000 iterations (KKT 2.9·10⁻⁴), **0.000010 / 0.000037** after 17 920 (KKT 3.9·10⁻⁵); the dual value was still moving between 2.8 and 3.7·10⁻⁵, so probably small and positive. `gl-allM`: round 6 0.00008 / 0.00017 at 387 473 579 rows, round 7 0.00005 / 0.00013
  at 437 741 476. `gl-U379M` with the cap: round 6 0.0000008 / 0.000048 at 45 272 507 rows, round 7 0.0000006 / 0.000028 at 51 593 200: moving again. (The loop had stopped after round 6 because the primal value alone was below ETA_STOP; it now takes the larger of the two.)
- `gl-allM` round 8: 0.0000237 / 0.0000758 at 490 282 668 rows (KKT 5.2·10⁻⁵, 14 000 iterations), merged to 402 261 259; round 9 has 557 951 896.
- **`gl-allM` round 9: all windows at 0 within the solver's accuracy.** 557 951 896 rows (36 290 468 vertex orbits): dual 0.0000253, 0.0000115, 0.0000053, 0.0000028, −0.0000012 at iterations 4 096, 6 144, 8 192, 10 240, 12 288; ended by TOL 1.5·10⁻⁵ at 12 992 iterations with **η = −0.0000068 / −0.0000017**, KKT 1.5·10⁻⁵, worst row violation 6.3·10⁻⁴.
  The value of a table is never below 0 (patterns of density ½ exist), so this reads as 0, in single precision and unconverged. It is no certificate.
- **The same table solved further on its nearly tight rows** (`ROWGEN=0.05`, `gl-allM/deep9`): 63.7 to 63.8 M of 558.0 M rows (11.4 %), 10 ms an iteration instead of 30, 6.6 GB on the card, 15 minutes with four looks at all rows (each added 300 to 140 000 rows). At 80 832 iterations: **η = −5·10⁻¹⁰ / −3.7·10⁻⁸, KKT 9.9·10⁻⁸, worst violation 2.2·10⁻⁵ on all 557 951 896 rows.**
  So in floating point the coupled strip LP on all 3 103 classes has the value 0 at this table. What is missing is the exact point (tight rows solved exactly, every row in integers), the independent check, and Lean.
- **Exact stage for all windows started** (16:10): 16 767 395 rows with slack < 0.01 at that point (3.0 %), 14 485 939 columns, 26 ms an iteration, 8.7 GB with the table (parked) still on the card. Phase 2 saves its state every 15 minutes and looks at KKT 10⁻⁴, 10⁻⁵, 10⁻⁶ whether the split into tight and slack is clean.
  **Result (16:57): exact certificate at η = 0 for all 44 919 windows.** Phase 2: 103 488 iterations in 46 min, clean at the first look (KKT 9.2·10⁻⁵): 303 414 tight rows, 0 between, every other of the 557 951 896 rows
  with full slack 10⁻⁵. Tight system: 303 414 equations, 150 369 unknowns, rank 132 621, longest row 644, largest entry 88, 17 pivots other than ±1, 40 s, largest change 1.2·10⁻⁵ at 2⁻²⁶.
  `orbit_bf`: all 557 951 896 edge orbits, 48 sweeps, 7 s. Not in Lean.
  **CERTIFIED by the independent checker** (17:10): 146 338 114 vertices, 2 287 643 691 step edges, 13 sweeps from the certificate's potentials, 770 s with 5 threads; words and table checked again.
- **Lean form of a table with thousands of chosen words** (`search/strip_table_split_words.py`): of a word and its flip only the one that dies sooner is taken, in parallel (before: 43 minutes without an end, now 2 minutes in all), and `.bound.npz` certificates are read.
  Round 9: U has 12 569 states (212 classes: 669), the split table 1 372 439 states over 1 372 236, 203 past the table. The exporter can start its potentials from the certificate's (`h0`, `h0_keys`, `h0_table` in the unit).
  The converter reads what it wrote with the checker's reader and compares it with the original (window weights, φ): its first version cut the coupling functions at the wrong place, which the exporter's symmetry check refused.
- **Lean soundness of thousands of chosen words** (18:05). The export of round 9 stood still after its 218 data shards and 4 564 + 168 block files: it was building the extension automaton of two rows for all 3 103 classes. That is not needed. The check of an automaton adds one row above by itself, so words that die after n rows need an automaton of n − 1 rows below it;
  of the 3 847 words 3 355 die after one row, 492 after two, none needs three. And not the full one-row automaton either (too large as well): for each of the 492, every row above makes, with the word's outer row, a word that contains one of 1 152 words without a row above, and the automaton of those has **1 840 states** (`reasons` in `strip_table_split_words.py`, field `V`).
  Simulation: 75 036 joint states, 18 MB, 714 blocks in 90 files, 5 seconds to write. Tested by brute force over all rows above (`tests/test_split_words.py`); the first Lean builds are running.
- **All periods: strips of pairs (x, F(x)) with a coupling in time** (`search/strip_time_lp.py`). Drop F(F(x)) = x and add ψ(block of x) − ψ(block of F(x)), ψ on the 102 classes of 3 × 3 blocks; summed over the generations of an oscillator it is 0, because F(x) is the next x.
  It takes the place of the coupling by the exchange of generations. So η = 0 would prove the conjecture for every period, not only 2. 94 592 windows (period 2: 44 919), 12 681 classes; the only symmetry left in the folded graph is the vertical flip.
  Values, all periods / period 2 as a control (its 1/31 and its 679 842 tall windows are the known ones): last 1 or 2 letters 1/31 / 1/31; **last 3 letters 0.02464 / 0.02439 = 1/41**. The rows: 1.3 M against 0.17 M.
- **Is ψ on 3 × 3 blocks enough?** (`search/time_coupling_tori.py`) If a mixture of configurations keeps its 3 × 3 frequencies under one step of F, its density is a lower bound for what any memory can prove with this ψ. Over all configurations of a torus, by column generation:
  3 × 3 4/9, 3 × 4 1/2, 3 × 5 7/15, 3 × 6 1/2, 4 × 4 1/2, 4 × 6 1/2 (complete; 4 × 5 1/2 but cut off after 40 rounds). Nothing above ½, so this obstruction does not appear at these sizes. That is no proof that it never does.
- **`ALL_PERIODS=1`**: the exchange of the generations becomes the identity in `strip_sym.py`, `implicit_orbits.c`, `orbit_defect.c`, `orbit_sample.c`; `strip_implicit_lp.py` takes the larger window set and the ψ columns. The large solver gives the prototype's values. Forbidden words are switched off (`MAXWORDS=0`): the check of a word uses period 2. No exact stage, no checker, no Lean soundness for it yet.
- **All periods, exact stage and independent check** (18:12). `strip_implicit_cert.py` with `ALL_PERIODS=1` rounds ψ to integers apart from the term over the dihedral group and stores it (field `psi`); `strip_bf_implicit.py` reads it, with its own list of the 94 592 windows (written from the rule, equal to the solver's) and nothing that uses F(F(x)) = x.
  Last 3 letters: η ≤ 3308557/2²⁷ = 0.024650671 (LP 0.02463), certified over 98 073 vertices and 2 744 888 steps. Two damaged copies, η less 1/2048 and one value of ψ with the other sign, are refused: their potentials rise at a steady rate through all 1 500 sweeps. Over a pulsar's three generations the checker's time term sums to 0 (`tests/test_strip_time.py`).
- **Every oscillator: density ≤ 0.505913298** (18:26; before: 0.5089). Round 5 of the all-period loop (118 617 states): η ≤ 12698711/2³⁰, 169 335 959 edge orbits in integers, **certified by the independent checker** (11 776 097 vertices, 346 190 984 steps, 24 sweeps, 818 s; `results/strip-all-periods-r5-bound/`). Not in Lean yet.
- **Lean soundness of the coupling in time** (`GolDensity/StripTimed.lean`, standard axioms). `density_of_timed_strips`: strip potentials for every generation and image, for the excess plus any cell term that sums to 0 over them, bound the phase-averaged density of an oscillator of any period p. `sum_time_generations`: Ψ(block) − Ψ(next block) telescopes.
  `winOK_all`: every window of (x, life x) lies in the 94 592-window list `admAll`. `TabCert2C.density_timed`: the bound from a numbered certificate. What is missing for a theorem is an exported certificate (the checker that visits every vertex; the orbit checker folds by the generation swap, which these certificates do not have).
- **Correction: where the all-period dual lives.** The printed "the 69: 0.9999" of `ALL_PERIODS=1` runs was wrong (`read_classes` returns every window there; fixed). Truly, round 6: the 69 0.83, G⁺ 0.88, period-2 windows 0.961, windows that period 2 forbids 0.038, about one in 26 columns.
  A period-2 table does not help: the control's round 10 (0.0040 for period 2) with all windows has 225 406 529 rows and reads 0.00997 / 0.0118 after 20 000 iterations, not better than the loop's own round 6 (0.01033 / 0.01049 at 280 741 698 rows). I had also written that both loops track each other round by round; that held for two rounds only, then all periods lags.
- **Is ψ on 3 × 3 blocks enough? Large tori** (`search/time_coupling_anneal.py`, annealing on the GPU, column generation). 12 × 12, 5 rounds: the best mixture stays at ½, and for the ψ of round 6's solution the best torus found has density exactly ½. A search, not a proof.
- **The complete pruning for all periods is small** (`search/strip_time_ext.py`): rows further out are free (y is whatever F gives), so a row pair can go on for ever as soon as ONE row of x fits: 204 states above, 204 below, 4 972 together. Alone it reads about 0.027 (32.7 M rows, not converged), no better than three letters of memory.
- **All periods: memory only where the dual asks for it** (`hpc/tools/timeloop2.sh`, no letters, GROW 0.25; same seed). Rows and η, converged to about 10⁻⁵ unless marked: 1.67 M 0.0192 (KKT 2·10⁻⁴), 1.72 M 0.01745, 2.18 M 0.01505, 2.75 M 0.0137, 3.46 M 0.0133, 4.36 M 0.0129, 5.48 M 0.01255, 6.90 M 0.01227, 8.68 M 0.01201, 0.01177 a round later. The fourth letter for every state took 36.5 M rows for 0.0142–0.0148.
  So the slow progress before was mostly the letters. It flattens again, though: from 5 M rows on about rows^−0.1. Period 2 the same way (`p2S`): 0.0130 at 0.27 M (three rounds without gain), 0.0123 at 0.33 M, 0.0108 at 0.52 M, 0.01046 at 0.67 M; at equal value 13 times fewer rows, and more towards the end.
- **A bound for every oscillator in a size for Lean**: round 7 with denominators 2²⁴: η ≤ 215233/2²⁴, **density ≤ 0.506414443**, checked independently (`results/strip-all-periods-Osc1/`). `strip_lean_export3.py` now writes certificates with the coupling in time (total table, every vertex, final theorem for every period p); 371 vertex blocks; unit `289`.
- **The export of the closed period-2 certificate is complete** (19:21): 5 057 modules, 2.2 GB; the 4 964 files of the first run came out identical. Units `287` (test) and `288` (full kernel check, 48 cores, about 7 h) are ready (`results/strip-lean-export-Half/`). In the session, 24 of the 218 data shards are built so far.
- **The coupling in time on wider blocks** (`TIME_WIDTH=w`, `search/strip_time_words.py`, two more terms a row in `csrc/implicit_rows.cu`; every row of a solution recomputed in numpy: same largest residual, 1.770·10⁻⁴). Any function of a 3 × w block telescopes over the generations; an edge knows it if its states know w − 1 letters.
  Measured on strips sampled from the dual (total variation between x and F(x), noise in brackets): round 13 of the old loop 3 × 3 0.010 (0.013), 3 × 4 0.062 (0.024), 3 × 5 0.131 (0.041); with w = 4: 3 × 4 0.010 (0.011), 3 × 5 0.049 (0.019), 3 × 6 0.103 (0.030).
  Values: round 9's table (8.7 M rows) 0.01201 → 0.01064–0.01066; loop `allT` from there 0.01028 (10.9 M), 0.00998 (13.8 M), 0.00971 (17.4 M), 0.0094 (21.9 M). The same table with four letters everywhere (51.2 M rows): w = 4 0.0096–0.0097, w = 5 0.0089–0.0091. The control's round 10 table (225 M rows, four letters): w = 3 0.0100–0.0118, w = 5 0.0072–0.0089.
  Σ D²/P (unbiased, 4 M columns) for `allT` round 4: flip 0.001 on row-pair words of 4 to 7 columns; time 0.066 on 3 × 5, 0.19 on 3 × 6, 0.34 on 3 × 7. For period 2 at 0.0075 the flip has 0.003. So all periods are held up by time, not by space. The defect is spread evenly over the contexts (half of the mass carries half of it), and one learned bit of memory per generation catches half of the 3 × 5 defect, two bits 80 %.
- **Words without a continuation do not matter for all periods.** The sampler and `strip_words.py` used the period-2 rule with `ALL_PERIODS=1` too; corrected (only y = F(x), one row decides). True rate: 0.0006 a column. 300 words (68 % of the samples) on round 2 of `allT`: 0.0099–0.0101 against 0.00998, nothing.
- **Merging the closed all-window table** (round 9, 557 951 896 rows, 1 372 236 states; only states over the same state of D_4 × words): 56 % of the states carry next to nothing (0.1 % of the importance). Three passes at 1 %: 369 684 states, **219 109 356 rows**, the carried multipliers still a circulation (7.6·10⁻¹⁰),
  but the value rises to 0.00033 / 0.00043 (13 000 iterations): **does not hold**. One pass at 0.1 %: 598 003 states, 353 505 270 rows, 0.00001 / 0.00006 from iteration 6 600 to 20 000: **does not hold either**. So states without mass in this dual still matter, and the Lean form keeps the certified table. A carried point must be started with `WARM`, `WARM_GROW=1`, `OMEGA_MIN=3e-5`; resumed as a checkpoint it stood at 0.05 after 9 500 iterations.
  Round 9's table passes the table half of the independent check: 7 694 forbidden words, each shown again to have no continuation; it lies over 23 829 states of D_4 × words, all 1 372 236 states reachable (`keep/allM9`). The full check is chained to the exact stage (`gl-allM/deep9/check.sh`).
  Lean, if it succeeds: `Bnd5` (80.1 M orbit edges) took 58 minutes on 48 cores, so about 7 hours for 558 M on such a node if the time goes with the edges, and about 7 GB of source (`Bnd6`: 284.7 M, 3.75 GB).
  GPU tests before it: 6 passed (certificate of X's round 38 with the table on and off the card, and resumed; the solver on all rows and on the nearly tight ones).
- **The nearly tight rows alone** (`ROWGEN=theta`): X, round 38 from the point and multipliers of round 37, TOL 2·10⁻⁶. All rows: −7·10⁻⁹ / −2.1·10⁻⁷ after 11 392 iterations. theta 0.1: 2 023 611 of 5 737 435 rows, −9·10⁻⁸ / −3.0·10⁻⁷ after 8 000. theta 0.02: 1 042 588 rows, −2.4·10⁻⁷ / 4.7·10⁻⁸ after 8 896. Rows outside are violated by up to 0.5 at the first looks and by none at the end (3 to 5 looks; each adds a few hundred to a few thousand rows).
- **Exact bound for all windows from round 10: η ≤ 16105/2²⁶ = 0.000239983, density ≤ 0.500119992** (before: 0.500595868). 692 204 195 edge orbits in integers, 9 sweeps, under a minute (`gl-all5/bound10`). The point is the unconverged one (primal 0.000010, dual 0.000037, worst violation 3.8·10⁻⁴); for its fixed φ and window term the largest cycle mean is what counts, near 2.3·10⁻⁴:
  at a trial η below it the potentials rise by the same amount every sweep (28 000 units at 6·10⁻⁵, 12 000 at 1.6·10⁻⁴), and two such slopes tell where the limit is. A converged point would give nearly the LP's value.
  **Certified by the independent checker** too: 193 433 401 vertices, 2 848 570 703 step edges, 12 sweeps, 1 265 s with 4 threads (`results/strip-all-letters-r10-bound/`).
- **The independent checker starts from given potentials** (`H0=`, `H0_KEYS=`; `IMPLICIT_H0` in `csrc/implicit_bf.c`): from 0 the check of a table of this size would take hundreds of sweeps of some minutes. The start is only a hint, since the checker builds its own graph and accepts nothing but a fixed point over every step edge. Tests: `tests/test_implicit_bf.py` (small random products, at the largest shift that holds and one above it, four starts: always the verdict of a plain search);
  on X the certificate passes from its own potentials (12 sweeps) and from random ones (63), and with η = −2⁻²⁰ or 2 000 shifted φ entries it is refused (no fixed point in 60 sweeps). One shifted φ entry that no edge reads changes nothing, as it should.
- **`EdgeOperator`** (phase 2 of the exact stage): h[dst] − h[src] + two φ terms + the window's term, 21 bytes a row. On 400 000 rows of X the products agree with the sparse matrix to 10⁻¹³, on random data the scalings too.
- **Phase 2 of the exact stage by the 32-bit sweep does not work** (tried twice on X, code removed): Halpern stalls at KKT 0.1; averaged PDHG with the sweep's products at 2·10⁻² after 400 000 iterations, 111 828 rows between tight and slack. The 64-bit sparse matrix splits the same rows cleanly in 52 544 iterations (95 s; 144 577 tight rows, as before). What does save time there: stop once the split is clean at KKT 10⁻⁶ (`TOL2A`), and give the memory of the iteration back before phase 2 (`op.park()`).
- **`lift_mu` in chunks**: same multipliers (largest difference 4·10⁻¹⁰ of 3·10⁻³, chunks of 200 003 rows), without arrays of 8 bytes a row.
- At these sizes the dual value is the better reading: it settles after a few thousand iterations, while the primal one comes from violated rows and lags below.
- **212 classes in Lean**: `284` ended with every module built and a standard axiom audit, `285` built `U212_sector_density_half`, standard axioms. `results/lean-all-U212`.
- **All windows on the closed table of the 379 classes** (`gl-all379`, 515 019 919 rows, 33 ms an iteration): 22 of 32 M vertices are new and start without a value; η 0.30 / −0.07 after 10 000 iterations. Tells nothing about the table; dropped.
- The all-window table's 6 870 forbidden words (`gl-all-letters` and `gl-all5` splits) were checked again; the table of round 3 lies over all 21 863 live states of D_4 × the words.
- **Every oscillator: density ≤ 0.504378284** (19:42; before: 0.505913298). Round 9 of `allT` (37 839 states, coupling in time on 3 × 4 blocks): η ≤ 4701147/2²⁹ = 0.008756569, all 69 828 791 edge orbits in integers, **certified by the independent checker** (4 682 907 vertices, 141 897 352 steps, 42 sweeps, 457 s; `results/strip-all-periods-w4-r9-bound/`). The LP's value there is 0.008474–0.008477; the rest is the rounding of an unconverged point.
  First, round 9's table of the old loop with 3 × 4 blocks: η ≤ 0.010760698, density ≤ 0.505380349, also certified (597 221 vertices, 17 676 860 steps).
- **The coupling in time on 3 × w blocks in the exact stage and the checker.** `csrc/orbit_bf.c` (`TIME_TERM`) and `csrc/implicit_bf.c` (`IMPLICIT_TIME`) add Θ(block of x) − Θ(block of F(x)) to an edge. The checker finds the columns that a state has read by itself, by following the table from its start, and refuses a table whose states disagree about them.
  Controls on the smaller certificate: with Θ = 0, and with η lowered by 2 %, there is no fixed point in 150 sweeps (refused, as it should be). Test: `test_checker_reads_the_wider_blocks`.
- **Lean soundness of the wider coupling** (`GolDensity/StripTimedWide.lean`, standard axioms). The excess may also read the two states before the last letter (`EdgesX`, `word_boundX`). Each state stores its last m columns as codes; one check per state (`histOK`) that a letter pushes its column and drops the oldest gives, after m columns, the block of the strip (`push_eq`, `th_run`). The first m cells of a strip cost a constant, which vanishes with the width. `TabCert2W.density_timedW`: the bound for every oscillator. The exporter does not write such certificates yet.
- **All periods slow down too much** (20:00). The period-2 control's table 12 with all windows and 3 × 5 blocks (620 033 578 rows, `gl-time/p12`): 0.00660 / 0.00726 after 30 000 iterations (KKT 6.5·10⁻⁴, not converged). Against 0.00848 at 69.8 M rows (3 × 4 blocks) that is rows^−0.07 to rows^−0.12. Period 2 at the same values: rows^−0.33 and rising. The estimate of 7–8·10⁹ rows for η = 0 is withdrawn (ROADMAP 3.0a).
- **The period-2 Lean export fits together** (before spending 48 cores on unit `288`). In a scratch copy the data tables were emptied and every statement that a block proves (5 773 of them, copied from the export's files) was made a placeholder axiom; all definitions were kept, automatic variables off. The combining modules then compile as exported: `StripHalfFSound` 27 s, `StripHalfEdges` 37 s, `StripHalfFinal` 29 s, and `period2_density_Half` has the right statement and rests on exactly these placeholders and the three standard axioms. So what is left to check is the blocks.
  A first version of this test had dropped some definitions, and Lean silently turned the missing names into variables; that version proved nothing and was redone.
  Of the 90 blocks for the soundness of the words, three were checked for real on the first 21 data shards: `FBlk0` (768 s), `FBlk6` (251 s), `FBlk89` (82 s).
- **The exporter writes the wider coupling** (`strip_lean_export3.py`, field `theta`: column codes in the state records, table `TH`, history blocks `HBlk`, final theorem from `TabCert2W.density_timedW`). The checker now pads columns before the start with empty ones instead of leaving the term out, as the Lean form does.
- **Exact bounds near the LP's value need a converged point.** Round 4 of `allT` solved on to KKT 5·10⁻⁷ (150 784 iterations, 205 s): LP 0.009455, exact with denominators 2²⁴ η ≤ 79391/2²³ = 0.009464145 (before 0.009701788), density ≤ 0.504732072, checked independently.
- **Windows of three generations gain nothing** (20:22, `search/strip_three_generations.py`). (x, F(x), F(F(x))) on 3 × 3 blocks, coupling in time by any function of a pair window (94 592 values) instead of a block of x (512), no memory beyond the window: 0.03226 with 9 501 116 folded rows, against 0.03225 with two generations and 48 032 rows (both converged to 2·10⁻⁵). The best dual with two generations goes on to a third one with the same law of pairs, so the missing tie is width, not depth in time.
- **Round 9 of `allT` solved to convergence**: LP 0.008461 (KKT 10⁻⁶), exact with denominators 2²⁴ η ≤ 142549/2²⁴ = 0.008496583, **density ≤ 0.504248291 for every oscillator**, certified by the independent checker.
- **A smaller closed period-2 table by splits alone: not in sight** (`p2S` continued). 0.00704 at 3.34 M rows, 0.00671 at 4.21 M, 0.00631 at 5.30 M, 0.0060 at 6.7 M, 0.0058 at 8.4 M: rows^−0.2, while the loop with letters (`p2`) reads 0.0063 at 7.0 M, 0.0055 at 11.6 M, 0.0026 at 52 M. The lead of 1.7 times the rows at 0.0077 is nearly gone at 0.0060; period 2 needs the letters to close. Stopped; the Lean check keeps the certified table.
- **The Lean units fit Great Lakes `standard` nodes** (21:10). The 400 and 700 GB requests came from adding up peak memory per process, but about 6.4 GB of each peak is Mathlib mapped from files and shared. Private memory in the closest finished run (`results/lean-all-Bnd5`, 844 block files): mean 5 GB, largest 14 GB; five processes in the session hold 17 GB together. So 20 processes in 180 GB. `288` split into six independent parts (`288a`-`288f`, every sixth block file; the parts cover the 4 834 files once). The main module `StripHalf` on the real tables: 29.4 GB, 245 s (`287`, 22:22); two F blocks of the period-2 export: 4.8 and 3.7 GB private. A period-2 vertex block comes with the rest of `287`.
- **Correction: the test of three generations was empty** (21:25). Its 0.03226 is 1/31, the value of period 2 without memory; period-2 configurations are allowed in every version, so no third generation could have given less. It says nothing about tables on which the values of period 2 and of all periods differ.
- **What the all-period value consists of** (`gl-time/sw`; the same LP with only the 44 919 windows of period 2, both with ψ on 3 × 4 blocks). `seed9` (8.7 M rows): 0.0106 with all windows, 0.0094 with those of period 2. `allT` round 9 (69.8 M rows): 0.00848 and 0.0056–0.0059 (KKT 3·10⁻⁴). So the part of ordinary period-2 memory falls quickly with the size,
  and the part of the windows with F(F(x)) ≠ x at the centre grows from about 0.0013 to 0.0027. On a table that is symmetric under the swap, leaving the swap out costs nothing (table 12 of `p2S`: 0.01029 both ways), as it must: average a solution with its image.
  So the measured defect in time (x against F(x) on 3 × 5 blocks, "spread evenly over the contexts") was partly noise: where the pair has period 2 it costs the dual nothing.
- **Not every wide block matters, but few are not enough.** `seed9`, ψ free on the m most important 3 × 4 blocks only, the others with the value of their last three columns: m = 0 0.01202, 16 0.01200, 64 0.01196, 257 0.01161, 1 024 0.01096, all 4 096 0.01064.
- **Single rows cannot carry the coupling.** On cylinders of circumference 3 to 6, complete memory, law of the rows of x = law of the rows of F(x): density 3/5 whatever the width. Rows that are full or empty follow "alive if exactly one of three". For these stripes blocks of two rows already give exactly 1/2 (exact LP, widths 2 to 12).
- **Tables of the period-2 loop do not serve all periods better**: `p2S` table 19 (37.3 M rows with all windows) 0.0098 / 0.0105, not converged, against about 0.0090 for the loop's own table of that size.
- **Strips of x alone** (four rows, F(x) exact on the two middle rows, ties on 2 × w blocks): about 0.111 for 4 × 4 blocks, 0.060–0.075 for 4 × 5 (not converged), against 0.0323 for the 3 × 3 pair windows, far more rows for less. The rows of y are a good summary of the rows of x outside the strip.
- **Lean, every oscillator: density ≤ 0.506414443** (unit `289`, 23:00): `StripRegular.oscillator_density_Osc1 (p) (hp : 0 < p) (x) (hx : life^[p] x = x)`, all modules checked in the session, axioms propext, Classical.choice, Quot.sound (`results/lean-all-Osc1/`). Before: 0.5089. The certificate modules `StripOsc1*` are not in git (checksums in `results/strip-all-periods-Osc1/`).
- **Unit `287` passed** (Great Lakes `standard`, 20 processes): 218 data shards, the main module on the real tables (29.4 GB, 245 s), the 90 F blocks and `StripRegular.HalfF_sound` (standard axioms), one or more blocks of every other kind; 1 h 49 min, 136 GB at most (`results/lean-test-Half/`).
  The vertex blocks differ a lot (8 000 to 400 000 edges, 75 s to 719 s) and their order is that of the boundary columns, so the heaviest 20 of a part would run together: `shuffle` in the `lean-blocks` unit (a seed), used by `288` and `288a`-`288f`; `tests/test_lean_blocks_unit.py`. Estimate for all vertex blocks: about 340 core-hours.
- **All periods in a sector: the coupling in time must widen as the table grows** (`SECTOR`, windows that carry 90 % of the neighbourhoods of the places with F(F(x)) ≠ x in the dual of `allT` round 9, with the 69: 9 066 windows; the sector with only half of them has no such places in its dual). A hundredth of the size, the same difficulty.
  Table of round 10 (0.88 M rows), values of an explicit LP: period-2 windows only 0.0082; all windows with ψ on 3 × 4 blocks 0.0091–0.0092; the same with one more column of memory 0.0091–0.0092; **ψ on 3 × 5 blocks 0.0080–0.0082**: the whole part that is not period 2 is gone. A term of three generations (x on 3 × 3 blocks with the middle row of F(x), against the next pair) beside 3 × 4: 0.0088–0.0090.
  The loop with 3 × 4 blocks: 0.0107 at 0.32 M rows, 0.0099 at 0.53 M, 0.0091 at 0.88 M, 0.0084 at 1.46 M, 0.0075–0.0077 at 2.42 M, 0.0067–0.0068 at 4.03 M, 0.0057–0.0059 at 6.72 M. Table 12 with a fourth letter and 3 × 5 blocks: 0.0046–0.0048 at 4.23 M.
- **The sector closes with 3 × 5 blocks** (floating point): 0.0035–0.0038 at 6.33 M rows, 0.0013–0.0016 at 9.49 M, 0.00017–0.00046 at 13.45 M, **3·10⁻⁷ / 2·10⁻⁶ at 20.09 M** (KKT 1.5·10⁻⁵; `gl-time/n90w5b`, from table 12 of the loop with 3 × 4 blocks). The first problem with places where F(F(x)) ≠ x whose value is 0.
  The same windows restricted to period 2 (`near90p`): 0.0100 at 0.13 M rows, 0.0063 at 0.56 M, 0.0047 at 1.39 M; not closed when stopped. At equal value the problem of all periods needs 4 to 5 times the rows.
- **All 94 592 windows with 3 × 5 blocks** (`gl-time/allW`, from round 9 of `allT`, `GROW=0.2`): 0.0069–0.0071 at 173.8 M rows, **0.0064–0.0065 at 210.0 M** (KKT 1·10⁻⁴, 15 000 iterations, 4 minutes a round); with 3 × 4 blocks 0.0085 at 69.8 M.
- **Exact stage with the coupling in time** (`search/strip_fast_exact.py`, `ALL_PERIODS=1 TIME_WIDTH=w`): ψ as further integer columns of the window term, Θ as two more entries of a row (31 bytes a row); `tests/test_strip_fast_exact.py` compares the operator with the sparse matrix. `strip_coarsen.py` carries ψ and Θ through a merge.

## 2026-12-27: all periods, the tie must widen with the windows as well

- **Merging in every round, sector `near90`** (9 066 windows, 3 × 5 blocks, from a small table): 0.0070 at 0.65 M rows, 0.0051–0.0052 at 1.36 M, 0.0032 at 2.35 M, 0.0020–0.0022 at 3.90 M, 0.0007–0.0008 at 6.29 M, 0.0002–0.0004 at 8.02 M, 0 (−8·10⁻⁵ / −2·10⁻⁵) at **10.99 M**; without merging (another start) 20.09 M.
- **All windows with 3 × 5 blocks and merging** (`allW`): 0.0058 at 321.3 M rows, 0.0056 at 407.5 M: stopped, hardly any gain a round. The sector holds 97.6 % of the mass of that round's dual.
- **A larger sector** (`m99`: 13 881 windows, 99 % of that mass, 9 179 of them period 2) on the closed table of `near90` (22.8 M rows there, 199.6 M on all windows): 0.0050. Loop with 3 × 5 blocks and merging: 0.0045–0.0047 at 35.6 M, 0.0041 at 49.2 M, 0.0035 at 70.9 M, 0.0029–0.0030 at 103.1 M.
  Period-2 windows alone on the table of 35.6 M: 0.0017–0.0019. So **60 % of the value came from the places with F(F(x)) ≠ x**, as with 3 × 4 blocks in `near90`.
- **3 × 6 blocks**: the merged table of the round at 49.2 M rows (0.0041) with five letters for every state, 110.8 M rows, 1 287 991 states: with 3 × 5 blocks 0.0029–0.0031 (KKT 1.3·10⁻⁴), **with 3 × 6 blocks 0.0012–0.0019** (KKT 6.6·10⁻⁴, 20 000 iterations, not converged).
- **All windows with five letters for every state and nothing else** (`floor_base5`): 1 118 481 states, 36.4 M vertex orbits, **1 020 229 378 rows**: the least a tie on 3 × 6 blocks needs while every state has to know five letters. It fits on 16 GB only with the solver on the nearly tight rows; being solved (`allV`).
- Rows of one table on all windows against its rows on period-2 windows (table of `allT` round 9): 69.8 M against 8.6 M (folded with the exchange of the generations), a factor 8. Period 2 closed at 558 M. So several 10⁹ rows are to be expected: more than this card holds.
- **Cards on Great Lakes** (`sinfo`, `sbatch --test-only`; nothing submitted): `gpu-rtx6000` (12 nodes, 8 RTX PRO 6000 Blackwell each, 96 GB a card, 1.5 TB host memory), `spgpu` (A40, 48 GB), `gpu_mig40` (A100 slices, 40 GB). The rows are numbered in 64 bits, the vertices in 31, the states in 25.
  `csrc/implicit_rows.cu` compiles for all of them with `cuda/12.8.1`; torch 2.5.1 of the container has no code for Blackwell.

### 2026-12-27, 02:10: two lost GPU hours, and the first round with the tie on 3 × 6 blocks

- **Lost time.** The solve of all windows at 1.02·10⁹ rows (five letters, no other memory, start 0.0246) hung after its first 2 500 iterations. The solver on the nearly tight rows looks for a slack below which few enough rows lie; violated rows count whatever the slack is, and after a coarse start they alone were more than the card holds, so the search never ended. It held the card from 00:11 to 02:10. `slack_bound()` in `search/strip_fast_lp.py` now ends in every case (then only the worst violated rows join); `tests/test_slack_bound.py`.
- **13 881 windows, tie on 3 × 6 blocks**, round 1 of `m99w6`: 0.00100 (dual 0.00135) at 146 M rows after 20 000 iterations, KKT 3.5·10⁻⁴, so not converged. With 3 × 5 blocks the loop read 0.0029–0.0030 at 103 M. Merging leaves 131 M rows; round 2 runs.
- **All windows with 3 × 5 blocks stalled** at 0.0056 (407 M rows). Its last round merged (171 772 → 133 071 states, 369 M rows) and given five letters in every state has 1 356 341 states: the first table for 3 × 6 blocks, and the seed of unit `292`.
- The sample of main memory: `strip_coarsen.py` 23.1 GB for 407 M rows (57 bytes a row).
- **All windows, 3 × 6 blocks, from the merged round 5 of `allW`**: 1 356 341 states, 90 544 643 vertex orbits, **2 660 994 824 rows**, seven times the merged table's 369 M (the estimate from the states alone, 1.24·10⁹, was wrong). More than the 16 GB card holds even with `ROWGEN`. Unit `292` now asks for a 96 GB card (or an H200), seed on turbo.
- **How concentrated is the gain of the wider tie?** On the table of 110.8 M rows the dual with 3 × 5 blocks differs in time by 0.0015 on 5 columns (it is asked to be 0) and by 0.085 on 6. Its pairing with the Θ of 3 × 6 blocks, 0.0037, is the gain by context: 5-column contexts 1 117 of 16 896 hold half, 4 669 hold 90 %; 4-column contexts to extend 284 of 2 176 and 986. Against the rows on all windows: see roadmap 3.0a. A factor 1.5 at best, not built.
- **Merge step** (`strip_coarsen.py`): only rows that carry a multiplier are carried (2 % of them), the edge files stay on disk. Same output bit for bit on round 2 of `m99w6`; 3.3 GB instead of 11.2 GB.
- `m99w6` round 2: 0.00078 (dual 0.00102) at 180.2 M rows, KKT 2.4·10⁻⁴.
- `m99w6` round 3: 0.00049 (dual 0.00073) at 225.4 M rows. **Its period-2 windows alone, on the same table: 0.00046 (dual 0.00060)** (76.7 M rows). So with 3 × 6 blocks nearly all of the value is the period-2 part (with 3 × 5 blocks 40 %): the tie is wide enough here, memory is short.
  Is that part memory, or the tie being weaker than the exchange of the generations? Memory: the dual on the period-2 windows is symmetric under the exchange up to 0.0005 on pair words of five columns and 0.0012 on six (total variation), though the tie only asks for one generation. In the whole dual of round 3 the exchange changes 0.010 of the five-column and 0.015 of the six-column pair words; x and F(x) alone agree to 0.0002.
- **The GPU tests had been skipped, and hid a fault**: `tests/test_strip_fast_exact.py` needs the files of a closed problem in the environment. With them, the two tests of the certificate failed: since the coupling in time was added (2026-12-26) the exact stage read the field `u` that points of period 2 do not have. Fixed. The certificates made so far are not affected (it stopped with an error, it did not certify anything wrong).
- `m99w6` round 4: 0.00022 (dual 0.00048) at 281.2 M rows; round 5: 0.00007 (dual 0.00031) at 346.1 M (KKT 2.3·10⁻⁴: 20 000 iterations no longer converge it).
- The table of round 4 on more windows: 31 154 windows (99.9 % of the dual's mass), 1.05·10⁹ rows, 3.7 times those of the 13 881.
- `solve_rows` once more: from a bad start the violated rows filled the card and left no room for the rows that carry a multiplier. Those are now counted first. All GPU tests of `tests/test_strip_fast_exact.py` pass (8, one of them new: a start that violates more rows than fit).
- `m99w6` round 6: −0.000003 (dual 0.00015) at 426.0 M rows after 20 000 iterations; continued to 31 360: dual 0.00012. The value looks like 0, not settled. The exact stage was started on it.
- The table of round 4 on **all** windows: 156.9 M vertex orbits, **4.85·10⁹ rows**, 17 times those of the 13 881 windows (281 M). So the full problem closes, if it does, at 5·10⁹ rows or more with this method: the upper end of what was expected.

### 2026-12-27, 03:20 to 03:55: a tie with bounds, so that states need not know five columns. It does not save rows

- **Idea.** A state that knows only n < w − 1 columns uses U_n − L_n in place of Θ − Θ, with U_n ≥ Θ ≥ L_n on every continuation (`TIME_BOUNDS=1`; `strip_time_words.py`, `strip_fast_lp.py`). Sound, no letters forced on any state, no new rows of the graph. It looked good in advance: in the merged table of all windows (369 M rows) 72 % of the dual's mass lay on vertices that know five columns or more, and those are 13 % of the rows.
- **Result.** All windows, that merged table with bounds up to 3 × 7 blocks: 0.0061–0.0062, no better than 0.0056 at 407 M rows with the exact tie on 3 × 5. The 407 M-row table (four letters in every state) with bounds up to 3 × 7: 0.0051–0.0058 when stopped, heading for about 0.0054. Sector of 9 066 windows with merging: 0.0073 at 2.80 M rows, against 0.0032 at 2.35 M with the exact tie.
- **Why.** The mass was where the tie was, not where it is needed: once a shallow state does not enforce the tie, the dual moves there (on the sector its mass on windows outside period 2 went from 0.2 % to 8 %). A share of the mass measured in one dual says little about a relaxation. The same doubt holds for the estimate of a tie that is wide only in some contexts (above): its factor 1.5 is an upper bound.
- Kept as an option, off by default, with tests (`tests/test_strip_time.py`, `tests/test_strip_fast_bounds.py`); the exact stage and the checker do not know it.
- **Exact stage on round 6 of `m99w6`: no certificate.** Stopped after 34 000 iterations of phase 2 (19.7 M nearly tight rows, 1 212 s): residual 1.7·10⁻³ and falling slowly, dual value drifting steadily from −197 to −147. The run on all period-2 windows (`gl-allM/deep9`), which gave a certificate, had a residual of 10⁻⁶ at that point, from a warm point converged to 10⁻⁷; here the warm point was converged to 1.3·10⁻⁴ only. Either the start is too rough or the value of round 6 is slightly above 0 (at most about 0.00012); this run does not tell which. Rule for the next: solve a round to 10⁻⁶ or better before the exact stage. Round 7 (528.6 M rows) took the GPU at 04:12.
- **Round 7 of `m99w6` closes in floating point**: 528.6 M rows (45.1 M vertex orbits, 1.83 M states), η = −0.000011, dual −0.000001, KKT 9.8·10⁻⁶ after 26 496 iterations (989 s, V100). So on these 13 881 of the 94 592 windows (99 % of the mass of one earlier dual; 9 179 of the 44 919 windows of period 2, 4 702 others) memory and the 3 × 6 tie are enough. It says nothing yet about the other windows. Not exact yet. The solve goes on to KKT 10⁻⁷ before the exact stage.
- Round 7 solved further: η = −3·10⁻⁹, dual 10⁻⁹, KKT 4.3·10⁻⁷, worst row violation 1.6·10⁻⁵ after 62 080 iterations (20 more minutes). Exact stage started from there.
- **`strip_big_lp.py` (`BIG=1`)**: solver on the nearly tight rows whose full table stays in the computer's memory and passes through the card in pieces, for tables beyond about 1.4·10⁹ rows on 16 GB. Same kernel; residuals bit for bit those of `FastOp` (`tests/test_strip_big.py`, 3 passed on a table of 323 497 rows). Not yet run on a large table.
- **Merging and the letters of the tie.** `strip_coarsen.py` merges away letters that carry little; the loop's next split gives them back, but the merged table itself cannot be solved with the 3 × 6 tie. Counts made on such a table (1.06·10⁹ rows on 31 154 windows, 2.91·10⁹ on all) do not count for the tie. With `TIE_KEEP=1` every state keeps the letters it knows: round 7 merges from 1 825 875 to 1 480 701 states and from 528.6 M to 333.1 M rows on the 13 881 windows. Counts on more windows with that table follow.
- **Row counts of the table that closes the 13 881 windows** (round 7 of `m99w6`, merged with the letters of the tie kept, 1 480 701 states): 333.1 M rows on those windows, 1.144·10⁹ on 31 154 windows (59.2 M vertex orbits), **4.647·10⁹ on all 94 592** (146.1 M). For comparison, round 4 before merging had 281 M, 1.05·10⁹ and 4.85·10⁹. So merging every round keeps the full problem near 5·10⁹ rows although the memory is much deeper; whether that table brings all windows near 0 is not known.
- **13 881 windows of all periods: η = 0 exactly** (`results/strip-time-sector-m99-exact`). Exact stage from the round 7 point: phase 2 converged after 77 504 iterations, 377 340 tight rows, none between; elimination 60 s; all 528 622 627 edge orbits checked in integers. **Independent checker: CERTIFIED**, 1 078 756 299 step edges, 10 sweeps from the certificate's own potentials. So every oscillator of any period that shows only these windows has density ≤ 1/2. The second closed sector after `near90` (9 066 windows).

### 2026-12-27, 05:55 to 07:15: more windows on the closed table. A rough start does not work at 10⁹ rows

- 31 154 windows (1.144·10⁹ rows) with the streaming solver: no value. Raising h over the new windows (120 sweeps) spoiled the point, and the choice of rows swung between 50 and 500 million, because old rows without a multiplier were dropped and came back at once. Fixed in `strip_big_lp.py` (old rows go by slack, longer stretches only once the choice has settled); new tests from a start at 0 with room for 60 % and 35 % of the rows pass (5 tests).
- 18 899 windows (543.6 M rows) with all rows on the card, same kind of start: η went to 1.2 and fell by 0.03 per 1 400 iterations; stopped. Refining a table keeps every row satisfied, adding windows does not, and at this size the solver repairs a rough start far too slowly.
- **Start by levels** (`LEVELS=` of `strip_letter_loop.py`, `hpc/tools/levels.sh`, `search/strip_over.py`): solve the table of the last five letters on the larger window set from nothing, then go to finer tables that refine it. Works: the lifted point has η = 0.0130 and a worst row violation of 8·10⁻⁶, and falls steadily.

| table | 13 881 windows | 18 899 | 31 154 | all 94 592 |
|---|---|---|---|---|
| last five letters (1 118 481 states) | | 13.6 M rows, 0.0130 | 50.6 M, 0.012 | 1.02·10⁹ |
| in between: round 7 merged giving up 30 % (`all_w6_mid.npz`, 1 217 815 states) | | 164 M, 0.0033–0.0036 | 360 M, 0.0041–0.0047 | **1.99·10⁹** (64.4 M vertex orbits) |
| round 7 of `m99w6`, merged | 333 M, 0 before merging | 544 M, 0.0020–0.0029 (not converged) | 1.14·10⁹ | 4.65·10⁹ |

  (Rows without a value: not solved. The merged round 7 table was not solved on the 13 881 windows; unmerged, with 529 M rows, it gives 0.)
- The value depends on the windows: the same table that brings 13 881 windows to 0 leaves 0.002 to 0.003 with 5 018 more. Three times the rows of a memory made for the old windows take only a quarter off the value there. So the memory has to be chosen on the windows it is for. A loop on the 18 899 windows from the in-between table (`m995t`) is running to measure that.
- Unit `292` rewritten accordingly: it makes its own start on all windows from two small tables in `hpc/units/data` (1.99·10⁹ rows instead of 2.66·10⁹, no seed files), then splits where the dual of all windows asks for it.
- **Which start for unit `292`?** The memory of the in-between table was chosen on 13 881 windows, that of the older seed (3 × 5 loop on all windows, round 5 merged, then five letters in every state; 2.66·10⁹ rows on all windows) on all of them. On 31 154 windows: 0.0041–0.0047 at 360.2 M rows for the in-between table, 0.0040–0.0049 at 449.4 M for the older one (both 25 000 iterations, KKT 6–9·10⁻⁴). The same value for 25 % more rows: the unit keeps the in-between table.
- **Memory chosen on the windows it is for pays** (loop `m995t`, 18 899 windows, from the in-between table): round 1, 0.0023–0.0025 at 217.9 M rows (164.5 M: 0.0033–0.0036). The table whose memory was chosen on 13 881 windows needs 544 M rows for 0.0020–0.0029 there. Round 2: 0.0018–0.0020 at 273.5 M rows (KKT 2·10⁻⁴). The two rounds took 30 % and 21 % off for 32 % and 25 % more rows.
- **Lean, every oscillator: density ≤ 0.504732072** (unit `290`, 08:25): `StripRegular.oscillator_density_Osc2 (p) (hp : 0 < p) (x) (hx : life^[p] x = x)`, axioms propext, Classical.choice, Quot.sound (`results/lean-all-Osc2`; before: 0.506414443). First use of `TabCert2W.density_timedW` (tie on 3 × 4 blocks) on real data.
  In the unit the last module failed: its closing rewrite named `Osc2T.eta`, the theorem has `Osc2TW.eta`. The exporter wrote that for every certificate with wider blocks, so `StripOsc3Final` (unit `291`) had it too; both files and the exporter are corrected, and `tests/test_strip_lean_timed_final.py` fails on the old exporter. `StripHalf` (units `288`) is not affected: its theorem is about `HalfT`.
- **The last modules of the period-2 export fit their blocks** (`search/strip_lean_assembly.py`, new, 2.5 minutes): the statements of the 4 738 unbuilt block modules with placeholders for their proofs, in a folder outside the checkout, and the real `StripHalfEdges` and `StripHalfFinal` compiled against them. Both compile, and `period2_density_Half` has the statement wanted: density ≤ 1/2 + ε for every x with life (life x) = x. Its axiom list names the placeholder, as it must: this proves nothing about the blocks. It rules out a mistake like that of `StripOsc2Final` before the units `288a`–`288f` are run.
- **Loop `m995t` (18 899 windows), round 3**: 0.0014–0.0016 at 353.1 M rows (KKT 1.7·10⁻⁴). The loop on the 13 881 windows read 0.0010–0.0014 at 145.9 M rows and needed 3.6 times as many for 0. If this one goes on like that it needs 1 to 1.5·10⁹ rows (an extrapolation), two to three times the 0.53·10⁹ of the smaller set, for 36 % more windows.
- **Every oscillator: density ≤ 0.502770960, exact and certified by the independent checker** (09:08; before: 0.504248291). Round 5 of `allW` (all 94 592 windows, 3 × 5 blocks, 407 490 471 rows) had only its floating-point value. Its point as it was gave 0.503033372 in integers; solved on from 4 352 to 30 000 iterations (8 minutes, LP 0.005462–0.005481) it gives η ≤ 46489/2²³ with denominators 2²⁴, and 0.502763526 with 2²⁹ (that one without an independent check). Checker: 27 314 025 vertices, 830 271 512 step edges, 8 sweeps from the certificate's potentials, 6.5 minutes (`results/strip-all-periods-Osc5`).
  Rule: a loop's last round is to be made exact when it ends. This bound could have been had last night.
- **Lean form of it, `Osc5`** (09:17, 15 minutes from the certificate's own potentials instead of over an hour): 27 313 960 vertices, 830 268 032 edges, 425 data modules, 3 385 modules of checks, 7.1 GB. A module of 8 192 vertices has about 250 000 edges, as in `Osc2`, where one took 683 s on average: about 630 process hours, so eight parts (`294a`–`294h`) of about 4 h on 20 cores. Unit `291` (0.504248291) is not needed any more.
- **How the rows grow with the windows** (loop `m995t`, round 4: 0.0011–0.0013 at 454.8 M rows). The smaller set (13 881 windows, closed at 529 M) had the same dual value at 151 M rows, so 36 % more windows cost **3.0 times the rows** (the factor in rounds 1 to 3 could not be read: the values were above the smaller loop's first). In proportion that is 1.6·10⁹ rows for 0.
  Drawing the last two rounds on (linear in log rows) gives 0.65, 0.97 and 1.4·10⁹ after rounds 2, 3 and 4: the estimate itself rises. The smaller loop did the same (0.35, 0.40, 0.43, 0.50, 0.53·10⁹), so 2·10⁹ is more likely than 1.4.
  For all 94 592 windows, five times as many, that points far beyond the 5·10⁹ expected so far and beyond any card at hand. Two points of one curve, so an indication, not a proof; but unit `292` is not worth its queue time as a way to 0.
- **Loop `m995t` (18 899 windows), round 5:** 583.2 M rows, 0.00088 (primal) to 0.00106 (dual), KKT 1.8·10⁻⁴, not fully converged. Round 4 was 0.0011–0.0013 at 454.8 M. Stopped during the split for round 6, to free the card for the tests below.
- **A stronger link in time, two ideas on small LPs** (no memory, floating point). The window list was rebuilt from the rule alone, independently of the strip programmes: 94 592 pair windows, 44 919 of period 2, 3 103 classes, as before.
  - *Soft exchange* (`search/strip_soft_swap.py`): freq(u) ≤ freq(swap u) + freq(u with F(F(x)) ≠ x somewhere on the block), for pair words u on 2 × m blocks. Proof: if F(F(x)) = x on the block, the pair there one generation later is swap u; average over the generations. It is no substitute for the tie of x and F(x) (alone: 0.276 against 0.032 on 3 × 3 windows) and adds nothing to it: no change on 3 × 3 windows; on 3 × 4 windows (49 964 windows, period 2 at 0, tie on 3 × 3 blocks) 0.00399 → 0.00395, with solver bounds 0.00399–0.00403 and 0.00395–0.00402, so not distinguishable. In that optimum 7 % of the cells have F(F(x)) ≠ x, so the right side is large. Dropped.
  - The *width of the tie* matters there: on the same 49 964 windows 3 × 4 blocks give 0 within tolerance (−0.0003 to 0.0005) where 3 × 3 blocks give 0.0040.
  - The exchange-like tie on one row, law(x_i, y_i) = law(y_i, z_i) on the centre row, is a consequence of the tie of x and F(x) on the 3 × w block, because the inner centre row of z is a function of y. Nothing to gain.
  - *Three generations* (`search/strip_three_generations.py`), 3 × 3 windows (x, y, z). Gluing (x, y) and (y, z) along y shows that the tie of the pairs alone adds nothing; the gain is the shift invariance of the triples. Sets: all windows without 11 to 20 classes, so that period 2 just closes (`results/three-generations/classes_removed.json`), and of these the N of least reduced cost, which keeps the value with two generations.

    | set | windows | period 2 | two generations | three generations | triples |
    |---|---|---|---|---|---|
    | 1 | 12 000 | 0 | 0.0071306 | 0 | 358 627 |
    | 2 | 12 007 | 0 | 0.0087785 | 0 | 354 404 |
    | 2 | 20 003 | 0 | 0.0087785 | 0 | 927 603 |
    | 3 | 12 004 | 0 | 0.0063654 | 0 | 362 707 |
    | 4 | 14 006 | 0 | 0.0039387 | 0 | 477 184 |

    With 8 000 windows all three-generation LPs are infeasible, but so is period 2: no information. Two generations on 3 × 4 windows also give 0 on these sets, with fewer variables (53 275 windows for set 2), so this shows that the third generation is a strong link, not yet that it is the cheaper one.
  - *The whole of set 2* (94 440 windows, 18 910 792 triples, 2.4 M variables, on the GPU): −0.0010 (primal), −0.0006 (dual), at most 0.0018 in floating point, KKT 2.8·10⁻³ after 7 232 iterations. Two generations: 0.0088.
  - *How much of z neighbouring windows must share* (`LINK=`; the shared block has 3 × 2 cells). `none` gives back the two generations exactly (0.0087785), as the gluing argument says it must.

    | link | set 1, 12 000 | set 2, 12 007 | set 3, 12 004 | set 1, 24 004 | set 2, 24 003 | set 3, 24 003 |
    |---|---|---|---|---|---|---|
    | none (two generations) | 0.00713 | 0.00878 | 0.00637 | 0.00713 | 0.00878 | 0.00637 |
    | `flag`: z = x on the block or not | 0.00657 | 0.00839 | 0.00538 | | | |
    | `few1`: where z ≠ x, if at ≤ 1 cell | 0 | 0 | | 0.00177 | 0.00316 | 0.00005 |
    | `few2`: at ≤ 2 cells | 0 | 0 | | 0 | 0 | 0 |
    | `row`: z on the centre row | 0 | 0 | | 0.00051 | | |
    | `full` | 0 | 0 | 0 | | 0 | |

    Empty: not tried. `row` is what a strip of two generations sees by itself once it remembers enough columns, so part of the gain is there already in the strips.
  - Two generations on 3 × 4 windows give 0 on set 2 with 24 000 windows too. No set has been found yet on which two generations with 3 × 4 blocks keep a gap while period 2 closes on 3 × 4 windows; that is the case the strips are in, and the one to look for next.
  - Tests: `tests/test_strip_soft_swap.py` (4 pass): the inequality and both ties on real cycles of small tori, also of period > 2; the counts of the window list.
- **GPU tests of the exact stage** (`tests/test_strip_fast_exact.py`, with round 38 of `gl-X47-letters`): all 8 pass (299 s), among them the four not repeated since the solver was restructured.
- **Looking for a set where two generations stall on 3 × 4 windows:** none yet. On 64 928 windows (seven classes taken away, so that period 2 just closes on 3 × 4 windows; 1 318 818 windows of 3 × 4) the tie on 3 × 4 blocks gives 0 (3·10⁻⁷, KKT 4.8·10⁻⁷). So on 3 × 3 windows a gap beyond period 2 is common, on 3 × 4 windows none of the sets tried (up to 65 000 windows) has one if the tie is as wide as the window. The strips do have one, on longer memory: a set for the third generation must come from there.

### 2026-12-27, afternoon: new roadmap; the note [AP] on every period at once; first audits (V100 16 GB, 5 cores, 100 GB)

- `ROADMAP.md` rewritten: the all-period line of the old roadmap (now `docs/archive/ROADMAP_2026-12-09_to_2026-12-27.md`) merged with [AP] (`paper/periodall_01_at_once_roadmap/`). Main line: marks for F(F(x)) ≠ x, ties on pairs of generations, memory forgotten at defects, rows regenerated.
- Cluster: the six parts `288a`–`288f` of the period-2 Lean check and the test `293` of `Osc5` have passed; `288` (assembly, axiom audit) started 15:43.
- **A.3, definite tables** (`search/strip_definite.py`: merge states with equal transition rows until one class is left). `near90` round 14: L = 15; `m99w6` round 7: L = 31 (as in [AP]); five-letter table: L = 5; in-between table of unit `292`: L = 30. **The closed period-2 table on all windows is not definite**: 1 372 236 states, 5 809 636 rejected steps, 34 567 classes stay apart after 33 rounds. So its certificate does not carry over to the sea of a larger set as it stands.
- **A.1, time defects on tori** (`DEFECTS=1` of `csrc/cycles.c`): all 176 lattices with at most 24 cells, 6 411 cycles with a cell where F(F(x)) ≠ x, **none of density 1/2**. Largest (2·density − 1)/(defect frequency): −1/6, a cycle of period 11 on the lattices (1, 11, 0) and (2, 11, 1); −1/5 (period 30) on 10 and 20 cells; −1/4 on 7, 14, 16, 18, 21 and 24. So the constant of the Peierls inequality in time is at most 1/6.
- **The ceiling of what forgetting at defects can save**: on the table of `m99w6` round 3 the period-2 windows alone have 76.7 M of the 225.4 M rows (measured 2026-12-27, 02:10 entry), so a factor of 3 there; about 8 on all windows.
- **Marked strips for every period (P.1)**: `csrc/marked_orbits.c` (graph; asks that (y, z) is a window too), `csrc/marked_rows.cu` + `search/marked_lp.py` (solver, 17 bytes a row; coupling on blocks (x, y, z), tie Theta(x, y) - Theta(y, z)), `search/marked_graph.py`, `search/marked_sea.py` (tables), `search/marked_split.py` + `csrc/marked_defect.c` + `search/marked_loop.py` (split loop). Test `tests/test_marked_strips.py`: for arbitrary values of all unknowns the rows of six oscillators on tori (a glider among them), over their eight images, sum to chi - eta.
- With the last 3 or 4 letters as memory the marked value on `near90` equals the unmarked one (0.02439, 0.01508) and the dual has no defects: at this size everything is period 2.
- **`near90`, `m99` are not closed under the exchange**: of their 5 853 and 9 179 period-2 windows only 3 987 and 6 279 have (y, x) in the set, and only those survive in the sea. Closed sets: `near90c` (10 932 windows, 7 719 of period 2), `m99c` (16 781, 12 079). The two-generation loop on `near90c` (3 x 5 tie, merging): 0.0008 at 41 M rows, not closed; `near90` had closed at 11 M. Period 2 alone on it without letters: 0.0041 at 8.3 M folded rows. A marked loop from 3-letter words: 0.0067 at 8.4 M rows, three times worse than the unmarked one.
- **A closed sea and short memory at defects closes `near90` at the first solve**: sea = the closed table of `n90w5m` round 15, reset at every mark to the last 4 letters: -0.000003 (dual 0.000006, KKT 9e-6) at 30.4 M rows. With 3 letters, or without the wide tie: -0.00001 to -0.00003 (dual 0.0002, 30 000 iterations, not converged). Approximate solves, not certificates.
- **Where the rows go** (that graph with 3 letters, 27.8 M): sea without a mark now 8.2 M, sea with the first mark now 13.6 M, one pair in the sea 5.8 M, both at a defect 0.2 M. All windows with the closed period-2 table as the sea, before trimming: 177 M vertex orbits, 21.6e9 rows = 2.4e9 + 13.4e9 + 5.7e9 + 0.12e9 (`R/gl-marks/allcount/all.log`).
- **Leaving the sea before the defect** (`drop_table`): a sea state reads unmarked letters only and steps silently to a three-letter state two letters before a mark. The first-mark rows become one or two silent rows a vertex.
- Set `nd90`: the 3 987 sea windows of `near90` and ALL 49 673 windows that are not of period 2 (53 660 windows): 90.6 M rows without, 30.9 M with the drop.
- **`nd90` closes with three letters at defects**: with the drop and without the wide tie -0.0000100 (dual 0.0000001, KKT 1.0e-5) after 110 000 iterations on 30.9 M rows (`R/gl-marks/nd90/d3q.log`); without the drop 0.00015 (dual) after 70 000 and falling.
- **All windows with the closed period-2 table and the drop: 210 877 683 vertices, 4 574 008 301 rows after trimming** (5.2e9 before, 4 minutes, 34 GB; `R/gl-marks/all_drop`). By kind: both pairs in the sea 2.34e9, one 2.10e9, none 0.13e9. 92 GB on a card: one H200.
- Start from period 2 (`marked_lp.from_period_two`): phi and f as they are, h shifted by f(a', a, b), since the marked programme books the coupling one column later. Unit `295` runs the full problem (`search/marked_unit.py`; seed in `runs/marked-seed`).
- A.1 up to 28 cells: 229 lattices, 16 761 cycles with time defects, none of density 1/2; largest ratio still -1/6.
- **Start from period 2 measured** (nd90 with the closed period-2 table as the sea, 245.3 M rows, 200 s each): from zero KKT 2.9e-3, dual 2.0e-5 after 5 120 iterations; from the period-2 point with OMEGA0=1e-4 1.4e-3 / 3.5e-4 after 5 760, with 1e-5 6.8e-4 / 1.3e-6 after 6 784. Unit `295` uses 1e-5.
- **Row scaling in one byte** (2^((128 - b) / 8)) instead of a float: 14 bytes a row, KKT 3.9e-4 after 6 976 iterations in the same time. Peak memory measured: 12.76 GB (392.4 M rows, 46.5 M columns, 17 bytes), 7.86 GB (245.3 M, 34.7 M, 14 bytes). Full problem: about 85 GB, so 96 GB cards hold it; at 17 bytes 98 GB, too tight.
- The path of unit `295` (build, start, checkpoint, kill, restart) run on `near90c`, all windows of the set with the closed table as the sea: 41.8 M vertices, 392.4 M rows; it went on at the checkpoint's iteration. The generated job had asked for the V100 partition; the unit now names `gpu-rtx6000`.
- `tests/test_marked_strips.py` is skipped without a card: run it with `NVFLAG=--nv`. All 6 pass with the new scaling.
- **P.5 begun**: `search/marked_exact.py` (integer rows with blocks of three generations, pair ties, silent steps) and `csrc/marked_bf.c`. `tests/test_marked_exact.py`: the integer matrix, the 64-bit operator with its transpose, the sweep on the card and the C checker agree on random points (5 pass).
- **P.4 begun**: `GolDensity/StripMarked.lean`, `density_of_marked_strips`: strip potentials for the excess plus the coupling of any observables plus a term in time bound the density of every oscillator. Standard axioms only.
- **First exact certificate with a third generation** (`results/strip-marked-nd90-exact`): 53 660 windows, among them all 49 673 that are not of period 2, eta = 0. Exact stage 7 minutes (44 059 tight rows, none between), 30 941 375 rows in integers. **Independent check holds**: own graph from the table and the windows, not folded, 10 081 662 vertices, 98 204 213 steps, 55 sweeps from zero. The two-generation programme needed 528.6 M rows for 13 881 windows.
- The independent checker `search/marked_check.py` also checks that every word of a row pair has a run chosen by the word alone. `tests/test_marked_exact.py`: it has the same threshold for eta as the exact stage's checker, and refuses a changed phi (7 pass).
- **A weak check found and mended**: the exact stage's test that f sums to 0 took a block for unread if only its flip is stored, and so skipped 1 154 564 of 1 712 093 blocks (seen because its count, 1 712 023 blocks with an unread image, did not fit the LP's 557 459). The independent checker gave such flips another value, which could only make it refuse. Both know the folding now; the certificate passes.
- **Rows that no oscillator reads** (`csrc/marked_prune.c`): a block with an image on no infinite path of the graph occurs in no oscillator; its rows go, and so on. nd90: 30.9 M rows -> 19.3 M (rows with a mark in their block 19.8 M -> 9.8 M) in 8 rounds, 1 630 135 blocks left. Running on the full problem.
- **Pruning on larger sets.** nd99 519.8 M -> 464.1 M rows. All windows, first round: 18 061 404 blocks have all their images on infinite paths, 381 364 do not, so little goes: with all windows nearly every block of three generations is possible as far as strips can tell. The independent checker prunes by itself too; its counts in the first round on nd90 are the pruner's (2 298 334 stay, 1 112 785 go), and the certificate holds again on the 38 448 938 steps left.
- Closed period-2 tables with fewer states: the merged tables of `gl-allM/m9_*` (2026-12-26) do not keep 0 (0.00034 at 219 M rows, about 0.00007 or less at 354 M, KKT 5.7e-5). The sea keeps the closed table.
- The period-2 point of `gl-allM/deep9` (eta -5e-10, KKT 1e-7) is now the start of unit `295`, instead of round 9's (KKT 1.5e-5). Same graph.
- Unit `295` goes on by itself after the solve: exact stage and independent check if the value is at most 5e-5 (`search/marked_unit.py`; the whole path is being run on nd90).
- **Lean**: `density_of_step_bounds` (`GolDensity/StripMarked.lean`): a potential of row pairs that depends on the pair's word alone, a bounded potential of strips and one inequality a step give density <= 1/2 + eta/2 for every oscillator. Standard axioms. Silent steps and look-ahead stay inside the potentials.
- **All windows, pruned**: 208 658 206 vertices and 4 467 762 485 rows, against 210 877 683 and 4 574 008 301 (three rounds, 21 min with 4 threads). 17 727 760 blocks are left, 17 685 203 of them with a mark. Pruning saves 2 % here, so the size of unit `295` stays as it is; its gain is on parts of the windows.
- **Lean, tables with silent steps** (`GolDensity/StripSilent.lean`): `density_of_silent_table`. Hypotheses: a rule that leads every word on (`Good`), states that remember their last three letters (`Remembers`), the inequalities of silent steps (`SilentRows`) and of letters read, a bounded potential on pairs of states. Conclusion: density <= 1/2 + eta/2 for every oscillator. The runs are functions of the word, so no look-ahead is left in the statement. `sum_blockterm_images` (`StripMarked.lean`) lets a certificate give f by its values with sum 0 over the eight images. Standard axioms (propext, Classical.choice, Quot.sound); checked with `lean`, not yet with `lake build`.
- **Lean, marked certificates over letters** (`GolDensity/StripMarkedCert.lean`): `density_of_marked_certificate`. All hypotheses about the certificate are about finitely many states, letters and windows: the rule leads every word on, states know three letters (marks of the last two), silent rows, rows of letters read under the test `showsOK`, f sums to 0 over the eight images, the start. `showsOK_config`: every configuration with windows in the given set passes the test. Standard axioms. The hypotheses were compared with `search/marked_check.py` one by one; two had to be weakened to fit the real table (a state forgets the marks of its oldest letter; the first letter comes without marks), otherwise no exported table would have satisfied them.
- **nd99 (55 952 windows, 464 060 799 rows)**: eta between -0.85e-5 (primal) and 1.61e-5 (dual) after 40 000 iterations (KKT 2.5e-5, 33 min on the V100, 14.59 GB reserved). So 0 within the solver's accuracy; no exact certificate yet.
- **Probes of the remaining windows.** Adding a random part of the 40 932 missing period-2 windows costs less than adding the heavy ones: base nd90 + 1 504 windows 225.7 M rows, + 3 600 276.1 M, + 8 211 404.8 M (after pruning), against 464.1 M for nd99 (+ 2 292 chosen by dual mass). So five sets of 53 660 + 8 200 windows cover every window at least once, and each fits this card. A set that stays above 0 would show before unit `295` runs that the table has to be refined. What they cannot show: an obstruction that needs windows from two different parts. Running (`gl-marks/probe/c1` to `c5`).
- **Lean, folded certificates** (`GolDensity/StripMarkedFold.lean`): `density_of_folded_certificate`, from the rows of one of the pairs (k, q), (q, k). This halves the kernel's work. Standard axioms.
- **What a kernel check of the full certificate would cost** (estimate): the running check of the period-2 certificate has 558 M folded edges in 4 834 blocks of about 45 s, about 60 core-hours, so 0.4 ms an edge. 4.47e9 rows would take about 500 core-hours, 14 hours on 36 cores, if a marked row costs the same.
- **Lean, numbered marked certificates** (`GolDensity/StripMarkedNum.lean`, `GolDensity/StripMarkedCheck.lean`): `density_of_numbered`. The data are functions on natural numbers (table, kinds of states, last letters, flip, phi, block term, tie, window masks, vertices with potentials and targets); the hypotheses are Boolean tests: `startOK`, `stateOK k`, `vertexOK i`, `firstOK`, and the tests of the block terms. Conclusion: density <= 1/2 + eta/(2D) for every oscillator whose windows lie in the set. Standard axioms (checked with `lean`, not `lake build`). This completes the soundness half of P.4. No certificate has gone through it yet, so whether real data pass the tests is still open.
- **The automatic path of unit `295` ran to the end** on the 53 660 windows (`search/marked_unit.py`, 13 min): graph, pruning, solve (89 024 iterations, KKT 4.6e-6), exact stage (eta = 0 over 2^26, 19 275 623 rows in integers), independent check (holds, 38 448 938 steps). So the exact stage works on pruned graphs, and the unit's last two steps are tested.
- **Period 2 is a Lean theorem: `oscillator_density_period2`** (18:57). Unit `288` ended: 5 057 modules of the export `Half`, none failed, axiom audit propext, Classical.choice, Quot.sound; the source files have the checksums of the export. `GolDensity/Period2Half.lean` states it as the target theorem for p = 2 and for every period p of an x with life^[2] x = x (`oscillator_density_le_half_of_period_dvd_2`), same axioms. With p = 1 (Elkies) and p = 3 the conjecture is proved here for the periods 1, 2, 3. Every other period stays open.
- Measured on it: 4 834 blocks of 45 s for 599 189 881 numbered edges, 0.36 ms an edge.
- **Lean, packed marked certificates** (`GolDensity/StripMarkedFast.lean`, `GolDensity/StripMarkedPack.lean`): `density_of_pack`. States, vertices, steps and windows are records in big natural numbers; the tests `fSt k`, `fVert i`, `fPair n`, `fNext a` use raw natural-number operations. Standard axioms (checked with `lean`, not `lake build`). The statement now asks only that the windows of x in all generations lie in the set (the closure under the eight images is one of the tests). No data have gone through it yet.
- **Probe set 1 of 5** (the 53 660 windows and 8 211 of the 40 932 missing period-2 windows; 404.8 M rows): primal -2.5e-5, dual -2e-7, KKT 2.5e-5 after 24 000 iterations: 0 within the solver's accuracy. No sign of an obstruction in this set.
- **Probe sets 2 and 3 of 5** (24 000 iterations each). Set 2: 397.5 M rows, primal -1.2e-5, dual 1.3e-6, KKT 3.8e-5: 0 within the solver's accuracy. Set 3: 409.8 M rows, primal -2.2e-5, dual 1.0e-4, KKT 1.2e-4: compatible with 0, but not converged as sets 1 and 2 are (both bounds still falling); it goes on from its last point after sets 4 and 5.
- **Export of marked certificates to Lean** (`search/marked_lean_export.py`, `csrc/marked_lean.c`): states renumbered, vertices by Lean's own rule (nothing pruned), potentials found again on them, records in shards, blocks of tests, a final module. `nd90`: 196 284 states, 4 875 825 vertices, 37 223 589 letters read, potentials at eta = 0 after 56 sweeps. So the certificate also holds on the larger graph that Lean asks for (a computation in integers; the kernel has not checked it yet).
- A mistake that the kernel found: the certificate counts the cell of the newest column, Lean's test that of the middle one. The exporter now moves the count (only potentials change).
- **What costs time in the kernel** (timed one by one): an operation on natural numbers 1 us or less even on literals of 16 000 bits, a step of a recursor 2 to 6 us, a level of a tree 13 us, a step of a function on lists 100 us and more, and `+`, `*` through type classes on a loop variable milliseconds. Not the size of the literals, as first thought. The tests now use `Nat.add` etc., loops made of `Nat.rec`, and tables in literals; the steps of a vertex are one record. A window's sums 286 ms -> 27 ms, its images 50 -> 3 ms, its first columns 92 -> 15 ms; a state with 64 entries 98 -> 28 ms; a vertex about 6 -> 1.7 ms (small certificate, few letters a vertex, machine busy).
- **A marked certificate through the Lean kernel to the end** (small random one, `Tiny`: 496 windows, 78 785 states, 24 456 vertices): 39 modules, none failed, `StripRegular.Tiny_density` with the axioms propext, Classical.choice, Quot.sound. 16 minutes on 4 busy cores. Its bound is 1/2 + 0.61, so it says nothing about density; it tests the path from the exporter to the theorem. The check of `nd90` (eta = 0) is running.
- **Lean's graph for all windows**: 221 104 122 vertices, 4 864 680 663 steps (counted with `bin/marked_lean`), against 208 658 206 and 4 467 762 485 of the pruned programme.
- **Probe set 4 of 5** (about 400 M rows, 24 000 iterations): primal -2.1e-5, dual 1e-7, KKT 3.7e-5: 0 within the solver's accuracy.
- **Few rows matter** (`csrc/marked_slack.c`). At the solution of probe set 1 (404 793 197 rows, 40 022 443 vertices): slack < 0.001: 1.9 % of the rows, < 0.01: 5.1 % (on 47.7 % of the vertices), < 0.02: 8.1 %; 962 852 rows have a positive multiplier. So the programme on all windows may fit a 16 GB card as a working set: `search/marked_work.py` keeps all rows in main memory and solves on the nearly tight rows that lie between vertices with a row in and a row out.
- **Probe set 5 of 5**: eta 1e-7, dual -3e-8, KKT 2.2e-5 after 24 000 iterations. So of the five sets, which together contain every window, four are at 0 within the solver's accuracy; set 3 has the bounds -2.2e-5 and 1.0e-4 and was not taken further.
- **The working set needs a bound on the moves.** First trial on probe set 1 without one: the small programme (2.5 M rows) reached KKT 5e-6 in 1 000 iterations, but the largest violation on all 404.8 M rows went 0.0008, 2.4, 21 in three rounds. With phi, f and Theta held within 0.005 of the last point (a box in the column step, its share in the dual value) and all rows of slack < 0.04 in the set: 12.0 M rows on 4.3 M vertices after trimming, 0.012 s an iteration, and after one round of 3 000 iterations eta = -9e-7 with the largest violation on ALL rows 2.0e-4, 32 rows above 1e-4. The next round made it worse again (0.009 on a few rows) because the primal weight omega fell to 2e-6; it now has a floor.
- Tests: `tests/test_marked_exact.py`, `tests/test_marked_strips.py` and the tests of the fast solver that need the card in a process of their own (`tests/test_strip_fast.py`, `tests/test_strip_fast_exact.py` with round 38 of `gl-X47-letters`, 8 pass) all pass; in one pytest run together the latter are skipped, because the card admits one process.
- **All windows at once from the mean of the five probe solutions: a failure that taught something.** The mean gains 0.84 a step on some cycles even on the blocks that all or some of the five know, and 6.4 M of the 17.7 M blocks (932 M rows) are known to none of them. Solutions of different parts do not fit together. The job was killed when it tried to collect billions of violated rows; the collection now has a limit.
- **Stages.** From the solution of set 1 (61 871 windows) the set of windows grows by about 2 700 at a time, 12 stages. Pruning a stage on the card gives, for set 1, exactly the 40 022 443 vertices of its own graph. Without pruning the old rows had cycles that gain. Stage 1 (64 600 windows, 45 370 611 vertices): eta 0.001, 0.001, 0.0006 after three rounds (dual 0.0008, -0.007, 0.00007; 16 000 iterations, 19 minutes); rows violated by more than 1: 16.7 M before round 1, 0.27 M before round 2. Not clean yet. Stages 2 to 12 are running.
- `nd90` in the kernel: all 6 modules of states and all 64 modules of windows have passed, and 64 of 149 modules of vertices (22:36).
- **Correction: the eta of a stage's small programme says little.** After three rounds of stage 2 it was 0.0027. With h made best by value iteration on all rows, the same phi, f and Theta have the value 0.042 (upper estimate; 0.031 by the rate at which h keeps rising). The 0.0006 noted for stage 1 above is of the same kind and was not measured this way. On a toy problem with value 0 the first stage loop stopped at 0.54, because it took every step whether it helped or not.
- **Stages that cannot get worse (`search/marked_stages.py`).** The *value* of a point is the least eta for which some h makes every row of the stage hold: h by value iteration on all rows, 40 to 230 sweeps of 0.5 s, since a stage is now a graph of its own (628 M rows at stage 2). A round solves the small programme in a box around the point; the step counts only if the value falls. Stage 2 so far, each round 8 000 iterations: 0.0422, (0.0916 refused), 0.0381, 0.0165, 0.0084. What a step promises is there on all rows only if the working set reaches far enough: with slack cut-off / box = 4 the value got worse, with 10 a tenth of the promise was kept, with 16 two thirds.
- Tests of the working-set solver against `csrc/marked_prune.c`, brute force, Karp's cycle means and a direct solve: `tests/test_marked_work.py`.

## 2026-12-28

- **`Nd90_density` in Lean**: the certificate of the 53 660 windows went through the kernel, 257 modules, none failed, 17.3 core hours, standard axioms (`results/lean-marked-nd90`). A theorem for every period, but only for oscillators that show no other window.
- Stage 2 of the working set (67 338 windows): 0.0085, 0.0032, 0.0028, 0.0023, 0.0016, 0.0012. In the later rounds nearly half of the stage's 628 M rows were in the set (289 M, all the card holds) and a round took 11 to 18 minutes. That does not carry over to all 4 468 M rows. So the plan for this card is changed: go through the stages to the value 0.004 only, then lower the last stage as far as time allows. A positive value on all windows is worth having: rounding costs next to nothing when eta need not be 0 exactly, and any value below 0.0055 gives every oscillator a density bound under the 0.50277 of `Osc5`. The value 0 itself is for unit `295`, which holds all rows on one card.
- Stage 3 (70 074 windows, 64 M vertices, 794 M rows) with every round judged by the value from the start: a mistake. While the new unknowns are 0 the value is 0.83, at which all old rows look slack; the working set left them out, the first step promised 0.04 and gave 0.84, and the box shrank before the value was below 0.39. Now each stage opens with three rounds in which the old rows are chosen at their own small eta and all rows of new blocks are in the set; only then does the value decide.
- `tests/test_marked_work.py`: 10 passed, among them the whole way from stages over rounding (`marked_work_exact.py positive`) to the independent checker on a toy set.
- The new opening from the spoilt stage 3 point diverged. Its old rows alone had the value 0.066 by then (0.0012 at the end of stage 2). An opening needs a clean end of the stage before. Stage 2 was repaired with the measured rounds: 0.0715, 0.0218, 0.0066 in two rounds of 6 000 iterations (about 5 minutes each). The state at the end of every stage is now kept.
- **Stage 3 with a clean opening** (from stage 2 at 0.0021): all rows 0.244, 0.172, 0.098, 0.031, 0.0136 in 68 minutes, then the process was killed: the job may use 100 GB, not the 187 GB of the node, and the whole graph, the stage's graph and the lists of nearly tight rows were in memory together. A stage takes more than an hour and grows, so stages 4 to 12 cannot end in this session. The line is stopped at that point (`run_2.npz`, `run.npz` on scratch).
- **All windows over a smaller period-2 table (new, P.6).** The size of the whole problem comes from the closed period-2 table. The loops for period 2 left a table and a certificate of every size, and the marked programme can take any of them as its sea; its value is then at least that of the table in period 2, but all 94 592 windows fit on this card at once. Rows after pruning (period-2 rows, period-2 value): round 16 of `gl-all-letters` 356.9 M (18.8 M, 0.0049); round 21 499.7 M (36.2 M, 0.0029); round 24 628.3 M (53.0 M, 0.0021); round 26 737.4 M (67.6 M, 0.0018); merged tables of `gl-allM`: 1 1.40·10⁹ (160 M, 0.0007), 5 2.05·10⁹ (261 M, 0.0002). About 260 M rows do not depend on the table. The formula 14 bytes a row + 64 a vertex + 4.6 GB held (12.0 GB at 499.7 M rows), so a 40 GB card takes 1.9·10⁹ rows.
- **Round 21, all windows, whole on the V100** (0.0455 s an iteration): 0.0063 (primal) / 0.0074 (dual) after 30 000 iterations, KKT 1.1·10⁻³; with the rejected words of the larger table (532 M rows) and 14 000 more, 0.0066 / 0.0071. So about 0.007, more than twice the table's own 0.0029, and worse than the 0.0055 of two generations with a tie on 3 × 5 blocks.
- **The first certificate for all windows with a third generation, through the whole path**: the point of round 21 has the value 0.0113 on all rows; rounded over 2²⁶ every one of the 499 697 837 rows holds in integers (80 s), and the independent checker accepts it on its own graph (39 868 159 vertices, 998 293 704 steps, 18 sweeps, 24 minutes with 4 threads): density ≤ 0.505653694 for every oscillator. Weaker than the known 0.502770960, but the path from the solver to the check works at this size.
- **Joint tables** (`search/strip_joint_table.py`): the pairs of states that a word reaches in two tables. The joint table refines both, so a solved point over the small table goes to it unchanged, multipliers included. In a marked graph a rejected letter makes the run forget, so both tables must reject the same words first (`rejections:`; the tables of rounds 21 and merged 3 differ in 6 152 of 7 M entries). Lifted from 21.3 M to 71.5 M vertices (1.66·10⁹ rows) the value on all rows is the same.
- An error found on the way: `lift` in `search/marked_lp.py` turned the letter of a silent step upside down, as if it were a column, and stopped with "a row over none of the coarser graph". Corrected; the new version touches only rows with a multiplier and agrees with the corrected old one to the last bit (167 M rows).
- **Rounds with a working set on those 1.66·10⁹ rows**: value 0.0097, 0.0090, 0.0077 in two rounds of 6 000 and 9 000 iterations (18 minutes). The working set is good (value on its rows 0.0076), but the programme itself falls slowly: 0.0066, 0.0064, 0.0064, because only rows with slack < 0.096 fit and so no unknown may move by more than 0.0054. Stopped after two rounds.
- **What the excess is made of** (multipliers of the round 21 solve; walks of 16 M steps): 82 % of the columns have both row pairs in the sea and gain 0.021 a column, seven times what period 2 allows over this table; the rest loses. Sea stretches are 26 columns long on average, but a sixth of the sea lies in stretches of 80 columns or more, and those gain as much a column. So these are long bands of period 2, a few rows high, between rows of defects, not short pieces between defects. On the 55 952 windows of `nd99` (all that are not of period 2 and 6 279 that are) nothing of the kind: over the table of round 26 the value is 0.0013 / 0.0018, that of the table.
- **The value on all windows depends little on the sea.** Whole solves on the V100, primal / dual: round 9 (period-2 value 0.0094) 0.0081 / 0.0097 at 160.2 M rows; round 16 (0.0049) 0.0067 / 0.0080 at 356.9 M; round 21 (0.0029) with more rejected words 0.0066 / 0.0071 at 531.7 M. None is fully converged (KKT 5·10⁻⁴ to 2·10⁻³), so the slope is uncertain, but a line through them does not go to 0 with the period-2 value. Probe set 1 (61 871 windows, 0 over the closed table) over round 21: 0.0013 / 0.0020. So the cost comes with the other 32 721 windows of period 2.
- **Where memory is missing** (`csrc/marked_defect.c`, now with silent steps; checked against a computation by hand in `tests/test_marked_split.py`): the disagreement of the two strips that share a row pair, one letter further back. Round 21: 0.079 in all, of which 0.040 at the states next to a mark (10 % of the mass), 0.009 just before one, 0.028 in the sea (84 % of the mass). Splitting for 5 % more rows separates 61 % of it, for 20 % more 90 %. This memory was never chosen for this problem.
- **Growth loop on all windows** (`marked_loop.py`, `PRUNE=1`): one split from round 16 (356.9 → 413.2 M rows) gives 0.0064 / 0.0071, what the period-2 loop's table needs 532 M rows for. Started again from the small round 9: 0.0085 / 0.0090 at 194.9 M rows.
- The tie of x and y on 3 × 4 blocks beside the pair tie costs no rows: 0.0077 / 0.0095 instead of 0.0081 / 0.0097 on round 9 after the same 16 000 iterations. Started from a solved point it did not converge (the step weight ran off to 7·10⁻³).
- **The growth loop from the small table pays per row.** All 94 592 windows, from round 9 (160 M rows, 0.0081 / 0.0097), 8 000 to 9 000 iterations a round, primal / dual:

  | round | states | rows | value |
  |---|---|---|---|
  | 1 | 98 624 | 194.9 M | 0.00847 / 0.00896 |
  | 2 | 110 333 | 236.7 M | 0.00785 / 0.00813 |
  | 3 | 117 288 | 261.1 M | 0.00725 / 0.00738 |
  | 4 | 124 552 | 288.0 M | 0.00675 / 0.00684 |
  | 5 | 132 626 | 317.5 M | 0.00638 / 0.00639 |
  | 6 | 141 377 | 349.9 M | 0.00605 / 0.00602 |

  Tables taken over from period 2 needed 532 M rows for 0.0066 / 0.0071. From round 2 to 6 the dual falls about like rows^-0.76; that is a fit of five points, and a power law does not reach 0, so it says nothing yet about whether 0 is reached.
- **Round 4 exact and checked**: value on all rows 0.007651 (the programme had 0.006753; its rows were violated by up to 1.5·10⁻³), integers eta = 513699 / 2^26, independent checker HOLDS on 18 555 694 vertices and 574 899 207 steps, 20 sweeps, 18 min: density ≤ 0.503827356 for every oscillator, not a Lean proof, weaker than the known 0.502770960. So a point needs a value about 0.001 below the goal, or a longer last solve.
- **For a larger card**: `search/marked_grow.py` (seed file, loop, last solve, integers, check), unit `296`. Tested whole on the 53 660 windows of `nd90` with a small row limit (exact and checked, 0.503633566 there), and with two interruptions. The second one found a fault: after round 3 `marked_loop.py` began again at round 1 when restarted, because the points before the last two are deleted. Fixed, with a test (`tests/test_marked_loop_restart.py`). Also: the exact files are now written in one step, and a unit job with `"retry": true` that ended with an error is run again by the next job of the chain.
- **Rounds 7 to 10** (splitting only): 385.6 M rows 0.00568 / 0.00569; 424.8 M 0.00544 / 0.00544; 467.9 M 0.00517 / 0.00518; 515.5 M 0.00499 / 0.00495. The slope gets flatter: rows^-0.5. The value on all rows of round 8 was 0.006566, 0.0011 above the programme, so a bound needs a longer last solve.
- **Merging for marked tables** (`search/marked_coarsen.py`, in the loop with `MERGE=0.25`): states with the same steps, last letters and kind are merged if what that costs (mass times the distance of the potentials from their mean) is less than a quarter of what the freed rows are worth. The solved point goes along; the multipliers stay balanced to the last digit and stay on the same windows (`tests/test_marked_coarsen.py`, random circulations, also with silent steps).
  - Is the cost right? On `nd90`, 12.8 M rows with the value 0.00705 / 0.00707 became 7.7 M rows with 0.00703 / 0.00714 after 20 000 iterations each: at most 1 % for 40 % of the rows, estimated 1.1 %.
  - All windows, after round 10: 515.5 M → 442.3 M rows (-14 %) for 0.00009.
  - **At a fixed size the value goes on falling.** `nd90` with at most 9 M rows: rounds 3 to 6 at 8.1, 9.0, 8.9, 8.8 M rows: 0.0089, 0.0075, 0.0064, 0.0058 (dual). Splitting only needed 12.8 M rows for 0.0074. How far this goes is being measured with 20 M rows.
  - The first carried point was bad (0.19 on all rows): states without mass had potentials that differ by up to 5. Now a family is left alone if a potential would move by more than `MOST=0.1`; costs hardly any savings on all windows (15.1 → 14.6 %).
  - Whole path with merging and an interruption in round 4 on `nd90`: exact and checked, 0.503609493 there.
- **Does the loop with merging reach 0?** 53 660 windows (`nd90`), at most 20 M rows, 8 000 iterations a round, primal / dual: 10.4 M rows 0.0050 / 0.0052; 11.1 M 0.0042 / 0.0044; 12.1 M 0.0030 / 0.0036; 13.4 M 0.0018 / 0.0022; 15.1 M 0.0012 / 0.0019; 16.5 M 0.0006 / 0.0010. The closed period-2 table with three letters at defects needs 30.9 M rows for 0 there. Still going.
- **All windows with merging**: round 11 at 534.7 M rows 0.00491 / 0.00482, round 12 at 566.8 M 0.00474 / 0.00464, round 13 at 603.1 M 0.00466 / 0.00451. Primal and dual drift apart (KKT 1.4·10⁻⁴): 8 000 iterations are getting short at this size.
- **Unit `296` ready**: the seed (164 MB) gives back the graph of round 12 byte for byte and its point; the loop has a budget of 20 h of rounds over the jobs of the chain, since with merging it does not end by filling the card (tested with a small budget: it stopped, solved, made integers, and the checker accepted). Largest main memory of any two programs at once at 567 M rows: 21 GB, so about 70 GB at 1.9·10⁹. More than 2³¹ rows (cards above 40 GB) are not tested in the solver.
- **The loop with merging reaches 0** on the 53 660 windows of `nd90`: rounds 7 to 10 at 17.9, 19.7, 19.6, 19.6 M rows: 0.0005, 0.0001, 0.00001, 0 (dual). 125 809 states. The closed table needs 30.9 M rows. **Exact and independently checked** (`results/strip-marked-nd90-loop-exact`); the set itself was settled before, in Lean.
- **Odd denominators.** The tight equations of that point have no solution over a power of 2 (14 pivots other than ±1). `csrc/tight_solve.cpp` now finds the odd factor that the pivots ask for (here 3); the checker and the Lean export only want a positive integer D. Without this the exact stage of a long run could have ended in "tight system not solved".
- All windows, rounds 14 and 15 at 610 and 609 M rows: 0.00452 / 0.00443, 0.00444 / 0.00437: about 1.5 % a round once the card is full.
- **How do the rows for 0 grow with the set?** Started: the same loop on probe set 1 (61 871 windows; the closed table needs 404.8 M rows), from the point over round 21 (55.9 M rows, 0.0013 / 0.0020). Round 1: 69.2 M rows, 0.0008 / 0.0015.
- **Set 1 (61 871 windows) reaches 0 in the loop**: rounds 2 to 5 at 79.9, 99.0, 127.0, 160.2 M rows: 0.0008, 0.0003, 0.00004, 0.00001 (dual); 38 400 more iterations over round 5: primal -1·10⁻¹⁰, dual 2·10⁻⁷, largest violation 1.2·10⁻⁷. The closed table needs 404.8 M rows. In floating point; its exact stage was started and put off (phase 2: 7.9 M rows, 0.024 s an iteration).
- **A solve at a fixed eta** (`FIX_ETA` in `search/marked_lp.py`). A bound needs a point that satisfies every row, not the minimum. With eta held a little above the value and no objective the solver finds one fast: on 7.7 M rows (value about 0.0071) from a point with the value 0.00758 on all rows, 640 iterations at eta = 0.0073 give one with 0.00731; 20 000 iterations of the usual kind gave 0.00712. All windows, round 20 (value 0.00423 to 0.00426): eta = 0.0043, 8 000 iterations, value on all rows 0.004432 (margin 1.5 %: not all violations go; the plan before was three hours of the usual solve).
- **New bound for every oscillator: density ≤ 0.502217874** (`results/strip-marked-all-r20-exact`): 607 876 921 rows in integers, independent checker HOLDS on 1 214 511 287 steps. Before: 0.502770960. Not in Lean.
- **The solve on nearly tight rows** (`search/marked_rowgen.py`, as `solve_rows` for period 2, but the rows stay in main memory). Round 21 of the loop: 798.4 M rows, 31 to 88 M of them on the card (7 GB); value 0.00391 / 0.00394 after 8 000 iterations. The first look after 1 000 iterations found 38 M rows outside violated by more than 0.01, the next ones 1.3 M, 0.27 M, 0.05 M, 0.013 M.
  - From a bad start (a carried point with violations of 2) it ran away: largest violation 2, 579, 3 300. With bounds on the moves of phi, u and Theta in the first stretches (0.02, 0.05, 0.1, then none) it ends where the plain solve does (0.00703 / 0.00725 against 0.00699 / 0.00721 after 8 000 iterations).
- **The slope on all windows is flat**: 0.0042 at 608 M rows, 0.0039 at 798 M: rows^-0.26. The two smaller sets fell much faster at half of the rows that 0 took. So this loop alone will hardly reach 0 on all windows with 2·10⁹ rows.
- **The closed table on all windows on this card.** `search/marked_represent.py` gives every state of the closed table (1 445 373) a representative of round 21: both tables run over 600 000 words of 300 letters drawn from the multipliers; 617 672 states are seen, the representative is there 77 % of the time. Lifted: 193.6 of 208.7 M vertices have a counterpart, 47 % of the multipliers' mass goes along; 141 M of the 4.47·10⁹ rows violated by more than 0.01.
  - First solves on it, and what they taught about the choice of rows (tests on a set of 7.7 M rows with the known value 0.0070 / 0.0072):
    rows with a multiplier must be in the working set from the start whatever their slack; the slack must be counted from the worst row of each vertex, not from 0 (a violated cycle raises a whole region, all its rows
    are violated, and the most violated ones do not hang together: 372 M rows, 71 M after trimming; by the new rule 112 M rows, all of which stay); h must settle on all vertices, or the rows at the edge of the
    working set are violated by up to 5 and the solver barely moves them. With this 141 497 rows (2 %) gave 0.0073 / 0.0076 after 2 000 iterations, 300 976 rows 0.0070 / 0.0072 after 8 000. The value comes out right,
    the point is not feasible on all rows: it moves unknowns that rows outside read. With theta = 0.3 (a third of the rows) it is, up to 252 rows.
  - Trimming ends on the card with nothing but sources and targets there: a look at 4.47·10⁹ rows takes 100 s instead of 300 s. The tie entries take 12 bytes instead of 24.
- **Unit `296`** now runs on this solver: main memory limits the table (2.6·10⁹ rows with 120 GB), seed is round 21.
- **The closed table on all windows stays above 0** as far as an unfinished solve tells (4.47·10⁹ rows on the 16 GB card, 285 to 336 M of them at a time): dual objective 0.0032, 0.0033, 0.0037 after 1 000, 2 000 and 4 000 iterations,
  primal 0.0014, 0.0010, 0.0019, KKT 1.8·10⁻³ at the last. Not converged, and the dual is no bound while its residual is 4·10⁻⁴; but it rises, and the loop has 0.0039 with 0.8·10⁹ rows. Stopped (state kept, `closed/state.npz`).
  Unit `295` would solve the same programme: **no longer recommended as a way to 0**.
- **The tie of two generations on wider blocks brings little here.** Set of 7.7 M rows, 12 000 iterations: no wide tie 0.00710 / 0.00713, 3 × 3 0.00709 / 0.00712, 3 × 4 0.00690 / 0.00705. All windows, round 20 (608 M rows, 0.004258 / 0.004235),
  3 × 4: 0.004205 / 0.004153 after 6 000 iterations. One to two per cent; not taken up.
- **What the strips do not know about the plane** (`search/triple_sat.py`, `tests/test_triple_sat.py`). A strip only knows that (x, y) and (y, z) are possible as far as nine cells tell. A SAT solver over patches of 7 × (n + 4) cells says what exists:
  - *Windows*: 87 851 of the 94 592 exist (checked against all 2^16 rings on 400 of them). The list of the 94 592 is sound, a little too large.
  - *Blocks of three generations*: 16 415 052 exist; 16 598 110 have two windows that do; round 20 reads 18 061 404 with all images. `csrc/marked_prune.c` can start from the blocks that exist: 607.9 → 574.6 M rows, 5.5 %.
  - *The solution does not live on what does not exist*: 8 000 of 8 000 blocks drawn by the multipliers of round 20 exist, so the value of that table stays. Of 300 strips drawn as walks by the multipliers, 100 % of 5 columns exist, 99 % of 9,
    95 % of 16, 87 % of 40; those without a defect all exist up to 24 columns.
  - So single strips are nearly real. What is not real is how they are stacked: two neighbouring strips agree about their common row pair only as far as the states remember. That is memory, hence the size of the table, and not a missing local constraint.
  - Longer impossible strips cannot be cut either: the two states of a vertex (4 000 at random) both know 2 columns in 66 % of the cases, 3 in 24 %.
  - Use: 5 % fewer rows. Price: a proof in Lean that 6 741 windows do not exist. Not worth it yet.
- **Lean form of the new bound.** `GolDensity/StripMarkedAll.lean`: if the set holds every window that a pair (y, F(y)) can show, as far as nine cells tell, a marked certificate bounds the density of *every* oscillator, with no hypothesis about windows
  (`MPack.oscillator_density_of_pack`; compiles, no `sorry`). The checker takes out blocks that some image shows to be on no infinite path (381 364, then 137 590); the Lean test has no such rule. `search/marked_lean_close.py` gives them weights
  that sum to 0 over the images and make every cycle through them lose (`tests/test_marked_lean_close.py`: no positive cycle with them, one without).
  - It works on the certificate of the bound: weights for 1 037 908 blocks, potentials after 31 sweeps (3 min) on the graph that Lean asks for (27 848 450 vertices, 657 114 921 steps). With all blocks given the weights count in units of 1/D
    instead of 1/(840 D). Exported in 11 min: 2 120 modules, 3.1 GB (`results/strip-lean-export-Osc6`), statement `StripRegular.oscillator_density_Osc6`. The final module compiles against the statements of all blocks with placeholder
    proofs (`search/marked_lean_assembly.py`). Units `297` (test), `298a`-`h`, `298`; about 290 core-hours. They replace `294`.
- **A look must let h settle on every vertex.** Fixing eta at 0.00399 on round 21 with the first settings gave the value 0.0104 on all 798 M rows (0.0040 on the working set): a vertex of the working set whose worst row is violated by 0.5 kept
  its h, and that row was trimmed away because no nearly tight row leads into the vertex. With `BOTH=40` (h settles everywhere), a margin of 0.1 (162 M rows, 8 GB) and the multipliers kept, the largest violation on all rows fell from
  0.59 to 0.033 before any solving and to 0.0014 after 1 500 iterations. Fixing eta comes after that, not before: it throws the multipliers away and then took 3 000 iterations from KKT 0.0075 to 0.0059.
- **Round 22 on all windows**: 948.8 M rows, 253 867 states, 0.0037755 / 0.0037850 (KKT 1.0·10⁻⁵, 5 856 iterations with `BOTH=40`). Exponent from round 21: −0.23. Seed of unit `296`, which now asks for a V100 node with 170 GB
  (3.5·10⁹ rows): the main memory and not the card is the limit, and the queue estimate is two days earlier than for the 40 GB cards.
- **Is it the tie or the memory that keeps the value above 0?** (`docs/marked_strips.md`, "What unlimited memory would give"; `csrc/tie_anneal.c`, `tests/test_tie_anneal.py`.) With unlimited memory the programme bounds the mean of
  x + F(x) − 1 + Θ(x, F(x)) − Θ(F(x), F(F(x))) over *all* configurations x. Annealing on tori, single cells, 24 to 64 runs a size:
  - No tie (Θ = 0): +0.30 on 10 × 10, +0.27 on 12 × 12 (density 0.36, then 0.94, then 0). So the tie has real work to do.
  - The tie of round 20 (certificate, value 0.0044) and that of round 22: **0 is the best on 9 × 10, 10 × 10, 10 × 11, 9 × 14, 10 × 14, 11 × 12, 12 × 12, 10 × 16, 12 × 14, 12 × 16, 14 × 14**, reached by patterns of density 1/2; −0.008 on 9 × 9,
    −0.005 on 11 × 11. Nothing above 0. On 15 × 15, 16 × 16 and 18 × 18 the 24 runs end at −0.004 to −0.006, 12 × 24 at 0: on large tori the search is weaker and says less.
  - So as far as this search sees, the tie that the strips found is already good enough, and the 0.004 that remains is memory. A search is no proof, and small tori miss long patterns; but a fault of the formulation would most likely have
    shown up here. It speaks for growing the table (`296`) and against a wider tie (which brought 1 to 2 % above).
  - *How sensitive is the search?* The tie of round 22 times 0.25 / 0.5 / 0.7 / 0.8 / 0.9 / 0.95, best of 24 short runs on 10 × 10, 12 × 12, 10 × 14: +0.17 to +0.18 / +0.060 to +0.065 / 0 / 0 / 0 / 0. So it finds what a tie that is too
    weak lets through, and the tie of the loop has room to spare.
- **Where does the excess of round 22 sit?** 6 000 walks of 260 columns drawn from its multipliers. 6.1 % of the columns have a defect (F(F(x)) ≠ x), in about 35 clusters per 1 000 columns.
  - At distance 0 and 1 of a defect the excess is −0.062 and −0.183, at 2 and 3 it is +0.07, and everywhere else it is **+0.015, the same at every distance** (also beyond 45 columns) and the same before and behind a defect.
  - The guess to test was that defects wipe out the memory, so that the excess would be large behind them and fade. It is refuted. The calm stretches run above 1/2 throughout and the defects pay for it.
  - So what is the table worth on calm patterns alone? All rows with a defect cut out: 116.2 M rows, 7.0 M vertices, **0.00288 / 0.00290** (KKT 2.4·10⁻⁵, 60 000 iterations; after 10 000 it still said 0.0025 / 0.0029).
    So 76 % of round 22's 0.0038 is there without any defect, although density ≤ 1/2 is a theorem for period 2.
  - That does not make calm memory the only thing missing. The closed table has all of it, is worth 0 on calm patterns, and on all windows still stood between 0.0019 and 0.0037 when it was stopped (KKT 1.8·10⁻³, not converged).
    The splits of rounds 21 to 24 say the same: of the mass that one more column would separate, 48 to 50 % is in the sea, 38 to 39 % next to a mark, 11 to 12 % just before one, and these shares hardly move. Next to a mark that is 0.27 to 0.29 of the
    mass there, in the sea 0.04. Memory is missing in both places, and the split, which goes by mass for the rows it costs, already pays for both (54 to 58 % of what it separates is in the sea).
- **Value of round 22's own point on all rows**: 0.00546 after the minimising solve; 0.00480 after 11 000 more iterations with eta held at 0.00386 and every look settling h on all vertices. Neither beats the 0.0044357 of round 20's certificate.
  A look now ends its settling when the largest rise has not halved in `STALL=4` sweeps: what is left then is the gain of a cycle, and more sweeps only carry it around.
- **Round 23 on all windows**: 1 111.9 M rows, 279 829 states, 0.0036518 / 0.0036010 (KKT 5.0·10⁻⁵, 8 000 iterations, stopped by the limit and not by convergence).
- **Less memory between the solves.** Under 1 % of the rows have a multiplier, so points now hold (place, value) instead of one number a row (`marked_graph.multipliers` reads both forms); the merge and the split read the letters and targets
  from the file. Control: round 24's split again with the new code gives the table of the old code up to 2 of 19.7 M entries, one step and its mirror image. That is the order of summation: two runs of the *old* program differ in 10 871 of 130 M
  sums, by at most 1.0·10⁻¹⁹, and old against new differ in 9 261, by the same amount. A mass at the threshold (10⁻¹⁵) can fall on either side. Any such table is sound.
- **Round 24 on all windows**: 1 295.6 M rows, 52.0 M vertices, 308 115 states, 0.0035607 / 0.0035164 (KKT 4.4·10⁻⁵, 8 000 iterations, 22 min). Afterwards 59 of all rows are violated by more than 0.001, the worst by 0.0016 (rounds 21 to 23:
  0.59, 0.021, 0.032). The first attempt ran out of memory in the trimming: 565 M rows on the card at once, and a count of them takes 8 bytes each. By pieces it goes through. Exponent of value against rows: −0.24 from round 20 to 24, −0.17 for the
  last step. At that rate the 3.5·10⁹ rows of unit `296` give about 0.003 and **not 0**.
- Seed of `296` is now round 24 (`runs/marked-grow-seed/seed.npz`, 305 MB; compared with table, graph and point; round 22's is kept as `seed22.npz`).
- **How to get a point that satisfies every row**: hold eta 4 to 9 % above the optimum. Round 22 (optimum 0.00378) at 0.0041: every one of 948.8 M rows within 6·10⁻⁹ after 1 984 iterations; at 0.00386 (2 %) violated by 1.2·10⁻³ after 11 000.
  Round 24 (optimum 0.00356) at 0.0038: 2 176 iterations; at 0.0037 (4 %, from the point at 0.0038): 3 584, largest violation 9·10⁻⁹. With `FIX_ETA` the solve now ends as soon as a look finds every row within 10⁻⁷.
  Unit `296` tries 4, 7 and 12 % in turn (`last_point` in `search/marked_grow.py`).
- **Integers**: round 22: η = 276047/2²⁶, density ≤ 0.502056711, 948 785 310 rows; round 24 at 0.0038: η = 255912/2²⁶, **density ≤ 0.501906693**, 1 295 634 051 rows (both by `search/marked_work_exact.py positive`).
  At 0.0037: η = 249201/2²⁶, **density ≤ 0.501856693**, the same rows. **The independent check of this one says HOLDS** (104 049 828 vertices, 2 589 659 690 steps, 38 sweeps, 17 minutes): `results/strip-marked-all-r24-exact`, the best bound for every oscillator.
- **The independent checker keeps its steps** (`STORE=1` in `csrc/marked_check.c`). Every pass of the pruning looked up every step in a hash table of 2³¹ places: round 24 (3.06·10⁹ steps) was still in its first round after 28 minutes. Now each step
  is looked up once and its target and block are kept (8 bytes a step). Round 20 again: the same vertices, steps and lost blocks in each of the three rounds, HOLDS, 8 minutes beside other work instead of 43. The last pass makes every
  step again from the table and compares it with what was kept. `tests/test_marked_check_store.py`: both paths give the same rounds, the same lost blocks and the same least eta on random weights.
- **Lean, export `Osc6`**: 57 shards, the main module and the blocks V0, V850, V1699, W0, W64, S0, S12 pass the kernel here (87 to 605 s, up to 18.4 GB).
- **Calm patterns alone, growing** (P.9; `BLOCKS=file` for `marked_graph.prune`: only these blocks may be read; merge, split, solve as in P.6, from round 22's table and with the 44 919 windows whose exchange is a window too):

  | round | rows without a defect | states of the table | value (primal / dual) | KKT |
  |---|---|---|---|---|
  | 0 (round 22) | 116.2 M | 253 867 | 0.00288 / 0.00290 | 2.4·10⁻⁵ |
  | 1 | 166.4 M | 285 154 | 0.00230 / 0.00232 | 1.6·10⁻⁵ |
  | 2 | 240.2 M | 325 795 | 0.00185 / 0.00190 | 5.6·10⁻⁵ |
  | 3 | 331.9 M | 373 898 | 0.00145 / 0.00152 | 7.0·10⁻⁵ |

  The value falls like rows^-0.55 to rows^-0.75, on all patterns only like rows^-0.2 (rounds 20 to 24). So the floor that the calm part sets can be pushed down, at 9 and 13 minutes for rounds 2 and 3 here. It has not closed.
  These tables still have round 22's memory at defects, and on all windows they are not much larger: 1.33, 1.61 and 1.94·10⁹ rows before trimming and pruning for rounds 1 to 3 (round 24 of the full loop: 1.33·10⁹).
- **The calm-grown table on all windows** (round 3 of the calm loop: 373 898 states, 71.2 M vertices, 1 655.7 M rows after pruning; the full loop would be expected at about 0.0034 on that many). Started from round 22's point through
  representative states (`search/marked_represent.py`), η held at 0.0032. **Undecided**: after 3 000 / 6 000 / 10 000 iterations the largest violation on all rows is 0.27 / 0.15 / 0.011, the rows violated by more than 0.01 are 243 522 / 2 627 / 3,
  by more than 0.001 at the end 898; but KKT stands at 0.04 and the value of the point on all rows is 0.0081. It moves towards a point, it has not arrived, and nothing says yet whether there is one at 0.0032.
  The start is rough: sampled words give each new state an old one, and only few sweeps of the first look settled. Unit `299` does this with more iterations and `STALL=12` (`runs/marked-grow-seed/calm3.table.npz`).
- The same from there at 0.0033: after 2 500 iterations the largest violation is 0.0077, 581 rows by more than 0.001 and 10 145 by more than 0.0001 (at 0.0032: 0.011, 898, 84 515), KKT 0.02. **Undecided as well** when the session's job ended.
- Round 4 of the calm loop is built and not solved: 434 737 states, 457.7 M rows without a defect (`small/calm/g4`).

## 2026-12-29

### 2026-12-28, 23:40 to 2026-12-29, 00:30: neither the calm part nor the defects alone hold the value up (V100 16 GB, 5 cores, 100 GB)

- **The calm-grown table on all windows, solved** (`small/J3`, 1 655.7 M rows, the ordinary minimum from the point at the fixed 0.0033, 13 000 iterations): **0.0036474 / 0.0035864** (KKT 6.1·10⁻⁵; largest violation on all rows 0.0062). So 0.0032 and
  0.0033, on which the last session's two runs did not settle, were most likely below the value. Its calm part is worth 0.00145; round 22, from which it grew, 0.0029. Halving the calm part's value took 4 % off the whole. This answers unit `299`: not better than the loop.
- **Growing only at the defects** (`KINDS=012` in `search/marked_split.py`; from round 22, no merging, `small/D22`): 1 336.8 M rows, **0.0036477 / 0.0035903** (KKT 5.7·10⁻⁵, 8 000 iterations). The guess before the run was that this would beat the mixed rule. It does not:

  | from round 22 (948.8 M rows, 0.0037755 / 0.0037850) | rows | value (primal / dual) |
  |---|---|---|
  | mixed, with merging (rounds 23 and 24) | 1 295.6 M | 0.0035607 / 0.0035164 |
  | only at the defects | 1 336.8 M | 0.0036477 / 0.0035903 |
  | only in the calm part | 1 655.7 M | 0.0036474 / 0.0035864 |

  So the rule that splits by separated mass a row, wherever it is, stays. "The calm part is now what limits the value" (P.9) was wrong: it is a floor, but both parts hold the value up together.
- **Rows at 0 against calm rows at 0** (`marked_prune` with `BLOCKS=calm.bits` on the tables that closed): 53 660 windows 19.6 M rows, 4.9 M of them calm; 61 871 windows 160.2 M, 25.9 M calm. The factor is 4.0 and 6.2.
- **The curve does not tell whether 0 is reached.** Value = limit + C·rows^-a fits rounds 20 to 24 to 1 % for every a from 0.24 (limit 0) to 2 (limit 0.0034). Five points of a slow curve say nothing about the limit.
- A diagnostic: the law of the 3 × 4 blocks of (x, y) in round 24's solution differs from its mirror image on 1.5 % of the mass (3 × 3 blocks, which the programme couples: 0.06 %; `search/marked_mirror.py`). Coupling them would cost columns but no rows. One more letter of memory
  separates 6.6 %, so at most a small gain is expected. Not built.
- **All oscillators on tori again** (`search/cycle_defects.py`, a driver for A.1): 176 lattices and 6 411 cycles with time defects up to 24 cells, none of density 1/2, as recorded before. Unit `301` does 29 to 32 cells.

### 00:30 to 00:40: the step size of unit `296` stays at 40 %

- Commit fd0e057 cut the step to 25 % a round, because on 53 660 windows doubling and steps of 20 % gave the same value a round (rounds 1 to 3). **That was no evidence for all windows.** All these solves had stopped at their cap of 8 000 iterations, so the two tables of round 1 were built again and solved
  to the end from the same point (`small/gt/conv`, KKT 5·10⁻⁶, about 40 000 iterations): 0.0048947 / 0.0048996 on 10.4 M rows, 0.0048932 / 0.0048980 on 15.3 M. The equal value is real, but the split's own report explains it: there 20 % more rows separate 97 to 99.5 % of the separable mass, so a larger step has
  nothing left to split. On all windows 20 % more rows separate 50 to 53 %, 50 % more 80 to 83 % (rounds 17 to 25). A larger step does buy something there; how much was not measured. The unit is back at 40 %.
- From round 4 on the doubling run is also lower a round on the small set (round 5: 0.00038 / 0.00077 on 32.7 M rows against 0.00122 / 0.00185 on 15.1 M), but higher at equal rows. These values are at the cap of iterations.
- Real patterns against round 24's tie on larger tori: nothing above 0 but the 10 × 10 pattern, whose gain one tie removes at once (28 patterns: best largest mean 0). The search is weak there: of 10 240 runs 35 came back to 0 on 14 × 16, 1 on 18 × 18, none on 15 × 15 (best -0.0035) and 20 × 20 (-0.0049).

### 00:24 to 01:04: round 25 on all windows

- From round 24 merged at price 0.25 (1 036.6 M rows) by a step of 30 %: 321 868 states, 1 366.9 M rows, **0.0034331 / 0.0034237** (KKT 9.3·10⁻⁶, 4 064 iterations, largest violation on all rows 0.0042; 18 minutes for the solve, 32 GB of main memory). Rows x 1.055, value x 0.969 against round 24, the best gain a row
  since round 20; a part of it may be that round 24 was solved less far (KKT 4.4·10⁻⁵).
- Unit `296` now starts from this round (`runs/marked-grow-seed/seed25.npz`). Its start step was run here: 1 366 851 168 rows, the checksum of the vertices and all targets as in round 25.

### 01:05 to 02:11: density ≤ 0.501791686 for every oscillator, exact and checked; round 26

- **Round 25 as a bound** (`results/strip-marked-all-r25-exact`): a point for every row at η = 0.00357 (9 000 iterations, 24 minutes; all of the allowance, at round 24 it was 3 584 from a point at 0.0038), value on all rows 0.0035800; integers: η = 240476/2²⁶ on 1 366 851 168 rows; the independent checker: **HOLDS** on
  its own graph of 2 732 072 751 steps. Before: 0.501856693.
- **Round 26** (step of 40 %): 351 867 states, 1 609.7 M rows, **0.0033115 / 0.0032847** (KKT 2.7·10⁻⁵, 8 000 iterations, largest violation on all rows 0.0019). Rows x 1.178, value x 0.962: rows^-0.24 again, so round 25's larger gain was at least in part round 24's rough solve. 48 minutes for the round with 3 cores, 33 GB of main memory.
- The small set with doubling closed at round 8 with 42.5 M rows, the steps of 20 % at round 10 with 19.6 M.
- Real patterns: after the tie moved by at most 0.0066, a second search on 9 x 12, 10 x 10, 12 x 16, 13 x 13, 14 x 14 and 16 x 16 found none above 0 (threshold 0.002 on the whole torus). On 13 x 13 no run came back to 0 (-0.0035), on 16 x 16 11 of 10 240.

### 01:42 to 02:31: round 27

- 376 803 states, 1 811.7 M rows, **0.0031983 / 0.0031639** (KKT 3.4·10⁻⁵, 8 000 iterations, largest violation on all rows 0.0023). Rows x 1.126, value x 0.965 (rows^-0.30). 49 minutes, 38 GB of main memory.
- Round 28 (03:21): 408 477 states, 2 044.0 M rows, **0.0030943 / 0.0030672** (KKT 2.7·10⁻⁵, 8 000 iterations, largest violation on all rows 0.0015). Rows x 1.128, value x 0.968 (rows^-0.27). 50 minutes, 42 GB.
- **Real patterns against the tie, finished** (`search/tie_real.py`, 12 rounds, 36 searches of 10 240 runs on 12 tori): the 28 patterns of the first search (10 x 10) are the only ones above 0, and a tie moved by at most 0.0066 brings the best largest mean to 0. After that nothing above 0 (threshold 0.002 on the whole
  torus). Runs that came back to 0, of 30 720 a torus: 9 x 12 2 896, 10 x 10 2 691, 12 x 16 384, 14 x 14 231, 12 x 18 109, 14 x 16 96, 10 x 20 89, 16 x 16 30, 18 x 18 1, 20 x 20 0: the last three say little. On 13 x 13 (best -0.0032) and 15 x 15 (-0.0034) none did, but a torus with an odd number of cells
  has no pattern of density exactly 1/2, so 0 may be out of reach there; this is no sign of a weak search, as noted above for 15 x 15. No obstruction was found; this is not a proof that there is none.

### 03:21 to 05:11: rounds 29 and 30; what a row costs in memory

- Round 29 (04:08): 436 449 states, 2 281.4 M rows, **0.0029674 / 0.0029718** (KKT 9.9·10⁻⁶, 3 932 iterations, 19 minutes). Round 30 (05:11): 471 660 states, 2 547.6 M rows, **0.0028487 / 0.0028545** (KKT 9.5·10⁻⁶, 3 804 iterations, 22 minutes; the card held at most 12.4 GB). Both reached the
  tolerance before the cap of 8 000 iterations, unlike rounds 26 to 28. Here the loop ended, at its limit of 2.6·10⁹ rows.
- Mean of primal and dual against rows, rounds 26 to 30: exponents -0.24, -0.31, -0.27, -0.33, -0.37; per 10⁹ rows 5.4, 5.8, 4.3, 4.7, 4.4·10⁻⁴. The roadmap said that the value flattens; these rounds do not show that. They do not show a limit of 0 either.
- **Memory**: the largest resident size of any step of the loop up to round 30 was 42 GB (`marked_rowgen`), so 17 bytes a row, not the 40 that the caps were set by; the independent check needs most, 32 GB for round 25, so 23 bytes a row. A node with 100 GB can hold about 4·10⁹ rows, one with 170 GB 6 to 7·10⁹.
- Unit `296` now starts from round 30 (`runs/marked-grow-seed/seed30.npz`, checked against graph, table and point) with a cap of 6·10⁹ rows in place of 3.5·10⁹. No table above 2.6·10⁹ rows has been run in this loop.
- The bound of round 30 is being made (point at η = 0.002969, integers, check).

### 05:11 to 06:27: the first bound from round 30 failed; the weight between primal and dual steps needs a floor

- Point at η = 0.002969 (4 % above the value), 17 000 iterations, 40 minutes: **not settled**, rows still violated by 1.5·10⁻³. Its value on all rows is 0.0042244; the integers and the independent check hold for that (density ≤ 0.502113931, 5 093 194 512 steps, 29 minutes, 60 GB), which is worse than round 25's 0.501791686. That stands.
- What happened: the largest violation went 8.8·10⁻⁴, 4.7·10⁻⁴, then up to 3.1·10⁻³ and 5.0·10⁻³. From the third stretch on ω, the weight between primal and dual steps, fell to 5·10⁻⁶, so the primal steps grew until 100 to 1 500 of the φ and u stood at the limit of 0.02 to 0.03 a stretch. In round 25's solve, which settled, ω was
  2·10⁻⁴ to 2·10⁻². In the last stretch ω came back to 10⁻³ and the violation fell again. The limits themselves were not the start of it: in the first two stretches nothing stood at them.
- Now a floor of 2·10⁻⁴ under ω for solves at a fixed η (`OMEGA_MIN_FIX` in `search/marked_grow.py`, so for the end of unit `296` too; its test is extended), and no integers or check before a point satisfies every row. A second attempt at η = 0.003055 (7 %) is running; it changes both the room and the floor, so it will not
  tell which of them mattered. The older failures at 2 % (rounds 22, 24) may have had the same cause; not checked.

### 06:29 to 07:39: density ≤ 0.501534157 for every oscillator, exact and checked

- **Round 30 as a bound, second attempt** (`results/strip-marked-all-r30-exact`): at η = 0.003055 (7 %) the point settled after 5 752 iterations and 22 minutes, largest violation on all rows 5.2·10⁻⁹, value on all rows 0.0030650; integers: η = 205911/2²⁶ on 2 547 648 653 rows; the independent checker: **HOLDS** on its own graph of
  5 093 194 512 steps (43 minutes, 60 GB). Before: 0.501791686.
- **Correction to the entry above**: in the log of this solve ω was never below 2.3·10⁻⁴, so the floor of 2·10⁻⁴ hardly acted, if at all. The room (7 % instead of 4 %) made the difference. The fall of ω in the first attempt looks like a sign of too little room, not its cause. The floor stays, it does no harm.
- So the optimum over this table lies between about 0.00285 (the dual, in floating point) and 0.003068 (exact). Whether 4 % is really infeasible or only slow is open; at round 25 it was enough.
- Bounds now start at 7 % (unit `296`: 7, 10, 15 %).

### 07:39 to 08:06: round 31

- 512 918 states, 2 889.8 M rows, **0.0027767 / 0.0027541** (KKT 2.2·10⁻⁵, 8 000 iterations: at the cap, the primal value still rising; largest violation on all rows 0.029, on 8 rows above 0.01; 28 minutes, 48 GB). Rows x 1.134, mean of primal and dual x 0.970: rows^-0.24, 2.5·10⁻⁴ per 10⁹ rows.
- So the larger gains of rounds 29 and 30 (rows^-0.33 and -0.37) were no trend. Over rounds 25 to 31 the fit is rows^-0.29 to -0.30. That gives about 0.0026 at 3.8·10⁹ rows and 0.0022 to 0.0023 at 6·10⁹ (unit `296`).
- Round 32 (09:38): 555 046 states, 3 272.5 M rows, **0.0026857 / 0.0026598** (KKT 2.6·10⁻⁵, 8 000 iterations: at the cap; largest violation on all rows 0.035, on 14 rows above 0.01). Rows x 1.132, value x 0.967: rows^-0.27, on the fit. 92 minutes for the round, 54 GB.
- Round 33 (11:15): 600 430 states, 3 681.5 M rows, **0.0025930 / 0.0025678** (KKT 2.5·10⁻⁵, 8 000 iterations: at the cap; largest violation on all rows 0.062, on 1 323 rows above 0.01). Rows x 1.125, value x 0.965: rows^-0.30. 97 minutes for the round, 60 GB.

### 11:15: the independent check no longer limits the table

- The next round could have grown by 1 % only: the cap of 3.8·10⁹ rows was set by the check, which kept 8 bytes a step (target and block; 60 GB for round 30). `csrc/marked_check.c` with `STORE=1` now keeps the target and one bit (the block can still occur) and makes the block again from the table where it is needed: about
  4 bytes a step. The last pass still makes every step again and compares target and bit with what was kept. `tests/test_marked_check_store.py` (against the path through the hash table) passes.
- So the loop goes on to 5.2·10⁹ rows here (about 85 GB in the solve). First a bound from round 33 as an interim result.
- The new version on round 20's certificate (3 threads beside other work, 581 s) against the record, which was made through the hash table (2 556 s): the same 48 603 491 vertices and 1 214 511 287 steps, the same counts in all three rounds, the list of lost blocks identical byte for byte, HOLDS. (The numbers inside the sweeps depend on the
  order of the threads.)

### 12:30 to 12:45: printed bounds are rounded up now; quoted ones corrected in the last digit

- `search/marked_work_exact.py` and `search/marked_unit.py` printed 1/2 + η/2 rounded to the nearest ninth digit. An upper bound has to be rounded up: round 33's 0.50139414519… is ≤ 0.501394146, the log says 0.501394145. Both now use `marked_graph.bound` (integers, rounded up; tested in `tests/test_marked_exact.py`).
- The certificates are not touched: they are about the integers. All logs in `results/strip-marked-*` compared: too low in the last digit are the printed values of rounds 21, 24 (corrected when it was written up) and 33.
- The same slip in two older bounds that were quoted with "≤": 1/2 + 79391/2²⁴ = 0.50473207235… (Lean, `Osc2`) is ≤ 0.504732073, and 1/2 + 46489/2²⁴ = 0.50277096033… (`Osc5`) is ≤ 0.502770961. Corrected in `README.md`, `ROADMAP.md` and the title of `results/lean-all-Osc2`; older entries of this log, the archive,
  the units and `paper/periodall_01_at_once_roadmap` (its README and line 169 of the note) still have the lower digit. The Lean theorem states the fraction.

### 12:02 to 13:46: density ≤ 0.501394146 for every oscillator, exact and checked

- From round 33 (3 681 452 505 rows, value 0.00258): η held at 0.002775 (7 % above) settled in 7 216 iterations, 29 minutes; integers η = 187119/2²⁶ on every row (4 minutes); the independent check HOLDS on 7 360 451 414 steps (69 minutes beside other work). `results/strip-marked-all-r33-exact`. Before: 0.501534157.
- First bound with the check that keeps one bit instead of the block: 2.36 steps a row before pruning, as at round 30, so about 10 bytes a row where it was 19 (steps only).

### 12:40, started: how do the rows for 0 grow with the set of windows?

- The loop reached 0 on 53 660 windows at 19.6 M rows and on 61 871 at 160 M. On all 94 592 the value falls like rows^-0.29 at 3.7·10⁹ rows; if that went on, 0.0005 would take about 10¹² rows. Between the two sets and all windows there were only the solves in stages (`search/marked_stages.py`, 64 600 windows and a little more), which were stopped unfinished.
- The slow fall by itself says little: on another small set (`mk90c`, 0.5 to 8.4 M rows) the value also fell only like rows^-0.37 from 1.6 M to 8.4 M rows (0.0123 to 0.0067), and `nd90`, where 0 was reached, went from 0.0050 to 0.0020 between 10.4 and 13.4 M rows, like rows^-3.7. All windows were at 0.0085 with 195 M rows and are at
  0.0026 with 3 681 M. So on the small sets the fall got steeper below 0.005; on all windows it has not.
- Test: nested sets of windows between (the 53 660 and more and more of the 40 932 further period-2 windows, at random, in whole orbits; unions of the probe sets): 61 871, 70 074, 78 282, 86 496, all. First what the merged table of round 33 (2.91·10⁹ rows on all) is worth on each of them, then the growth loop on one or two of them down to 0.
- 70 074 windows: 860 320 020 rows of that table after pruning, 30 % of all.
- Sizes of the merged table of round 33 on the nested sets, after pruning: 61 871 windows 500.0 M rows, 70 074 860.3 M, 78 282 1 420.1 M, all 2 911.1 M.

### 13:55 to 14:10: a wider tie in time that costs no rows (test queued)

- What a row reads: (x, y) on four columns a', a, b, c and the marks, hence z = F(y), on a', a, b. The programme ties the law of (x, y) to that of (y, z) on 3 × 3 cells (Θ). The rows allow more: **(x on a', a, b, c; y on a', a, b) against (y on a', a, b, c; z on a', a, b)**, a function Ψ of 21 bits. Sound for the same reason as Θ: the
  second pair is the first one a generation later. New columns (about 150 000), no new rows, no more memory. (The tie of (x, y) and (y, z) on all of 3 × 4 cells would need the marks one column further back, which the states forget.)
- How far the solutions are from it (half the sum of the absolute differences of the two laws, from the multipliers):

  | round | value | Θ on 3 × 3 (enforced) | x on 3 × 4 against y (`TIME_WIDTH=4`) | Ψ | (x, y) on 3 × 4 against its mirror image |
  |---|---|---|---|---|---|
  | 20 | 0.0042 | 0.0003 | 0.0055 | 0.0211 | 0.0164 |
  | 24 | 0.0035 | 0.0006 | 0.0053 | 0.0203 | 0.0151 |
  | 33 | 0.0026 | 0.0000 | 0.0052 | 0.0197 | 0.0133 |

  Memory took 39 % off the value from round 20 to 33 and only 7 % off the gap in Ψ. In the programme with two generations the tie had to widen as the table grew (2026-12-26: on 9 066 windows 3 × 5 blocks took away the whole part that is not period 2, at no rows). A gap in one dual says little about the gain, so it is measured by solving:
  round 20 with Ψ against 0.0042577 / 0.0042347 without. (`TIME_WIDTH=4` had brought 0.004205 / 0.004153 there.)

### 14:17: round 34; the value on 70 074 windows

- Round 34: 653 785 states, 4 175.1 M rows, **0.0024968 / 0.0024731** (KKT 2.4·10⁻⁵, 8 000 iterations, at the cap). Rows x 1.134, value x 0.963: rows^-0.30.
- The merged table of round 33 on 70 074 windows (860.3 M rows): the working set ended at -0.00055 / -0.00071 (KKT 1.6·10⁻⁴) with rows outside still violated by up to 0.31. The set holds the 53 660 windows, on which 0 is the value and real patterns of density 1/2 reach it, so the value here is not below 0; the solve is not finished. It is near 0,
  against 0.0026 on all windows. It goes on later.

### 14:38 to 14:50: the tie on four columns takes 12 % off the value at no rows

- Round 20 (607 876 921 rows) with Ψ, from its own solved point: **0.0037828 / 0.0037191** after 8 000 iterations (KKT 6.3·10⁻⁵, both still falling), against 0.0042577 / 0.0042347 without and 0.004205 / 0.004153 with `TIME_WIDTH=4`. 0.055 s an iteration, as before. At rows^-0.29 the loop needs about 1.5 times the rows for the same.
- Control by a program that takes the cells from the rows itself: the gap in Ψ fell from 0.0211 to 0.0004, the one in `TIME_WIDTH=4` (which Ψ contains) from 0.0055 to 0.0001. The gap to the mirror image on 3 × 4 rose from 0.0164 to 0.0174.
- So next: the mirror image as well (a function of (x, y) on a', a, b, c that is odd under left-right; 663 630 columns beside the 1 056 768 of Ψ), and both in the solver for large tables, the integers and the independent check. Until that is tested it is a floating-point result on one table.

### 15:13: 78 282 windows; 15:28: both ties on four columns

- The merged table of round 33 on 78 282 windows (1 420.1 M rows): 0.0010216 / 0.0008982 (KKT 1.2·10⁻⁴, 8 000 iterations; rows outside still violated by up to 0.33, so a rough value). With 70 074 windows it was near 0, with all it is 0.0026.
- Round 20 with Ψ and the mirror tie, from the point with Ψ alone: **0.0036204 / 0.0035213** after 8 000 iterations (KKT 9.8·10⁻⁵, still falling). Without either 0.0042577 / 0.0042347: 16 % off, what about 1.8 times the rows would give at rows^-0.29. An iteration takes 0.094 s instead of 0.055: the numbers of the mirror tie are
  a table of 128 MB that is read once a row.
- The rows of the kernel, on a working set and on all rows, agree with the definition written out by cells (7.7 M rows, random numbers), the operator with its transpose, and the second function is odd under the mirror image and even under the flip.

### 15:50: what the two ties leave, and what the next ones would cost

Measured on round 20's table, from the multipliers alone (`five.py`, `timedist2.py`, `know.py` on scratch): how far the solution is from ties it does not know, before and after.

| tie | without | with Ψ and the mirror tie |
|---|---|---|
| Ψ: (x on 4 columns, y on 3) against (y; z) | 0.0211 | 0.0003 |
| (x, y) on 4 columns against the mirror image | 0.0164 | 0.0003 |
| the same with z on the two middle columns | (0.0222 with Ψ alone) | 0.0070 |
| (x on 5 columns, y on 4) against (y; z) | 0.0617 | 0.0376 |
| (x, y) on 5 columns against the mirror image | 0.0507 | 0.0379 |

- The mirror tie with z on the middle columns would again cost no rows, but about ten times the columns; it is not worth that now.
- **Five columns are not free.** Every state remembers exactly three columns. 46 % of the states know the fourth; both states of a vertex know it at 15 % of the vertices, 11 % of the rows and 75 % of the mass. If every state had to
  know it, the table would have about 6.6 times the rows.
- A way around, not tried: where the fourth column is not known, a row may take the largest value of the tie over the columns that are possible there. That is sound (the inequality then holds for each of them) and still a linear
  programme, with a few more rows in the working set where the tie is not 0.

### 16:01: a certificate with both ties, exact and independently checked, on round 20's table

- Point at η = 0.0039 by the solver for large tables (175.6 M of 607.9 M rows on the card; 0.0039100 on all rows), integers: η = 262624 / 2²⁶, every one of 607 876 921 rows checked; `search/marked_check.py` (48 603 491 vertices, 1 214 511 287 steps after
  pruning, 33 sweeps, 8 min) says HOLDS: **density ≤ 0.501956702** from the table that gave 0.502217874. Not a new best (round 33: 0.501394146); it shows that the whole path works with the ties.
- Tests: 42 passed (`test_marked_exact.py`, `test_marked_strips.py`, `test_marked_rowgen.py`, `test_marked_work.py`, `test_marked_coarsen.py`), with new cases: the rows that real oscillators read sum to χ − η for random Ψ and M; the independent
  check has the same least η as the exact stage with random ties, and refuses a function that is not odd under the mirror image.
- 16:02: round 35 (719 975 states, 4 802 673 737 rows) is solved with the ties. Without them rows^-0.30 would give 0.0024.

### 16:15: can the rounds tell how many rows 0 needs? No, but they give a lower end

On 61 871 windows the value fell about evenly in the logarithm of the rows (0.0013 at 56 M, 0.0008 at 80 M, 0.0003 at 99 M, 0.00004 at 127 M) and reached 0 at a finite size. The same law and a power law, fitted to the rounds on all windows
(mean of primal and dual value; without the new ties; `fit.py` on scratch):

| rounds | even in the logarithm: 0 at | its error | power law | its error |
|---|---|---|---|---|
| 12 to 34 | 4.2·10¹⁰ rows | 2.6 % | rows^-0.29 | 1.9 % |
| 20 to 34 | 6.1·10¹⁰ | 0.9 % | rows^-0.28 | 0.8 % |
| 27 to 34 | 8.1·10¹⁰ | 0.5 % | rows^-0.30 | 0.3 % |

- Both fit, the power law slightly better, and the point where the first one reaches 0 moves out with every round. A power law with a constant gives limits between -0.003 and 0.002, depending on where the fit starts. **So these rounds do not tell whether, or where, the value reaches 0.**
- If the loop alone gets there, then not below some 10¹¹ rows: with 17 bytes a row about 2 TB. A lower value on the same table, as from the two ties, is worth more than larger cards.

### 16:18: the two ties are sound, in Lean

- `GolDensity/StripTies.lean`: `density_of_four_column_ties` (axioms: propext, Classical.choice, Quot.sound). Ψ is a term in time and needed nothing new. M reads four columns, so its mirror image lies around the cell beside the image of the
  cell, and the two do not cancel cell by cell; half of M at the cell and half at the one before do (`sum_halfShift_images`), and the difference telescopes along the strip (`density_of_steps_odd`).
- Checked file by file against the built library on this node, not with a full `lake build`. Still to do for a certificate in Lean: the finite tests (`StripMarkedCert.lean`, `StripMarkedPack.lean`) and the export.
- Five columns are no way on: where a state does not know the fifth column (25 % of the mass) the solution may choose it, and that is more than the 3.8 % that such a tie still finds.

### 16:47: round 35 with the ties is not solved yet

- 4 802 673 737 rows, 719 975 states: 0.0017683 / 0.0015903 after 8 000 iterations, KKT 1.8·10⁻⁴. **Not a value of the table**: 10.4 million rows outside the working set are violated by more than 0.01, up to 0.41 (round 34: 12 thousand, up to
  0.09). The ties began at 0, so this point was far from its solution, and 8 000 iterations with steps of 0.03 to 0.05 were too few. The working set filled the card (348 M rows, 14.5 GB); all violated rows were in it.
- The loop is stopped after this round. The same table is solved on from there with steps of 0.02 and 0.01 (`refine35.sh`). By the ratio on round 20's table about 0.0020 is expected.

### 17:38: round 35 solved on: about 0.0018

- 11 000 more iterations with steps of 0.02 and 0.01: 0.0017968, 0.0018161, 0.0018144, 0.0018120 after each stretch (dual 0.0016 to 0.0017, KKT 1.7·10⁻⁴). The largest violation outside the working set fell from 0.41 to 0.13, the rows violated by more than
  0.01 from 10.4 to 1.5 million. The value of the working set hardly moves while rows join, so about 0.0018 looks right, but it is a value from below until every row holds.
- Without the ties rows^-0.30 from round 34 gives 0.0024. So they are worth about 0.0006 here and 0.0007 at round 20: about the same amount, not the same share. That fits the gap in Ψ, which hardly shrank from round 20 to 33.
- 17:40: point for every row at η = 0.0020 (then 0.0021, 0.0023 if that does not settle), integers, independent check: `A35`.

### 18:49: every configuration, not only oscillators, in Lean

- The new guidance note ([SB], `paper/allperiod_02_strip_batches_roadmap`, Remark 4.4) observes that a certificate bounds the long-time average density of every orbit. True, and short in Lean: the period entered `density_of_timed_strips` only where
  the terms in time cancel. Over T generations of any configuration they leave the first and the last one, at most a constant over T.
- `GolDensity/StripOrbit.lean`: `orbit_of_timed_strips`, `orbit_of_step_bounds` (the marked programme), `TabCert2W.orbit_timedW`. `GolDensity/OrbitDensity.lean`: **`longtime_density_Osc2`: for every ε > 0 there are T₀ and N such that every
  configuration has density ≤ 0.504732073 + ε, averaged over its first T ≥ T₀ generations, in every box of side n ≥ N.** T₀ and N do not depend on the configuration (error 33/(2T)). Axioms: propext, Classical.choice, Quot.sound
  (`results/lean-all-Osc2/orbit.log`). Checked file by file, not with a full `lake build`.
- Consequence: η = 0 on all windows would prove more than Elkies' conjecture, namely that no configuration of Life has a long-time average density above 1/2. A configuration that did would refute the *method*, even if no oscillator does.

### 18:50: unit 301: no defect is free up to 32 cells

- All 61 lattices with 29 to 32 cells (up to symmetry), complete enumeration: 34 225 cycles in which some cell has F(F(x)) ≠ x, **none of density 1/2, none above**. Largest (2·density − 1) / (defect frequency) −1/5 (30 cells, period 30).
  With the smaller lattices: 290 lattices, 50 986 cycles, −1/6. 23 minutes on 10 cores (`results/cycle-defects-32`).

### 19:40: the ties on four columns cost no time any more; a mistake on the way; pooling; the ladder's third rung as a unit

- **Solver.** Every step went over all 2²¹ + 2²⁴ numbers of the ties, however small the table. Now only over those that a row reads and that have a column (`tpos` in `search/strip_fast_lp.py`, `search/marked_lp.py`). On 9.9·10⁶ rows 8 000 steps take
  35 s, before 319 s on 9.3·10⁶ rows. On billions of rows the gain is small, as the rows cost the time there.
- **Mistake.** The first version (19:22 to 19:28, not committed) looked for the numbers that are read before the vertices' histories were in place, so it took the wrong ones. The test against the definition written out failed at once (difference 8.9). One solve
  had loaded it, the start value on 70 074 windows; it was stopped and repeated. The solves of round 35, of unit 296's test and the first rounds of the benchmarks had begun before. The corrected version agrees to 4·10⁻⁷ on 7.6·10⁶ rows; the comparison is now
  a test of its own (`tests/test_marked_ties_four.py`); 33 tests of the marked solver pass.
- `search/tie_real.py`: the LP for a small tie bounds v by 0 from below. Stripes, a still life of density 1/2, have the mean 0 for every tie, so nothing below 0 can be reached; without the bound the first round ran after −0.78.
- **Pooling (G.2, `csrc/marked_pool.c`).** The certificate of 53 660 windows with one potential for all vertices that share the last three letters: 96.7 % of the rows remain, for a slack of 0, 1e-5 and 1e-4 alike. With the potential chosen anew for the
  pooling (`MODE 2`): stopped by its limit of 25 minutes, no answer. So G.3 is not built.
- **Unit 302**: the growth loop with the ties on 78 282 windows, from round 33's table on them (1.42·10⁹ rows, 0.0010 without the ties), on a V100 with 170 GB. It replaces unit 300. Unit 296 is submitted.

### 20:51: density ≤ 0.501056828 for every oscillator, exact and checked

- Round 35 of the growth loop with the ties on four columns, 4 802 673 737 rows. η = 141845/2²⁶; every row in integers (7 min); the independent check (9.60·10⁹ steps on 383 M vertices, 28 sweeps, 100 min beside other work) says HOLDS
  (`results/strip-marked-all-r35-exact`). Before: 0.501394146; the excess over 1/2 fell by 24 %.
- The point did not come from a solve that converged at a fixed η, as before, but from the value on all rows of an unfinished one at η = 0.0020 (0.0021104). That is a cheaper way to a bound: no second attempt was needed.
- No Lean form: the finite tests in Lean do not know these ties, and the table has eight times the rows of the one that is being checked in Lean now (`Osc6`).

### 20:35: the guidance note on parallel certificates ([PC]); the ladder with the ties

- Evaluated in ROADMAP 4b, plan letters H. Its strongest question (conjecture 2: is a small tie in time enough for real patterns?) was running already as G.8/H.6; its first experiment (R1, f and Θ from a graph on the pair classes) is written
  (`search/marked_time_graph.py`). First mistake there: the graph is folded, a row stands for its vertical flip too, so blocks have to be taken up to the flip; the count of blocks without an image showed it.
- Storage: the rank of a target among the vertices with the same visible history takes 5.9 bits a row on round 20's table, 6.5 on 186 M rows.
- **70 074 windows**: round 20's table restricted to them (186 M rows) has a value between −0.0001 and 0.0001 with the ties; grown to 245 M rows: −0.0003 / −0.0001 (KKT 2·10⁻⁴). (I took this for 0 within the solver's error. **Wrong**, see 20:55.)
  78 282 windows: 0.0018 at 304 M rows.

### 20:55: correction: 70 074 windows are not closed at 245 M rows

- Solved on from the point above, the value is **0.00084 / 0.00088** (KKT 3.7·10⁻⁵, 16 000 more iterations, still running). At −0.0003 / −0.0001 rows outside the working set were violated by up to 0.16: a solve on the nearly tight rows lies *below*
  the value until it has all the rows that matter, and its KKT measures only the rows it has. The same holds for the value on 186 M rows (0.0001 / −0.0001) and for the 860 M rows without the ties (−0.0006 / −0.0007, 14:17), which say nothing yet.
- What is not touched: 53 660 windows (exact), 61 871 (all rows on the card in every iteration), and every bound (each row checked in integers).
- `search/marked_loop.py` stopped there as closed. Now a loop ends at 0 only if the KKT error is at most 5·10⁻⁵ and no row at all is violated by more than 10⁻³; if it only looks like 0 it solves on. Units 296 and 302 use this. Test:
  `tests/test_marked_loop_restart.py`.

### 21:27: what the ladder says about the ties; the tie with 18 numbers is refuted; R1 stalls

- **53 660 windows, the same growth loop with and without the ties on four columns**: 0 at 20.7·10⁶ rows (round 9; −0.00016 / −0.00004, KKT 1.3·10⁻⁴) and at 21.8·10⁶ (round 9; −0.00004 / 0.00001, KKT 5·10⁻⁵); an earlier run without them closed at 19.6·10⁶. At
  11.5·10⁶ rows the value is 13 % lower with them. So what they gain while the value is large is gone near 0, and a forecast that shifts the closing size by their gain (section 4a) is not supported on this set. All rows are on the card here.
- 70 074 windows with the ties: 0.0008 at 245·10⁶ rows, 0.0003 to 0.0004 at 314·10⁶ (KKT 1.2·10⁻⁴).
- **Θ(centre, live neighbours) of one generation, 18 numbers: refuted exactly**, mean ≥ 3/16153 for every choice, by 14 real patterns (`results/tie-families/x.json`, `search/tie_refute.py check`). Annealing on tori up to 14 × 14 had not found it in eight rounds;
  complete enumeration on 68 small tori (some closing with a shift) by turns with the LP did, together with one annealing on 10 × 10. On the way: patterns on tori with a shift were first written out with the wrong sign, and the exact checker refused them.
- R1 of [PC] (f and Θ anew by the largest cycle mean of the time graph, by turns with h): 0.003417 to 0.003382 on one table and 0.00369 to 0.00318 on another, and no further in four more steps, where the solver has a third to two thirds to gain. Not a stage of the solver.

### 21:37: the comparison made fair; the full tie passes every configuration on small tori

- The last tables of both loops on 53 660 windows, solved to KKT 3·10⁻⁶: 0 at 20 678 926 rows with the ties (largest violation 1.3·10⁻⁵) and at 21 770 144 without (3.9·10⁻⁶). With the ties at 18 030 675 rows: 0.00003 / −0.0003 after 40 000 iterations, not
  decided. The ties do not change the closing size by more than some percent. H.3 (a further mirror tie) is put back.
- `search/tie_cut_all.py`, complete enumeration on all tori R × C with 9 to 28 cells, R, C from 3 to 10 and every shift: the Θ of the programme (from the tie of A.5) needed one correction (largest mean 0.0009, Θ moved by at most 0.009), then no configuration beats it; annealing on
  10 × 10 and 12 × 12 finds nothing either. A function of one 3 × 3 block of x (102 classes) also passes, after 21 corrections. This is evidence, not proof, that the value with unlimited memory is 0.

### 22:48: 70 074 windows reach 0 at 417 M rows

- The loop with the ties on 70 074 windows, round 3: 417 262 130 rows, 319 658 states, value 4·10⁻⁷ / −1.5·10⁻⁶ (KKT 2.9·10⁻⁵), largest violation on all rows 2·10⁻⁴, F(F(x)) ≠ x at 0.00001 of the cells. It took four solves (8 576, 16 000, 16 000 and 16 000 steps); after the
  first the value stood at −0.00006 with rows violated by 0.01, and the corrected stop rule solved on. Before: 0.0008 at 245 M rows, 0.0003 to 0.0004 at 314 M. In floating point, not exact. Kept in `runs/marked-closed-u2`.
- So the rows until 0 on nested sets: 53 660 windows 21·10⁶, 61 871 between 127 and 160·10⁶ (no ties), 70 074 between 314 and 417·10⁶: factors of about 7 and 2.6 for 8 200 more windows each.
- Checked in the log before starting: strips of one generation (H.6 with a tie on one 3 × 3 block needs only x) were measured on 2026-12-26 and are far weaker for the same number of rows. Not tried again.
- Running: `search/marked_shrink.py` (how far can a closed table be merged with its value still 0?) and the memory of the closed 53 660-window table on 61 871 windows (54.1 M rows) against round 21's table there (55.9 M rows, 0.0013 / 0.0020).

### 23:31: closed tables shrink by 30 %; merging on the way does harm; the full tie survives

- `search/marked_shrink.py` on the closed tables of 53 660 windows (one pass merges the families whose potentials differ least for the rows they free, weights half multipliers and half rows; TOL 3·10⁻⁶, at most 30 000 steps):
  with the ties 20.68 → 17.14 → 15.59 → **14.20·10⁶ rows, all at 0**, 12.94·10⁶ not (0.0003 / 0.0004); without 21.77 → 18.05 → 16.42 → **15.68·10⁶**, 14.97·10⁶ not decided (−0.00002 / 0.00008, KKT 10⁻⁴). The loop's own tables of that size have 0.0007 / 0.0014 (15.1·10⁶) with the ties.
- The growth loop with SHARE=0.1 (a tenth of the rows merged before every growth by 30 %): 0.0055 / 0.0056 at 12.0·10⁶, 0.0051 / 0.0054 at 14.5·10⁶, 0.0035 / 0.0039 at 17.6·10⁶ rows, where the normal rule has 0.0022 / 0.0024 at 11.6·10⁶. Stopped. The price rule, which stops merging as the
  value goes to 0, is right on the way down.
- 61 871 windows with the ties: 0.000001 / 0.00001 at 120.9·10⁶ rows (KKT 3·10⁻⁴, not settled); without 0.00004 (dual) at 127·10⁶.
- The full Θ: complete enumeration on tori up to 28 cells and annealing on 12 larger ones up to 20 × 20 give nothing above 0 (`small/sparse/cutfull`). On 9 × 9, 11 × 11 and 13 × 13 the best is below 0.

### 23:47: 61 871 windows with the ties: 0 at 136 M rows, nearly at 103 M

- `ladder/c1_mass`, from the same start as the loop without the ties (55.9·10⁶ rows): 0.0006 / 0.0014 at 69.2·10⁶, 0.00002 / 0.0007 at 79.0, −0.0002 / 0.0002 at 97.3, 0.000001 / 0.00001 at 120.9 (KKT 3·10⁻⁴), 0 / −0.00001 at 103.2 (KKT 1.1·10⁻⁴; this round merged more
  than it split), **0 at 135.8·10⁶** (KKT 2.4·10⁻⁵, largest violation 3·10⁻⁴). Without: 0.0008 / 0.0015, 0.0002 / 0.0008 at 79.9, −0.0001 / 0.0003 at 99.0, −0.0002 / 0.00004 at 127.0, 0 at 160.2. All rows on the card in every solve.
- So the statement of 21:27 that the ties do not change the closing size holds for 53 660 windows only in the sense of 5 to 10 %; on this set they save 15 to 35 %.
- Shrinking both closed tables here (`shrink/ties_c1` from 103.2·10⁶, `shrink/none_c1` from 160.2·10⁶) is running, and on all windows the memory of the closed 70 074-window table (1.48·10⁹ rows) against round 24's (1.30·10⁹), both with the ties (`staged/go.sh`).
- 53 660 windows, end of shrinking: 13.55·10⁶ rows with the ties (0 within 4·10⁻⁵, a looser solve than the others), 15.32·10⁶ without.

### 2026-12-30, 00:24: growth in stages does not pay on all windows; Lean parts

- The table that closes 70 074 windows (319 658 states), used on all 94 592: 1 477 117 869 rows after pruning, start from round 20's point with the ties through `marked_represent.py`; **0.0029670 / 0.0029770** after 15 296 steps (KKT 9.9·10⁻⁶; a few rows of all still violated by 0.34,
  so the value of the point itself is higher). The loop on all windows without the ties: 0.00343 at 1.37·10⁹ rows, 0.00331 at 1.61·10⁹; the ties took 14 % off on round 20's table, which would give about 0.00285. The control solve was dropped for time. So memory chosen for a part of the
  windows is not better memory for all of them; the gain seen from 53 660 to 61 871 windows (neither solve settled) does not carry over.
- 53 660 windows, shrinking with the ties went on to 13.24·10⁶ rows (−1.2·10⁻⁵ / 10⁻⁷, KKT 1.2·10⁻⁵).
- Units `298a` to `298d`: 19 blocks failed in their first minutes. Cause: unit `297` copies back the modules it was asked for, not the eight library modules under them (`StripSilent` to `StripMarkedPack`), so in every part twenty `lake` processes built them at once in one
  folder and read half-written files. `unit_lean_blocks` now builds them once before the pool. Tested in the container on four of the failed blocks: they pass. Every part's second job repeats what failed.

### 2026-12-30, 01:15: the ties save more on the larger set; end of the session on the V100

- `search/marked_shrink.py` on 61 871 windows (at most 20 000 steps a solve). With the ties 103.2 → 85.4 → 77.8 → 74.2 → **70.9·10⁶ rows, 0** (KKT 2·10⁻⁶, largest violation 1.3·10⁻⁴). A larger step to a table of the same size, 70.8·10⁶, was not decided. Without 160.2 → 120.4 → 104.8 → **91.1·10⁶, 0**
  (KKT 4.6·10⁻⁵, a looser solve), 79.4·10⁶ not (0.00002 / 0.0003). Both ended by their own rule at 01:16 and 01:21: the next steps, 67.7·10⁶ with
  (−0.00005 / 0.000005, KKT 6·10⁻⁵) and 85.1·10⁶ without (−0.00004 / 0.0001, KKT 1.5·10⁻⁴), did not settle in 20 000 steps, so the smallest sizes are known to about 5 %.
- 53 660 windows, finished: 13.24·10⁶ with the ties (12.93·10⁶ not: 0.00005 / 0.00008), 15.32·10⁶ without. So the ties save 14 % of the rows on the smaller set and about 22 % on the larger. That puts the mirror tie of [PC] (H.3) back on top of the list.
- From one set to the next (8 200 windows more) the smallest closed tables found grow 5.4 times with the ties and 5.9 times without.
- State: `runs/marked-closed-small` (tables, points, logs of the four), `runs/marked-closed-u2` (70 074 windows, 417·10⁶ rows, not shrunk). On the cluster: `298a`-`h` (four first jobs done), `298`, `302`, `296`.

### 2026-12-30, 08:00: unit `302` hovers at 0, two Lean parts complete, the mirror tie is on the card

- `302` (78 282 windows, H200, `runs/marked-ladder-u3/u3/log.txt`), value of the working set / dual value, worst violation on all rows: 1.96·10⁹ rows 0.00010 / −0.00007, 0.2; 2.79·10⁹ −0.00012 / 0.00005, 0.03; 3.95·10⁹ −0.00017 / 0.00001, 0.0057; 4.94·10⁹ −0.00012 / −0.00012, 0.0033 after solving on
  (KKT 6.8·10⁻⁶ on the working set). The value cannot be below 0, so this is 0 up to the solver's error, but **not closed by our rule** (every row within 0.001). Growth ends here (MAXROWS 5·10⁹); three more jobs can solve on.
- `298e`, `298f`: 232 blocks ok, 0 failed; the shared modules were built once first, as intended. `298a`-`d` have 4, 1, 8 and 6 blocks to repeat.
- H.3, first step (branch `mirror-tie`, worktree on scratch so that the cluster's jobs keep their code): N(x, y on a', a, b, c; z on a, b) in `csrc/marked_rows.cu` and `search/marked_lp.py`, `TIME_WIDTH=-7`, 2²² numbers by a multiplicative hash of the smallest of the four images; only rows with a mark
  at a or b read it (without marks z = x there and the tie of P.10 does the same). Tests: the operator is the one written out from the definition, odd under left-right and even under up-down, its transpose is the transpose (6 pass); sums over real oscillators telescope (17 pass).

### 2026-12-30, 08:35: the mirror tie that sees z is not worth it; the exact stage at the value 0 learns the ties

- **H.3** (N on x, y on four columns and z on the two middle ones). 53 660 windows, 13.2 M rows not closed (`gl-marks/small/mirror/a5`), 25 000 steps from one point: 0.0015726 / 0.0020021 without, 0.0015729 / 0.0020008 with. Cause (`imbalance.py`): rows with a mark at a or b carry 0.09 % of the mass there, their
  imbalance under the mirror image is 0.03 %. Shrinking the smallest closed table by a tenth with it: not closed (0.00075 / 0.00096). On all windows there is more to act on: 9 % of the mass and an imbalance of 0.8 % in round 35's solution, 2.6 % and 0.2 % on 78 282 windows. So the test that counts: round 20's
  table, 6 000 steps from the point with both ties (0.0036204 / 0.0035213): **0.0036192 / 0.0035491 without, 0.0035722 / 0.0034655 with** (KKT 7·10⁻⁵ and 1.1·10⁻⁴), 0.059 against 0.099 s a step. That is 1 to 2 %, the bar was 5 %. The gap measured on 2026-12-29 (0.0070, against 0.021 and 0.017 for the two ties that were adopted) had said as much.
- **The exact stage at the value 0 did not know the ties** (it stopped at an assertion), and the end of `marked_grow.py` looked for the state of the last solve under an old name: unit `302` (and `296`) would have failed after its last solve. Now `marked_exact.py` has the numbers of the ties as further unknowns
  (tests: rows, 64-bit operator and kernel agree for Psi alone, M alone, both), `marked_work_exact.py part | whole` carries them along, and `marked_unit.finish` takes parts by turns: rows outside the part that end up violated join the next part. If 0 does not come out, the value as it is becomes the bound.
- **Unit `302`** at 08:28, after 12 000 further steps at 4.94·10⁹ rows: 0.0001260 / 0.0000407, KKT 9.9·10⁻⁵, rows outside violated by up to 0.03, defects at 0.16 % of the cells (0.58 % before). So -0.0001 was not the value either: **it is 0 within about 10⁻⁴, not more**. The loop goes on (merge, then grow again up to 5·10⁹ rows).
  At its end `marked_grow.py` now solves on first when the value is below 3·10⁻⁴, and near 0 the room above the value is at least 10⁻⁴ instead of a share of it.
- 08:40: the end of `302` tried out on a small scale (`runs/exact-e2e` on scratch): 53 660 windows, 13 236 547 rows, both ties. Part: 471 671 rows on 195 513 vertices (slack < 0.05, trimmed); 18 257 tight rows, solved exactly over 2²⁶; every row in integers; `marked_check.py`: 2 480 608 vertices, 26 381 852 steps, 62 sweeps, **HOLDS: density ≤ 1/2 + 0**.
  A first try with slack < 0.005 (193 913 rows) left rows outside the part violated by 0.0015; hence the wider part and the turns. 33 tests pass (`test_marked_exact.py`, `test_marked_work.py`, `test_marked_loop_restart.py`).

### 2026-12-30, 09:10: ties on five columns do not help; where the rows of a closed table are

- Why look: on round 20's table and on 53 660 windows 75 % and 94 % of the solution's mass is on vertices whose two states both know the fourth last letter, and the solution is ten times further from the ties on five columns than from those on four (`five.py`: 0.0059 and 0.0077 against 0.0005 and 0.0008).
- First try, rows that do not know the letter read nothing: not sound, and the value goes below 0 (-0.011 / -0.003 after 10 560 steps), so it says nothing. (The sound form with bounds was tried in the programme with two generations, 2026-12-27: the mass moves to the states that do not know the letter.)
- Then every state knows it (`five/product.py`: table × fourth letter), Ψ5(x on five columns, y on three) and a mirror tie on (x, y) on five columns, both exact; they cancel on real oscillators (tests `longer`, -8 and -9). 53 660 windows, 45.7 M rows, 15 000 steps from nothing: 0.0063402 / 0.0069290 (KKT 2.1e-3) with the ties on four columns,
  **0.0061559 / 0.0068515** (KKT 4.1e-3) with those on five. 1 to 3 %, and neither is settled, so the difference is inside the solver's error. The same steps bring the loop's own memory to 0 with fewer rows: it is long memory that brings the value down, not wider ties.
- Rows of base × fourth letter: 45.7, 209.4, 412.6, 757.3 and 1 922.3 M on 53 660, 61 871, 70 074, 78 282 and all windows (base alone 7.7 M on the first).
- **Where the rows are** (`five/where.py`, `where2.py`): one vertex per block (letters of a', a, b and marks) would need 5.6 M rows on 53 660 windows, 22.4 M on 61 871, 37.6 M on 70 074. The closed tables have 13.2, 70.9 (both shrunk) and 417 M. The copies are of calm blocks: 339, 634 and 2 128 a block in the mean, 1.9, 3.1 and 11 for
  blocks with marks. On 70 074 windows 33 % of the rows go from calm to calm (99.99 % of the mass), 8 % are silent, 10 % go from calm to marks, 48 % start at marks.
- Exact stage, phase 2: it now looks every 16 000 steps (`CHUNK2`) whether every row is tight or has its slack, and stops there; before, it ran on to the KKT target. Being tried on 61 871 windows.
- 09:13: **61 871 windows are exactly 0**: 70 877 546 rows with both ties on four columns, D = 2²⁶, every row in integers, `marked_check.py` HOLDS (10 944 337 vertices, 141 479 629 steps). `results/strip-marked-61871-exact`.
  The first try ran past the point it needed: phase 2 had every row tight or with its slack early on, but its KKT error does not fall (the dual side is degenerate), so the old rule would have gone on to 500 000 steps. With a look every 16 000 steps it stopped at 32 000
  (34 499 tight rows, none between, residual 6e-9). Units `302` and `296` read the same code. 70 074 windows (417 M rows) are next.
- 09:32: **Lean, certificates with both ties on four columns** (ROADMAP L.5), in three new files so that the modules of the running Lean jobs stay as they are:
  `GolDensity/StripTiesCert.lean` (`payAt4`: a row reads the fourth column letter `d`, so Ψ and the odd term are functions of the windows seen and of `d`), `StripTiesFold.lean` (vertical flip), `StripTiesCheck.lean` (`density_of_numbered_ties`: finite tests on tables of numbers).
  Order, silent steps and start are taken from the certificate without the ties and a larger η (`slack`), so none of those proofs is repeated. Axioms: propext, Classical.choice, Quot.sound. Each file checked alone against locally built modules, not with a full `lake build`.
- 10:15: **70 074 windows are exactly 0**: 417 262 130 rows, both ties, D = 2²⁶, 57 319 tight rows; `marked_check.py` HOLDS (58 930 378 vertices, 833 922 220 steps). 59 minutes in all, 41 of them the search for a point where every nearly tight row is tight or has slack.
  `results/strip-marked-70074-exact`. The path to an exact certificate has now worked up to 417 M rows; at `302`'s size (5·10⁹) the nearly tight rows would be about ten times as many as here, and still fit on the card.
- 11:20: **the ties reach Lean's kernel** (L.5). `GolDensity/StripTiesFast.lean`: records `G` (64 fields a window: the odd term and ψ for the next column letter) and `Q` (8 fields: ψ), `fVert4`, `fTie` (flip and oddness, by windows), `density_of_pack_ties`, `oscillator_density_of_pack_ties`; standard axioms.
  `search/marked_lean_export.py` and `csrc/marked_lean.c` write and use them; without `psi` in the certificate the output has the old form.
- 53 660 windows, table with the ties: 3 576 507 vertices, 29 318 680 letters (without the ties 4 875 825 and 37 223 589). In Lean: 32 data modules (220 to 516 s each, five at a time), `StripTie1` with start and next, blocks S0, S6, W3, W64, W101, T3, T64, T101, V0, V60, V120, V180, V217 all pass (a block of 16 384 vertices 106 to 192 s); the last theorem
  checked with its four test results taken as axioms, only for its form. The other blocks were not run: unit `303` is a stronger statement of the same kind.
- **Weights for the pruned blocks** (`search/marked_lean_close.py`): on 61 871 windows, with five rounds of pruning, a factor of 8 from round to round was not enough (no potentials after 27 minutes of sweeps); a factor of 32 gives them after 71 sweeps. But with 262144 for the first round a potential passed 2⁴⁷, the size of its field;
  `M='16384 512 32 4 1'` gives 2^43.6. 8 557 954 vertices, 88 332 970 letters, 64 data modules, 794 blocks: unit `303`.
- Shrinking 70 074 windows: 417 M rows less 20 % (343.8 M) and less 10 % (379.0 M) are undecided after 20 000 iterations each (0.0000877 and 0.0000215 dual, KKT 9e-5 and 1.4e-4). Undecided is not refuted.
- 11:30: the exporter without ties, checked: on the certificate of `results/strip-marked-nd90-exact` the version before the ties (ef66437) and the present one write the same files, byte for byte. (They are not the files of `results/lean-marked-nd90/files.sha256.gz`, of which 37 of 257 agree: those were written by an
  older version or with other settings, not looked into further.)
- A resumed `lean-blocks` job skipped `pre` as done and let all its lake processes build the library under the blocks at once, the fault of units 298a-d again; now it is built once before (`src/gol_density/units.py`, test added). It would have met unit `303` only in its second job.
- `298`: all 1 857 blocks are built; the final job (2519606, since 10:51) reads them again and then checks the last theorem.
- 11:29: **shrinking 70 074 windows ends without a smaller table** (`search/marked_shrink.py`, with the ties, from 417 262 130 rows; 20 000 iterations each): 343.8 M rows dual 0.0000877, KKT 8.8e-5; 379.0 M rows 0.0000215, 1.4e-4; 397.7 M rows 0.0000060, 2.4e-5. The last one misses the limit of 5e-6 by
  a hair, so 0 may well be reached there; none of the three is shown to be above 0. The size that is proved stays 417 M rows. On the smaller sets shrinking saved a third (20.7 to 13.2 M and 103 to 70.9 M).
- **70 074 windows have potentials for Lean's form** as well: `M='16384 512 32 4 1 1 1'`, 82 sweeps, 35 150 493 vertices, 474 192 659 letters, largest potential 2^42.1. The first try stopped on an assertion: the certificate has weights of its own (at most 0.8 D) on 927 860 of the pruned blocks, which
  `search/marked_check.py` wanted to be 0. Both sums over the images of a block are 0, so the two are added now (test: `test_the_weights_go_on_top_of_the_certificate`); at 61 871 windows there are none and nothing changes.
- 11:55: **unit `303` runs** (submitted by the user, jobs 2576983 and 2576985). The first job ended after 671 s: 21 of the first 22 data modules had failed, 18 of them together after 18 s, and the unit stops when a data module fails. The second job built all 21. The cause is not known for sure, their logs were
  overwritten; the library modules under them were built and unchanged, so I take it for a race between twenty `lake` processes that start at once in a new local copy (as with 298a-d). `src/gol_density/units.py` now: one `lake build` of what the data modules import before the first pool, every failed
  module tried once more in the same job, and the log of a failure kept (test added). Unit `304` gets this; the running jobs do not.
- **12:00 to 12:20: two generations once more, and sums of certificates** (V100; branch `two-generations`, `TWO=1`; asked by the user: what are the bottlenecks, which new ideas are there?). ROADMAP 4c.
  - `TWO=1`: no marks, no window (y, z), Θ and Ψ as functions of one generation. Tested: `test_everything_telescopes` on real oscillators (six cases, ties included) with random unknowns. The graph of 3 letters has 48 032 vertex orbits, the number of 2026-12-26.
  - Growth loop on all 94 592 windows from 3 letters (`GROW=1 MERGE=0.25 TIME_WIDTH=-5`, 8 000 iterations a round, KKT 2·10⁻⁵ to 10⁻⁴ from round 4 on), rows and value: 1.28 M 0.0243; 3.25 M 0.0128; 5.7 M 0.0114; 10.1 M 0.0103; 17.0 M 0.0096; 25.9 M 0.0091; 31.4 M 0.0089; 38.2 M 0.0088.
  - Four letters in every state (36.6 M rows, from zero, 16 000 iterations): 0.0145 / 0.0152 with the ties on four columns (KKT 1.1·10⁻², not settled), 0.0148 / 0.0150 with θ on 3 × 5 blocks. Memory where the dual asks for it is worth more than ten times the rows.
  - Before the run I said that the old programme had no growth loop. Wrong: it had one (`allT`, `allW`), with four letters in every state, and stalled at 0.0056.
  - `search/marked_sum.py`: the union of the graphs of J tables with one more index a row, the row of the coarse graph below it. Coarse 1 283 103 rows, 0.0243171. Joint table 3 956 482 rows: 0.0181810 / 0.0181877 (KKT 1.6·10⁻⁴). Every second split, 2 466 475 rows: 0.0195298 / 0.0195310. Sum of the two halves, 4 958 285 rows: 0.0195064 / 0.0194993
    (KKT 6.8·10⁻⁶). The other half alone was not solved.
  - Forecast from the approach to 0 (rows at 0 over rows at a given value): 20.7 / 11.6 M from 0.0022 to 0.0024, 103 / 55.9 M from 0.0013 to 0.0020, 417 / 245 M from 0.0008.
- **12:27: unit `298` finished: `StripRegular.oscillator_density_Osc6`, density ≤ 0.502217874 for every oscillator, in Lean** (2 121 modules, 201 core-hours over units `297`, `298a`-`h`, `298`; peak 28.8 GB; axioms propext, Classical.choice, Quot.sound; `results/lean-all-Osc6`).
  619 715 189 letters, so 1.1 to 1.2 ms a letter with everything.
- **What a row costs Lean's kernel, and what a big number costs** (gl1011, one core of a loaded node; `lean` without Lake, `profiler`).
  - 256 vertices with 2 733 letters of the 53 660-window certificate: the whole test 2.8 s (1.02 ms a letter), the loop over the letters alone 0.2 s, with the record of the target 0.91 s, with that and a record of Q 1.76 s, with the comparison of the two states 0.99 s.
  - Loops of `Nat.land`, `lor`, `xor`, `shiftRight`, `add` and `sub`: 3.2 µs an operation at 96 bytes, 4.7 at 960, 13.5 at 9 600; at 16 000 bytes 20 to 36 µs for one or two of them. A literal of 128 KB takes longer to parse than the time limit of 100 s (quadratic), so data stay in chunks of a few KB.
- **How the rows hang together** (Lean's vertices of the certificates at 0; sources and targets as the two sides of a graph): 53 660 windows 29.3 M rows, 53 127 pieces, 19.1 rows a target; 61 871 windows 88.3 M rows, 97 191 pieces, 16.5 rows a target. Table entries (state, letter) 4.9 M and 7.3 M; partners of a state 68 and 73 in the mean, 1 755 and 3 719 at most.
  Blocks: next to marks 1 to 1.1 rows for each (pair of last letters, letter), in calm parts 390 to 640.
  What a test target by target touches on 53 660 windows: 2.05 M pairs (target, letter), so 14.3 rows a pair, and 85 % of the rows belong to targets with at least 16 rows; 1.19 M pairs (piece, state), 0.18 M pairs (piece, letters that it forgets).
- **Half-steps** (count, no solve): top state first 0.50 / 0.53 of the rows, and 0.72 / 0.56 from the vertices in between: 1.22 and 1.09 in all. Not a saving.
- **Every configuration from a marked certificate** (`GolDensity/StripMarkedOrbit.lean`, 537 lines, 26 s; the proofs of the periodic theorems with the period taken out): `MPack.longtime_of_pack_ties`, `MPack.longtime_of_pack`; axioms propext, Classical.choice, Quot.sound.
- **12:51: `StripRegular.longtime_density_Osc6`: long-time average density ≤ 0.502217874 for every configuration, in Lean** (`GolDensity/OrbitDensityMarked.lean`, checked on top of the modules that unit `298` had built, 51 s; axioms propext, Classical.choice, Quot.sound; `results/lean-all-Osc6/orbit.log`).
- **13:39: unit `303` complete**: `StripRegular.W61871_density` in Lean, density ≤ 1/2 for every oscillator with windows in the set of 61 871 (794 blocks, 41 core-hours, standard axioms, `results/lean-marked-61871`). The first certificate with the ties on four columns that Lean has checked.
- **Lean's row test 2.4 times faster without a new proof.** The tree walks got the number of the chunk as a term, and the kernel evaluated it on every level. `seqN F e` = `Nat.rec 0 (fun n _ => F n) (e + 1)` is `F e` by definition and evaluates e first. 53 660 windows, 512 vertices with 4 426 letters:
  5.93 s before, 3.68 s with the walks forced, 2.62 s with whole records forced (2.6 to 2.7 s on repetition with either; noise ±1 s when four run at once). 61 871 windows, 1 024 vertices with 11 585 letters: 13.5 to 5.58 s. States 4.5 to 2.9 s, a window block 1.76 to 1.59 s, ties 0.69 to 0.68 s.
  A test with every shared value forced (`fVert5`, equal to `fVert4` by `rfl`) is no faster (2.7 s) and was not kept. Parts of the 9.7 s for 2 048 vertices (18 349 letters): vertices alone 1.1, letter mask 1.15, loop and letters 1.0, records of the targets 1.1, entries of the states 0.8, record Q 0.15, silent steps and order 0.4, the rest sums and comparisons.
  Built into the exporter; the root file of `304` was changed in place before that unit started (old one: `runs/lean-ties/StripW70074.before-seqN.lean`), after the same change had been checked on 61 871 windows (root file, a vertex block, the last theorem).
- **Block tie, search ended: SURVIVES.** 16 rounds, 13 478 patterns on 102 classes, v = 0; in the end 12 quiet searches in a row (9 × 9 to 16 × 16, 8 192 runs each, best mean 10⁻⁶ or less). The tie had to move by up to 0.17 from its start, so the set of good ties is getting small.
- **A larger card for the last step (G.13).** `gpu-rtx6000`: 96 GB a card, nodes of 1.5 TB; the account may use it (`sbatch --test-only`: 2027-02-16 for every shape asked, from 24 GB and 30 minutes to 700 GB and 24 h, so the date says little). PyTorch for Blackwell is in `runs/torch-cu128`, `bin/libmarked_rows.so` has sm_120 code; no job of ours
  has run there. `AFTER=` in `search/marked_grow.py`: begin with the newest round of another unit. Tested on 53 660 windows from round 8 (18.0 M rows): four rounds, eta 9e-7, 3e-7, 1.9e-6, 1.9e-5, KKT 1.6e-4 to 7.2e-4 (not settled), then stopped by me to free the card. Units `305` (test of the card) and `306` (up to 2.5e10 rows) written, dry runs only.
- **Unit `302`**: rounds 6 and 7 at 4.90e9 rows: eta 3.7e-6 (dual 8.0e-5, KKT 3.1e-4), -7.3e-5 (-1.6e-4, 8.6e-5). It does not settle: 3.6e8 to 6.5e8 rows are near, 2.3e8 to 4.0e8 fit.
- **Eliminating vertices of the working set (I.6)**: counted, no gain in memory.
- **Cylinders (H.7).** For a fixed tie the worst configuration of vertical period n is a longest path over columns of x. Mode 0 (Theta of one 3 x 3 block of x): states of 4 columns; mode 1 (full window): 6 columns. A sweep over 2^30 states (n = 5) takes under 1 s on the V100.
  - Block tie from the end of the search of H.6 ("SURVIVES"): holds for n = 3, 4 up to 1e-5, broken at n = 5 at once. 12 rounds at n = 5, then 27 rounds with n = 3, 4, 5 and the later generations of every pattern: 13 412 to 13 627 patterns, v = 0 still; ended by an error (the card was busy: 46), not by a result.
  - Full Theta of H.6 (`cutfull/theta`), as it was: holds for n = 3, 4 (4 s) and n = 5 (86 s, most of it waiting for the card) up to 1e-5.
  - Symmetric Theta, tolerance 0: holds for n = 3, 4 at once; n = 5 needs one correction (8 phases of one pattern, the tie moves by at most 0.16), then n = 5, 3, 4 hold with one tie.
  - **A false result on the way:** "vertical period 5 HOLDS, highest 2047.990" for a tie made from 8 patterns alone. The potentials had reached 2^31 and nothing could rise any more. Values are now capped at 2^30 and a capped state counts as rising; test added. All runs reported as holding have highest potentials between 3 and 9.
  - Independent check in C (`csrc/tie_cyl_check.c`; states x on 3 columns, y on 2, z on 1, up to symmetry: 1 926, 215 150, 7 428 884): HOLDS for n = 3, 4, 5, the last pass over every step raises nothing. A tie of zeros is refused.
- **Correction (15:00):** the entry on cylinders and the status report of the afternoon called n = 3, 4, 5 new. For oscillators n <= 4 has been in Lean since October (`GolDensity/Cylinder.lean`), for every time period; n = 5, 6, 7 for time period 2 (`VPeriod*.lean`). New: n = 5 for every time period, n = 3 to 5 for configurations
  that are not oscillators, and the single tie.
- **Banning windows by local moves (I.7), dropped.** With Theta fixed the sum of e is a function of one configuration x, so a largest one cannot be improved by any local change, and windows that occur in no such x could be left out of the programme. Measured with T345 on 24 x 24 tori (`(x, y)` windows that occur, of 94 592): 1 728 000 cells
  that no single flip improves: 80 318, still growing; 230 400 cells that no change of a 2 x 2 block improves: 52 619, still growing. At equal samples of 6 912 cells: single flips 20 354, 2 x 2 14 335, 3 x 3 10 226, annealing with 300 sweeps 10 896, with 3 000 sweeps 7 684. The number falls too slowly, and to show that a window cannot occur
  would need every surrounding of 13 x 13 cells or more.
- **Vertical period 6 (15:05): HOLDS for the tie of n = 3, 4, 5, unchanged.** `tie_cyl_check T 6 30`: 219 791 710 states up to symmetry (321 s), 14 066 669 440 steps, nothing raised from sweep 11 on, the pass over every step raises nothing (1 765 s, 5 threads). Largest potential 9.897 (4.83, 6.78, 8.22 for n = 3, 4, 5: about 1.7 a row).
- **The tie on one 3 x 3 block (14:47): holds for n = 3, 4, 5** after 133 rounds (14 848 patterns), up to 1e-5; checked by `tie_cyl_check` (states without z: 1 062 for n = 3): n = 3, 4 exactly, n = 5 up to 1e-5 (tolerance 0 not settled in 60 s). At n = 6 the search first ran into a bug: potentials of 1024 and "no cycle found". The kernel wrote W and L
  while other threads of the block still read them; with 32 threads (n <= 5) they run in step, with 64 not. Fixed, test `test_no_potential_is_more_than_a_path_gives` (fails for n = 6, 7 on the old kernel, passes for n = 4, 5). No result for n <= 5 is touched: the C program confirms them. After the fix a 6 x 10 pattern of mean 0.0192 against that
  tie; corrections at n = 6 and 7 go on (round 9 at 15:16, v = 0).
- **Rows by their detours (G.14).** First measured on solved tables: rows needed at the start of a round so that the rows with a multiplier at its end are in. 61 871 windows, 136 M rows: no difference. 70 074 windows, 417 M rows: for 99.9 % of the mass 24 M rows by detours, 36 M by slack; for 97 % of the rows 59 M against 65 M. (A run with the wrong
  predecessor table was thrown away.) Then the solve with `MAXROWS=2.3e7`, `STEPS="3000 4000 5000 5000"`, `MOVES="0.03 0.02 0.01"`: by slack 22.6 M rows, 6.3 M after trimming, -0.00072 (dual -0.00068), worst row 3.03, 71 719 766 rows violated by more than 0.01; by detours 22.5 M rows, all of them usable, -0.00011 (-0.00022), 0.0945, 8 065.
  Without a bound on the moves: by slack -0.102, by detours -0.0003 after two stretches (stopped by me).
- **Unit `302`, round 7 (14:56):** eta -2.9e-6 (dual 6.8e-5, KKT 7.1e-5), worst row 0.044. Not settled; the loop merges and goes on.
- **Unit `307`** written: n = 7 for the full tie, about 7e9 states. The checker walks its hash table directly (13 bytes a slot, any number of slots) and stops when the table is full (it looped for ever before); n = 4, 5 as before.
- **Fourth note of the user, [SC] (shards and contracts), evaluated** (ROADMAP 4d). Pieces (`csrc/marked_pieces.c`): 70 074 windows 138 420 pieces, largest 12.6 M rows, 6.3 % of the pairs present in the piece of a row; 78 282 windows (4.9e9 rows) 1 324 585 pieces, largest 123 M rows, 1.0 %. Memory of `marked_rowgen` on 4.9e9 rows: peak 66.1 GB.
- **Vertical period 6 a second time (15:25)**, with the new version of the checker: 219 791 710 states, 14 066 669 440 steps, settled in 15 sweeps, largest potential 9.8967, 2 403 s on 4 threads. The two versions are the same program at heart, not independent ones.
- **The detour rule on unit `302`'s table (4 903 877 744 rows, from its point of 14:56), 15:15 to 15:50: worse than the old rule.** Start: worst row 0.043, 21 771 rows violated by more than 0.01. Working set 298 M rows (detour < 0.129). After 3 000 iterations 0.000236 / -0.000299, KKT 5.3e-4, worst 0.144, 1 569 592 rows; second working set 272 M rows, after 8 000
  iterations 0.000291 / -0.000424, KKT 7.1e-4; then `detours` ran out of memory (five vectors over the vertices instead of the two it needs; repaired). For comparison the old rule in `302`, first stretch: 635 278 -> 307 614 rows, and 23 -> 363. So the gain on 70 074 windows does not carry over, and `296` stays with the old rule.
- **Moves that shrink (15:51 to 16:08)**, 70 074 windows, 417 M rows, `MAXROWS=2.3e7` (5.5 %), detour rule with the tight cycles put into the core (`TIGHT=0.5`), `STEPS="3000 4000 5000 5000 4000 4000 4000"`, `MOVES="0.03 0.02 0.01 0.005 0.002 0.0007 0.0002"`. The tight cycles change nothing here: the first 17 000 iterations are those of the
  plain detour rule (rows violated by more than 0.01 at the third look 3.0 M against 2.8 M, value -0.000115 / -0.000207 against -0.000110 / -0.000222). The moves do: after the stretch at 0.005 66 rows violated by more than 0.01, at 0.002 none, at the end the worst of all 417 M rows is 1.05e-3 (one row over 0.001). But the point then stops above the value:
  0.000196 / 0.000215, KKT 4.1e-3, true value 0; the multipliers fell from 3.2 M rows to 0.26 M, the bounds carry the rest. Not settled either, from the other side.
- **Unit `302`'s extra solves** (`solve_on` in `search/marked_grow.py`) take `MOVES` of the unit from its first entry each time, 0.03: a point with 23 rows violated by 0.01 had 363 after the first stretch. Test with 0.005, 0.003, 0.002 on its table started 16:12 (`small/ladder/keep7`, hard links to `g7`, `p7`).
- `MOVES='auto 0.03'` (`Trust` in `search/marked_rowgen.py`): the bound follows the largest violation on all rows, 0.4 times smaller over 0.02, twice as large under 0.003.
- **K.4, first try void**: the pair of tables on 61 871 windows (103 to 136 M rows) starts from a point that is at 0 already; 5 % of the rows then settle in two stretches. Started again from the 52 M-row table (0.0013 / 0.0020) to the one of 103 M (value 0), 5, 2, 1 and 0.5 %.
- **Small moves on unit `302`'s table (4.9e9 rows, 16:12 to 16:59)**, from its point of 14:56, slack rule, `THETA=0.1`, `STEPS="4000 5000 5000 5000"`, `MOVES="0.005 0.003 0.002 0.002"`. Rows violated by more than 0.01 at the looks: 21 771 (start), 135, 0, 0, 0; by more than 0.001: 69 080, 47 118, 47 521, 28 249, 54. Value and KKT: -0.0000033 / 0.0000179,
  2.1e-5 (4 000); 0.0000008 / -0.0000103, 1.1e-5 (9 000); 0.0000077 / 0.0000039, 1.8e-4 (14 000); 0.0002503 / 0.0005084, 4.2e-3 (19 000). The best points of this table so far are those at 9 000 and 14 000; the last stretch went off.
- **Why it goes off: the step weight omega.** In the four stretches 1.7e-6, 2.8e-6, 3.5e-5, 7.3e-4 (last lines of the solver). At a restart omega follows |change of mu| / |change of y|; with y held in a narrow box the second falls, omega rises, the multipliers gather on few rows (9.7 M to 3.3 M) and the dual residual grows. The same end on 70 074 windows at 16:08.
- **`OMEGA_MAX`** (`omega_max` of `strip_fast_lp.solve`, default none). 70 074 windows, 5.5 % of the rows, detour rule, `MOVES="0.03 0.02 0.01 0.005 0.002 0.002 0.002"`, `OMEGA_MAX=1e-5` (17:05 to 17:23): at large moves worse than without (rows violated by more than 0.01 at the looks 6.9, 12.4, 8.2, 1.6 M), at small ones 0, 0 and 1; KKT 8.2e-5, 6.6e-5,
  5.9e-5; value -0.0001341 / -0.0002161, -0.0001314 / -0.0001975, -0.0001288 / -0.0001879 after 21 000, 25 000, 29 000 iterations. No drift, but slow: what the large moves lost comes back by 3e-6 a stretch. So: small moves and the ceiling belong to the last solves on a table, not to the first ones.
- **The tie on one 3 x 3 block, vertical periods 3 to 7 at once (17:23).** Task started 15:12 with the repaired kernel from the choice that holds for n = 3, 4, 5: 11 rounds, 121 new patterns (14 969 in all), the tie moved by at most 0.105. Then on the GPU HOLDS up to 1e-5 for n = 7, 5, 4, 3, 6 (each settled within 32 sweeps, largest potentials 8.68, 6.68, 5.59, 3.00, 7.68).
  In whole numbers (T = rint(2^20 theta)) by `tie_cyl_check`: n = 3, 4 with tolerance 0; n = 5 with 1e-5 (0 not settled in 45 s); n = 6 with 1e-5 (13 141 633 states, 20 sweeps, largest 8.158, 108 s); n = 7 running. A 1e-5 mean of e is a density of 1/2 + 5e-6.
- **`search/strip_x5.py`** (ROADMAP H.8): five rows of x, 2^(5 w) rows for w columns; test on random tori and against the transpose.
- **Small moves with the ceiling on unit `302`'s table (17:24 to 18:13)**: 4 903 877 744 rows, from its point of 14:56, `STEPS="4000 5000 5000 5000"`, `MOVES="0.005 0.003 0.002 0.001"`, `OMEGA_MAX=1e-5`. Rows violated by more than 0.01 at the looks: 21 771, 135, 0, 0, 0; by more than 0.001: 69 080, 47 669, 47 611, 34 072, 1 198. Value and KKT:
  -0.0000028 / 0.0000173, 2.0e-5; 0.0000012 / -0.0000098, 1.1e-5; -0.0000081 / 0.0000008, 8.9e-6; -0.0000103 / 0.0000427, 5.3e-5. Worst row at the end 6.6e-3. No drift. By our rule (KKT 5e-5, worst row 1e-3) not closed yet. Kept: `keep7/q7cap.npz`.
- **`near_zero`** (`search/marked_rowgen.py`): a solve that goes on from a point of the same table with both values under 3e-4 takes `MOVES_ON="0.005 0.003 0.002 0.001"` and `OMEGA_MAX=1e-5`; the ceiling works only in stretches with moves of at most 0.005 (`SMALL`). The running `302` reads the file anew for every solve.
- **`slices`** (`search/marked_work.py`): keys and blocks of the vertices go to the card with the pieces from 4e8 vertices on. Same residuals and same rises, bit for bit (`test_keys_with_the_pieces`).
- **K.4, second try void**: g5's `old` counts the states of g4m, not those of the start table g0m (IndexError). Third try with a map from `marked_represent.py` (the representative is there 0.996 of the time).
- **`strip_x5.py`, first run failed**: `pdhg` reads `op.lo` as a box on the unknowns, which was the name of an index array. Renamed, `test_solver_runs` added.
- **Reading from scratch**: 6 GB of `g7.dst`, 4 readers, 1.50 GB/s. **Queue estimates** (`--test-only`, 18:08): V100 one or two cards 01-02, three cards 01-04, A100 slice 01-12, `standard` 01-29, `largemem` 02-05, RTX 6000 02-14, A40 04-16.
- **Five-row strips, w = 5 (18:18 to 18:33)**: 33 554 432 rows, 2 097 255 unknowns, T free (start: the tie that holds for n = 3 to 7). After 12 160 iterations 0.013478 / 0.013686, KKT 5.6e-4; ended by `timeout 900`, so no certified value. By the rule set before (0.0088 at 38 M rows, I.1) H.8 stops. The second solve, T fixed, was stopped by me at its start.
- **GPU tests of the row solver**: 22 passed (295 s), with `near_zero` and `slices`.
- **Correction: the running `302` does not use `near_zero`.** Its loop (`low` in `search/marked_loop.py`) solves on only if both values are at most `ETA_STOP`=5e-6. Round 9 (18:45): 4 902 347 756 rows, 0.0003021 / -0.0002816, KKT 5.8e-4, worst row 0.045, so it merges and grows instead. Now `marked_rowgen.py` itself goes on with small moves (`wants_tail`:
  both values within 5e-4 of 0 and KKT > 5e-5 or worst row > 1e-3; stretches 4000 5000 5000), which the running job takes from its next solve on; `ETA_STOP` of the unit is 5e-5 from its next job on.
- **Private memory between two solves** (sampled every 0.1 s, mapped files not counted; 103 204 127 rows, 8 768 341 vertices): merge 1.76 GB at most (python 1.70, `marked_orbits` 1.15, `marked_prune` 1.02), split 1.56 GB (python). By its arrays a merge at 1.3e10 rows and 7.3e8 vertices would hold about 110 to 120 GB, a solve about 123 GB (7.1 bytes a row and
  about 30 GB of near rows): both under the 180 GB of a V100 node. What `sacct` shows for `302` (173 GB) contains file pages that the system can take back. So the card, not main memory, decides whether the work of `296` fits a V100.
- **The tie on one 3 x 3 block, n = 7, in whole numbers (19:03)**: `tie_cyl_check`, 287 578 042 states up to symmetry, 36 809 989 376 steps, tolerance 1e-5: nothing raised from sweep 18 on, largest potential 9.4211, 5 826 s on 4 threads. HOLDS. So n = 3 to 7 are confirmed by both programs (n = 3, 4 with tolerance 0).
- **K.4** (61 871 windows, g0m to g5, 103 204 127 rows, start 0.0013299; `STEPS` 3000 and 7 x 4000, `MOVES` 0.03 to 0.002, `OMEGA_MAX=1e-5`): detours, 5.2 M rows: -0.0002406 / -0.0001845, KKT 5.6e-5, worst 1.7e-2, 9 rows over 0.01. Slack, 5.2 M: -0.0064065 / -0.0058579, KKT 5.4e-4, worst 7.7, 23 460 593 rows. Detours, 2.1 M:
  0.0039576 / 0.0008933, KKT 3.0e-3, worst 0.28, 29 495 rows.
- **Where the time of a round goes** (`302`, round 9, 17:00:22 to 18:45:17): merge 1 628 s (masses and families 816, build and prune 467, carrying the point 251), split 1 706 s (masses 696, `separate` and counting 994), build 503 s, solve 2 458 s (load and start 284, looks and set-up 958, 12 000 iterations 1 103, last look 113).
- **Compressibility** (`g7` of `302`, 4 903 877 744 rows, 4 x 1.5 M consecutive vertices, 73 325 665 rows): targets raw 4 bytes; lz4 -1 1.42, zstd -1 0.97; as differences to the last row with the same byte, by planes 1.11 and 0.75; entropy of the length plus raw bits 1.00; letters lz4 0.10, zstd 0.05. 34 % of the differences are 0, 15 % 1 to 8, 29 % negative.
- **`marked_defect` streams the rows** (pread, pieces of 4 M rows) and takes the multipliers as lists; its count mode reads silent rows only in passes 2 to 4. 103 M rows: same contexts, masses equal to 1.6e-19, counts equal. 4.9e9 rows: 40.5 s on 4 threads (dense and mapped, in `302`: about 700 s with writing the file).
- **`marked_separate`**: numpy 49.4 + 48.2 s, C 0.13 + 0.16 s on 4 threads (78 361 entries, 41 235 states), same separated mass to 12 digits. A whole split on 61 871 windows 131 s before, 11 s now: same states split, 14 of 8 987 074 steps go to the other half, contexts whose score is 0 up to rounding.
- **Carrying a point between tables in C** (`csrc/marked_carry.c`: `join`, `gather`, `places`): 70 074 windows, 417 M rows, same numbers bit for bit; vertices under vertices 7.4 s to 0.6 s, lift 20 to 9 s, the merge's carry 16 to 8 s. Lookups by pieces that began anywhere read scratch at 0.2 GB/s; whole aligned blocks of 16 MB at 1.4 GB/s (plain reads: 1.6 to 1.9).
- **Table builder, 417 M rows, 4 threads**: `marked_orbits` 31 s (search 13, rows 2, trimming and copying 15), `marked_prune` 50 s (six rounds of whole passes, 47). Replaced the same evening, see below.
- **All windows on the interactive node** (`marked-grow-here/grow`, from 19:30): the loop of unit `296` from round 35's seed, at most 7.5e9 rows (100 GB of memory), GPU steps under the common lock. Unit `296` can begin with its newest round (`AFTER`).
- **Building and pruning in one program** (`csrc/marked_build.c`, `MG.build_pruned`): 70 074 windows, 452 M rows before and 417 M after, 4 threads: 82 s with the two programs, 35 s now (search 13, rows 8, trimming 12, writing 1), every file the same byte for byte. Counts of the rows into a vertex and one remembered row out of it take the place of about 90 passes over all rows (29 sweeps over vertices).
- **Picking the nearly tight rows in one kernel** (`csrc/marked_near.cu`, `Full.pick`): 417 M rows, V100: 2.03 s with torch, 0.26 s now, of which 0.17 the transfer; same rows, same counts, same largest residual. Brute-force test with vertices left out, slack from the worst row, rows that stay in.
- **Set-up before a stretch** (`search/marked_lp.py`: `images`, `pair_class`, `number`): images of blocks by two tables instead of shifts (6 M blocks 5.1 to 0.8 s), numbers by a table instead of sorting, silent rows counted on the card, multipliers looked up from the few in the many. Same operator.
- **`302`'s round-7 table solved on** (15 000 iterations, moves 0.002, 0.001, 0.001, step weight at most 1e-5): -0.0000044 / 0.0000428, KKT 4.7e-5, largest violation 2.7e-3 (after each stretch 4.6e-3, 3.3e-3, 2.7e-3), 136 rows over 0.001. Not closed by the rule (1e-3).
- **All windows on the interactive node, round 1**: 4 802 673 737 rows of round 35 (the two old programs in one: 84 + 122 s with 4 threads), merged for 2.8e-5 of the value 0.001812 (search 124 s), split 680 422 -> 861 548 states (127 s), 6 159 866 941 rows.
- **All windows, round 1 on the interactive node (20:42)**: 861 548 states, 6 159 866 941 rows, 12 000 iterations: 0.0015636 / 0.0014462, KKT 1.2e-4, largest violation 0.19 on all rows (5 197 660 rows over 0.001): not settled, so a value of about 0.0015, not a bound. Before: 0.0018120 at 4 802 673 737 rows (with the ties).
  2 420 s for the solve (12 000 iterations about 1 060): first iteration after 337 s, where `302` took 598 s on 4.9e9 rows; a look of 14 passes 79 s.
- **End-to-end tests of the row solver on the installed kernel**: 9 passed. A solve of 200 iterations on 417 M rows: 123 s before, 89 s now.
- **All windows, round 2 on the interactive node, cut off (21:16)**: 992 816 states, 7 451 353 619 rows (5 603 077 264 after the merge). After the first stretch of 3 000 iterations 0.0012868 / 0.0011660, KKT 1.2e-4 (not settled, no look at all rows after it). Then killed: the job's limit of 107.4 GB
  (`oom_kill 1`). Cause: `F.also.sum()` on 7.45e9 marks; torch turns a bool array into 8 bytes each before it adds (400 M marks: 3.1 GB more, measured), here 60 GB on top of 62. Fixed with `np.count_nonzero` (`search/marked_rowgen.py`); the stretch is lost, the table is not.
- **Compact layout on the card (`COMPACT=1`)**: 417 M rows, 69 M of them on the card, 2 000 iterations: -0.0000072 / -0.0000037 in both layouts, 0.0233 s an iteration instead of 0.0260, peak of the solve 4.32 GB instead of 5.02 (-14 %; the "40 % more rows" I had expected is not what this table shows).
  Tests: 4 of its own, 18 + 14 of the row solver and the operator, 9 end to end with and 9 without it, all passed.
- **Overlapping transfer and kernel (`AHEAD=1`)**: 1.05e9 rows of the 7.45e9-row table: 0.431 and 0.500 s a pass with, 0.487 and 0.486 without. No gain, dropped: 12.3 GB/s is what the bus gives (30 GB registered in 1.8 s).
- **Shortlists (`csrc/marked_short.cu`, `Full.choose`, `Full.settled`)**: before a stretch h is settled and the rows are chosen, 40 to 60 passes over all rows until now. phi, u and Theta do not move meanwhile, so one pass picks the rows close to the worst one of their vertex, the sweeps go over those on the card
  (8 bytes a row: target and the fixed part), and another pass over all rows checks. 417 M rows, one choice: 5.7 s instead of 35 s, 3 passes; the trimming on the card also finds the largest slack that fits (0.99 of the card, 49.2 M rows, where the old rule ended at 43.0 M). Brute-force tests of the rows, h, counts: 5 passed.
- **Shortlists, whole solves on 417 M rows** (value 0; start 0.0002726 from the merged point; 3 x 700 iterations, 3 to 4 % of the rows on the card): old choice 261 s, -0.0001202 / -0.0003174, 521 678 rows over 0.01, worst 0.243. First version of the new one 224 s and worse: 48 M rows over 0.01, because only the rows
  with a multiplier stayed in from stretch to stretch and the last look swept 15 623 times over a violated cycle. Now a row of an earlier working set stays until its slack is 4 times (`STAYS`) what lets a new one in, and the last look sweeps 40 times at most, as before: **140 s**, -0.0001774 / -0.0003695,
  426 585 rows over 0.01, worst 0.245. 38 s of it are loading; a stretch takes 30 s instead of 70.
- **Shortlists on all windows: too small, stopped twice** (7.45e9 rows, 3.0e8 vertices). They hold 7e8 rows at most, the first and the worst row of every vertex alone are 6e8, so the slack that lets a row in fell to 0.0145 and
  2.7e7 rows came onto the card, 0.4 of what it holds (1.95e8 before). After 3 000 iterations 0.00063 (a value for too few rows, no bound), then rows violated by 2.1. A second cause: h rose piece after piece, so a violated
  cycle gained several of its steps in one sweep; with 56 pieces 6.1e8 rows were violated by 0.01 instead of 2.8e8. Now all vertices rise at once where violated cycles are left, and where a shortlist has to stop below slack
  0.04 (`WIDE`) every sweep is a pass over all rows and only the rows that count go on the card (`csrc/marked_lists.cu`, `Full.listed`), where the trimming is done. Third start: 2.23e8 rows, iterating after 359 s instead of 616 s.
- **Targets are not stored any more** (`NODST=1`; `csrc/marked_target.h`, `marked_targets.c`, `marked_lists.cu`). On 2.2e8 rows of the 7.45e9 row table and all 4.2e8 rows of the ladder's: the same as the stored ones. On the
  card a pass takes 0.24 s with targets worked out, 0.26 s with targets sent over the bus (417 M rows); on the host 1.15e8 rows a second on four cores. 1 byte a row instead of 5 in main memory and on the disk. The
  builder keeps 5 bytes for each row before trimming (1.4 times as many as after); above `LEAN_ROWS` it keeps 1 as well, byte for byte the same table, 57 s instead of 40 s on 417 M rows.
- **A merge that builds no table** (`SPARSE_MERGE=1`; `csrc/marked_quotient.c`, `search/marked_coarsen.py` `sparse`). A round merged states, built the merged table, split states, built the split table; the first of the two
  tables was only read for what a split costs and for the rows with a multiplier (6 to 9 minutes a round on 7e9 rows). Now the vertices are the images of the old ones, h the smallest above each, the rows only those with a
  multiplier, and the costs are counted on the rows of the table before the merge (`marked_defect ... count MAP`). On 417 M rows: 8 s instead of 47; the same 25 945 187 vertices and 371 405 019 rows as the merged table
  built in full, the same h and multipliers, phi to 6e-17, and the same split table (385 735 states). Small tables: vertices, blocks, h, multipliers, masses and costs against the full merge (`tests/test_marked_coarsen.py`).
- **The all-windows run stopped at its second choice of rows (22:22)**: with the rows of the earlier working set the first rows of the vertices did not fit into the shortlists (13 135 921 of a piece, room for 12 237 717), and
  the code gave up instead of going over all rows. The point after the first stretch was saved (0.0013201 / 0.0012068, KKT 1.1e-4 after 3 000 iterations; not settled). Now it goes on with passes over all rows, in the
  choice of rows and in the last look, and remembers it; if those have no room either, only the rows with a multiplier have to stay (`test_goes_on_where_the_card_is_too_small`).
- **Passes with 10 bytes of the card a vertex instead of 19** (`SLIM`, on from 1.5e8 vertices; `slim_pass` in `csrc/marked_lists.cu`): h as 32-bit numbers in units of 2^-k, what belongs to the sources only for the piece on the
  card, the lists of near rows in main memory until the potentials have left the card. Room for 1e9 vertices on 16 GB, and the lists may fill the card. The same rows, h and counts as the brute-force choice (9 tests with the
  shortlists and the wide lists).
- **All windows, 7 451 353 619 rows (992 816 states): 0.0014152 / 0.0013053, KKT 1.1e-4, not settled**, 15 000 iterations; no bound. Before: 0.0015636 / 0.0014462 at 6.16e9 rows, about 0.0018 at 4.80e9. After 3 000, 6 000,
  10 000 and 15 000 iterations: KKT 1.1e-4, **4.8e-5** (0.0013809 / 0.0013323), 7.1e-5, 1.1e-4. So the last two stretches (31 minutes) made it worse; the loop now does two of 3 000. With the slim passes the working set
  fills the card (3.9e8 to 4.1e8 rows, 0.96 to 0.99; 0.72 before), at most 14.24 GB in the iterations, 0.093 s each. A choice of rows takes 5 to 6 minutes, 38 to 59 passes. About 2.9e8 rows are violated by more than 0.01 before each
  stretch (violated cycles lift h for 5 sweeps), 2.4e6 at the end.
- **The merge without a table at this size**: 270 s for the whole step (151 to 181 of them the search for families) instead of 541.
- **Marks in 2 bits** (`marked_work.Marks`): 1.9 GB instead of 7.5 here. Same as bytes under random operations, and in the brute-force choice of rows (10 tests), solver tests 10 passed.
- **How long to solve in a round** (61 871 windows, value 0, from 52.1e6 rows, 3 rounds, 5 to 10 % of the rows on the card, then the last table solved for 2 x 4 000 iterations with all near rows on the card): 12 000 iterations a
  round end at 121.3e6 rows, -0.00019 / -0.00017, then 0.0000568 / 0.0000318 (KKT 2.5e-5, worst 5.6e-3, no row over 0.01). 3 000 a round end at 116.9e6 rows, -0.00056 / -0.00071, and the last solve did not settle in 8 000
  (0.0071 / 0.0057, KKT 1.3e-3), so whether that table is as good is open. The rounds themselves grow alike (75.2, 86.0, 116.9 against 75.2, 84.3, 121.3e6 rows). The third variant (3 x 1 000) was stopped for want of the card.
- **Slim passes against shortlists**, 417 M rows as above (3 x 700 iterations): 77 549 rows violated by more than 0.01 at the end instead of 426 585, worst 0.148 instead of 0.245, -0.0000577 / -0.0002237; 208 s instead of 140 (52 passes
  over all rows instead of 9). On 7e9 rows the shortlists have no room anyway.
- **All windows, round 3: 9 917 779 331 rows, 397.7 M vertices, 1 191 166 states** (merged to 944 654, split to 6.92e9 -> 9.92e9 rows), built in 10 minutes with the normal builder (at most 69 GB seen).
- **Unit `302`**: grew to 4 917 157 828 rows, where nothing more fits its limit; -0.0000223 / -0.0000122, KKT 1.0e-5, worst 2.2e-3 after 9 000 iterations of its last solve. Cut off by the time limit at 22:43; the next job goes on.
- **phi on the card only where the rows read it** (`COMPACT=1`; `csrc/marked_rows_compact.cu`, `place`; `marked_lp.MarkedOp(sparse=True)`). The solver kept six arrays (25 bytes) over all pairs of a state and a letter; now a 64-bit mask a
  state says at which letters its phi is read, and the arrays hold these places only. The block terms are in single precision, their coefficients in eighths in one byte, and a kernel adds them up without temporaries. Same operator
  and same values as the layout in double precision (7 tests), solver tests 10 passed, exact step 19 passed; the exact step always takes the double layout. What a working set takes besides its rows and vertices is measured after
  each stretch and used for the next (`need_of`).
- **The first solve on 9.92e9 rows failed while choosing rows** (out of memory on the card): torch's sum over a mask makes 8 bytes of every entry, 3 GB for 398 M vertices beside 8.7e8 listed rows. All such counts go by pieces now
  (`strip_fast_lp.count`), and the lists leave 7 bytes a vertex free instead of 3.2. The carried point was saved.

### 2026-12-31, 00:40: round 3 of the all-windows run; the stretch from the undisturbed h
- **All windows, 9 917 779 331 rows** (1 191 166 states): **0.0012334 / 0.0011188**, KKT 1.1e-4 after 2 x 3 000 iterations, not settled (4.7 M rows violated by more than 0.01), no bound. 407 and 390 M rows on the card, 4.1 and 3.9 %,
  peak 13.1 GB: the sparse phi freed about 1 GB, not the 2 expected. 35.5 M rows carry a multiplier (9 % of the working set).
- **Where does it reach 0?** The middle of primal and dual: 0.00168, 0.00150, 0.00136, 0.00118 at 4.80, 6.16, 7.45, 9.92e9 rows. A line through the last two is 0 at 2.6e10 rows (before: 1.8 and 1.9e10); a power has exponent -0.5 and
  never is. On 53 660 and 61 871 windows the value 0.0012 was reached at 0.67 to 0.7 of the rows that closed them, which would be 1.5e10 here, but the same reading gave 0.8, 1.0 and 1.2e10 in the rounds before, so it is no forecast.
  All four values are from solves that had not settled.
- **The stretch begins at the h that settled, not at the one that has risen at all vertices** (`HOLD`, now the default of the slim passes). h rises for 4 sweeps at every vertex to find the rows of the worst cycles; the iteration had to take
  that back. 417 M rows, 3 x 700 iterations: largest violation 0.0043 on all rows, **none above 0.01**, against 0.148 and 77 549 rows; -0.0000262 / 0.0002089 (KKT 2.4e-4) against -0.0000577 / -0.0002237 (1.7e-4).
- **A tighter layout for the iteration** (`COMPACT=1`; `csrc/marked_rows_compact.cu`, `marked_lp.MarkedOp`): a bit a row and a list for the multipliers at the restart point (`ANCHOR=0.15`: room for 15 % of the rows; with more the smallest
  are dropped and A^T m is made anew), a column as its restart point and the difference to it, blocks from three numbers (there were 5.99 entries of 9 bytes a block), the averaged point in the room of another array, two sweeps instead of one
  at a check. By count 10.7 bytes a row, 40 a vertex, about 1.9 GB besides at 9.9e9 rows, where it was 14, 48 and 3.7. Tests: same iterates as the double layout after 64 and 640 iterations, same operator and values, 10 passed; solver tests
  with the switches on 10, off 10; exact step 19 (12 and 7: the first run was cut by its time limit while a table was being built).
- **The tighter layout on 417 M rows** (3 x 700 iterations, 5.1 GB allowed): 148.4 M rows in 3.92 GB, where the layout before took 4.69 GB for 136.6 M; an iteration is a fifth faster a row; same values, largest violation 0.0044, no row above 0.01.
- **All windows, round 4: 12 948 821 196 rows, 513.0 M vertices, 1 414 217 states**, built in 18 minutes with the lean builder (beside tests). First stretch (3 000 iterations, 0.082 s each): **0.0010221 / 0.0009589, KKT 6.3e-5**. Only 389 M rows
  went on the card, 0.69 of what was allowed (10.4 GB): the list of near rows from which they are taken was too long, and its threshold fell by 0.7 at once, to 565 M rows where 970 M had room. Now it falls by what the number of rows asks for
  (`room_for_lists`). 9.3 % of the rows had a multiplier at a restart; besides rows and vertices 2.97 GB.

### 2026-12-31, 02:15: unit `304` complete; round 4 of the all-windows run settled on its near rows
- **Unit `304`: `StripRegular.W70074_density` in Lean**: density at most 1/2 for every oscillator, of any period, with windows in the set of 70 074. 2 422 blocks, no module failed, 128 core-hours (80 to 110 expected), standard axioms.
  `results/lean-marked-70074`.
- **All windows, 12 948 821 196 rows: 0.0011002 / 0.0010878**, KKT 1.2e-5 on 637 M near rows (4.9 % of the table; 666 M in the stretch before, which stopped by itself at KKT 1e-5 after 2 368 iterations). The first solve of this size that
  settles on the rows it has; 2.7 M rows outside are still violated by more than 0.01 (worst 0.146), so it is no bound, and the value of the table is at least about this.
- **The forecast gets worse.** The rounds before had not settled, and such values lie too low (the first stretch here, with 389 M rows: 0.00102 / 0.00096). From 9.92 to 12.95e9 rows the middle fell from at least 0.00118 to 0.00109, so a line
  reaches 0 not before some 4e10 rows, and as a power of the rows the exponent is about -0.4 since 4.8e9. The value must reach 0 at a finite size only if the ties suffice. So units `296` and `306` get higher limits (3e10, 4e10 rows).
- Tests with all switches on: exact step, ties, choice, targets, strips 74 passed. `marked_work_exact.py` turns `COMPACT` and `SHORT` off for itself. A working set has at most 2.1e9 rows.
- **The whole path with the new switches** (`COMPACT`, `SHORT`, `SPARSE_MERGE`; the problem of unit `305`, 53 660 windows from 18.0 M rows): 20.68 M rows 0.0000032 / 0.0000413, merged and split to **17 953 568 rows, value 0** (KKT 6.6e-6,
  worst 6.2e-4), every row in integers over 2^26, `marked_check.py` HOLDS. `runs/marked-switches-check`. So units `296`, `302`, `306` have the switches now, with at most 3e10, 5e9 and 4e10 rows.
- The independent check keeps every step in main memory: 299 GB at 2.4e10 rows, 361 GB at 3e10. With `STORE_GB` it goes through its hash table instead where that does not fit (100 GB, some five times slower, same result; test extended).

### 2026-12-31, 03:20: round 5 of the all-windows run; the integer check without stored targets; what merging costs
- **All windows, 16 356 061 201 rows, 639.2 M vertices, 1 638 647 states: 0.0009663 / 0.0009581**, KKT 9.9e-6 on 601 M near rows (3.7 % of the table; 4 472 iterations, 42 minutes); 2.9 M rows outside violated by more than 0.01, so no bound.
  Built in 15 minutes. As a power of the rows the exponent is about -0.5 over the last rounds; a line through the last two settled values reaches 0 at 4.1e10 rows, a line in the logarithm at 9e10.
- **`csrc/marked_bf.c` without `.dst`**: the target of a row is worked out from its source, its byte and the table (`csrc/marked_target.h`), so the exact step needs 1 byte a row in main memory instead of 5. On the certificate with 17 953 568
  rows the potentials are the same byte for byte with and without; test with both ways. Purpose: units `296` and `306` can grow with `NODST=1`, and tables of this node can be made exact.
- **Correction about tests**: `hpc/tools/run.sh` changes into the main checkout, so tests started from a copy with relative paths tested the main checkout. Affected tonight: the run "74 passed with all switches on" (it tested the main checkout, which
  differed only by one line of `marked_work_exact.py`), and the first tests of the merge's new log line and of `STORE_GB`; both were repeated on the installed code and pass (4 and 1 tests).
- **What other prices would free** (merge after round 5, first pass): 0.125: 6.9 % of the rows for 0.41 % of the value; 0.25: 13.6 % for 1.66 %; 0.375: 19.3 % for 3.43 %; 0.5: 23.6 % for 5.29 %; 1: 32.3 % for 11.41 %. With value ~ rows^-0.5 a price of 0.5
  is where the last merge pays for itself. Loops at 0.6 and 1.2 on 53 660 windows are running (`bench/ties_price06`, `ties_price12`; 0.25: `bench/ties_mass`).

### 2026-12-31, 03:55: the whole path without stored targets; limits of `296` and `306` at 5e10 rows
- **Growth, exact step and check with `NODST=1`** (53 660 windows, `runs/marked-nodst-check`): 0 at 17 951 380 rows, every row in integers, `marked_check.py` HOLDS (3 724 994 vertices, 35 803 761 steps, 77 sweeps).
- Units `296` and `306` now keep no targets (`NODST`, `LEAN_ROWS=1e10`), merge at price 0.6 and may grow to **5e10 rows** (estimate at that size: 117 GB to build, 174 GB to solve, 20 GB of the card for the passes over all rows). More does not go with
  32-bit vertex numbers with a sign bit (2.1e9 vertices, 5.5e10 rows). `302` has ended its growth and is settling its last table; its settings stay.
- **Open: the independent check above 2.4e10 rows.** Without room for its steps (`STORE_GB`) it goes through the hash table, and that is far slower than the factor of 5 I had assumed: about 60 s a sweep instead of 2 on this small problem (three
  threads, stopped after sweep 3). A table that closes at 4e10 rows needs about 450 GB for the kept steps, so a node with large memory, or a check in pieces.
- A `.dst` left by a build that was cut off is deleted before a build with `NODST=1` (it would have been read with the new rows). Tests of the target files: 9 passed.
- **Merging price on 53 660 windows, so far** (rows in millions, value / dual): 0.25: 13.22 0.00108 / 0.00167, 15.09 0.00067 / 0.00139; 0.6: 12.18 0.00106 / 0.00177, 13.69 0.00052 / 0.00122; 1.2: 11.50 0.00149 / 0.00183, 12.59 0.00077 / 0.00120.
  About the same value with 8 to 10 % (0.6) and some 15 % (1.2) fewer rows. The all-windows loop goes on at 0.6 after round 6.

### 2026-12-31, 04:15: the price of merging should be the rate at which the value falls
- **Merging price on 53 660 windows, complete** (from 7.7 M rows, GROW 0.2, ties): first value at 0 / settled at 0, in millions of rows: 0.25: 20.7 / (stopped there); 0.6: 18.9 / 21.7 (it grew twice more before a solve settled); **1.2: 16.7 / 17.1**.
  2.5 is ahead of 1.2 so far (10.39 M rows: 0.00314 / 0.00322; 1.2 has that at about 10.6 M). 5 is running.
- **Rule.** With value ~ rows^-x a merge that gives up the share c of the value for the share s of the rows pays if c < x s, so the best price is x. On this set x is 6 to 8 between 0.004 and 0.001, which is why every price tried so far is too low.
  On all windows x is about 0.5 now, so there the gain over 0.25 is small until the value begins to fall faster.
- **`MERGE_MOST`** (`search/marked_loop.py`): the price is x of the last two rounds, at least `MERGE` and at most `MERGE_MOST` (`DIR/values`; test `tests/test_marked_loop_price.py`). Units `296`, `306` and the loop here from round 7 on: 0.6 to 3.

### 2026-12-31, 05:03: round 6 of the all-windows run, 2.0e10 rows
- **19 988 209 668 rows, 774.5 M vertices, 1 867 578 states: 0.0008411 / 0.0008312**, KKT 9.9e-6 on 578 M near rows (2.9 % of the table; 5 944 iterations, 54 minutes, 14.3 GB in the iterations and 14.8 GB for the choice). 5.1 M rows outside violated by
  more than 0.01, so no bound. Built in 29 minutes beside three small loops. The value fell like rows^-0.70 since round 5 (0.55 the round before).
- The loop started again with the price measured (0.70). At the limit of this node (2e10 rows) it now merges and splits at the same size.
- Merging price 2.5 on 53 660 windows: 10.99 M rows 0.00202 / 0.00231, where 1.2 has about 0.0025; a gain of some 2 % in rows over 1.2.
- **The independent check as its own job where it has no room** (`search/marked_unit.py`, `checked`, `STORE_GB`; test `tests/test_marked_unit_check.py`): on all windows its steps take 267 GB at 2e10 rows, 311 at 2.4e10, 535 at 4e10. Units `296`
  (310 GB allowed) and `306` (560) end with a message if they do not fit, instead of holding a card for days on the slow path. The certificate is then complete but not independently checked, and the check goes to a node with large memory.
- Merging 2.0e10 rows took this job to 106.5 of its 107.4 GB (`marked_defect` 63 GB, `marked_coarsen.py` 37 GB, two small loops beside it about 3 GB). The small loops at prices 2.5 (11.65 M rows: 0.00096 / 0.00138) and 5 (9.54 M: 0.00502 / 0.00551)
  were stopped for that; nothing was killed. No other work beside the merge at this size.

### 2026-12-31, 06:45: a round at constant size; `302`'s last table settled here
- **Round 7 of the all-windows run, 19 917 241 768 rows, 782.8 M vertices, 1 897 893 states: 0.0008120 / 0.0008135** (KKT 1.0e-5, 4 672 iterations, 51 minutes; worst 0.16, 5.7 M rows violated by more than 0.01). Merged at the measured price 0.70:
  19.99e9 -> 14.77e9 rows (-26.1 %) for an estimated 9.7 % of the value, then split back to the size before. **3 % in value for 90 minutes: that is what merging and splitting at constant size gives here.** From about the same merged size (14.33e9 at
  price 0.25, 14.77e9 at 0.70) the two rounds came to 0.000836 and 0.000813 at 2.0e10 rows. As expected from the rule (value ~ rows^-0.7) the higher price is worth little on all windows as yet.
- So this node is at its end for all windows (card and main memory). The loop is stopped; its newest round is what `296` begins with.
- Now here: the last table of `302` (78 282 windows, 4 917 157 828 rows) from its saved point after 9 000 iterations (-0.0000223 / -0.0000122, worst 2.2e-3), with the tighter layout and no stored targets, in `runs/marked-u3-here`; then integers and check.

### 2026-12-31, 07:50: Lean at the size of `296`; rows inside the blocks
- **`296` started at 07:02** (A100 slice of 40 GB, 340 GB, gl1251), from round 7 of this node; its first round grew the table to 22 986 986 969 rows (892.5 M vertices) by 07:29.
- **Correction of my own estimate:** a Lean block does not need memory in proportion to the table. Own memory of one process 4.8 GB at 70.9 M rows (61 871 windows) and 5.2 GB at 417 M (70 074); mapped files 7.3 and 10.8 GB, of which 6.0 GB are Mathlib. The files
  are shared by the processes of a node. What does grow is the shared part, 8 bytes a row, some 300 GB at 4e10 rows, more than a node of `standard` has; and a target has only 28 bits (2.7e8 vertices).
- **Rows of one state and one letter as lists** (idea I.3), measured before building: consecutive sources lead to consecutive targets or to one for 2.1 rows on average (states ordered by the newest letter first; 1.5 as they are); lists of one state and one letter have 28 to 33 rows,
  different targets in them 4.1 to 4.5 rows each; the lists of partners of the states are nearly all different (1.3 to 1.4 times fewer than runs). So the entries of the states would have to be gathered row by row; estimated 10 times faster at best for a new format and a
  long proof. **Not built.**
- **`GolDensity/StripTiesRows.lean`**: `MNum.RowsOK` asks only that targets exist; `exists_tables` puts them into tables, so all theorems on numbered certificates stay as they are. `MPack.wVert`: the vertex test with its rows as one number. `oscillator_density_of_pack_rows`,
  `longtime_of_pack_rows`; axioms propext, Classical.choice, Quot.sound; 28 s.
- **Kernel times.** The first version was 1.7 times slower than the old test. Cause: `P.V j` with `j` a term costs 4 ms, with `j` a literal 0.2 ms (128 vertices, 482 letters: 2 004 against 103 ms; the old format 186). After forcing letter and target 642 to 656 ms against 767 to 841 (old);
  after forcing letters of the windows, entries, records and constants too 407. A block of 1 024 vertices with 7 799 letters: 5.65 s against 10.5. 128 vertices with 26 letters each: 2 168 ms against 2 876; there the loop takes 155, the targets 479, the entries 193, record Q 75.
- **Correction (07:58): the times above compare with the wrong tables.** The compiled `StripW61871` that I timed against dates from before `seqN` (2026-12-30), which the certificates since `W70074` have. With tables that evaluate their index first: old test 1 714 ms, new test 1 560 ms
  (128 vertices, 3 324 letters), and the version with everything forced 1 687 to 1 692, so no better; it is taken out again. The new format is about 10 % faster, not 1.9 times. What it is for, memory and the range of the targets, stands.
- **The last table of `302` here:** 38 000 iterations, 0.0000015 / 0.0000153, KKT 1.4e-5, worst row 1.16e-3 (limit 1e-3), 40 of 4 917 157 828 rows violated by more than 1e-3. Just not settled; goes on from there.
- **Exporter for rows inside the blocks** (`ROWS=1` in `search/marked_lean_export.py`; `csrc/marked_lean.c` writes the blocks from the vertices and the table, `marked_lean WORK rows NAME OUTDIR FIRST LAST VBLOCK PER`, and checks every row against the potentials on the way). No row is
  kept on the disk or in memory, so the jobs that check a range of blocks can write it themselves (`VLATER=1`). 53 660 windows: 19 data modules in place of 32, records of a vertex 96 bits in place of 152. The C program's modules are byte for byte those of a first version in Python;
  test `tests/test_marked_lean_rows.py`. The old format gives the same data modules as on 2026-12-30.
- **Jobs write their own blocks (08:07):** `lean-blocks` units know `make` (prefix, command) from the manifest: a source that is not in the repository is written into the job's folder before its block is checked and deleted after it; the last module is then compiled by `lean` itself, since `lake`
  would ask for the sources. Two new tests with a stand-in for `lake`; all 24 tests of the units pass. Not tried yet with the real `lake` on a cluster job.
- **First vertices first (08:10):** the table of the first vertices (`vfst`) has 28 bits a number, `296`'s table 8.9e8 vertices. From 2^28 vertices on (or `FRONT=1`) `csrc/marked_lean.c` numbers these vertices first (at most 2^18 * 64 = 1.7e7), `NAME.vnf` says how many. 53 660 windows with `FRONT=1`: 1 724 416 of
  3 576 507 vertices are first ones; same vertices, potentials and rows as the finished export (29 371 vertices of four modules compared row by row). Without it nothing changes, byte for byte. Test added.

### 2026-12-31, 08:25: the independent check folded by the flip; a bound from this node's last table

- **Memory of the independent check.** `csrc/marked_check.c` kept a strip and the same strip upside down as two vertices: 267 GB for the 1.99e10 rows of round 7, 643 GB at 5e10. Both row pairs are read with the outer row first, so upside down the two states of a vertex change places; the steps of (q, k)
  are those of (k, q) with every block upside down, and with the same weights if these are invariant. `FOLD=1`: `search/marked_check.py` first tests this for every one of the 2^27 weights of blocks and all ties, number by number (`same_upside_down`), then the C program keeps one vertex for both.
  **134 GB for 1.99e10 rows (a standard node), 150 at 2.3e10, 294 at 4.5e10, 321 at 5e10.** `search/marked_unit.py` takes the whole graph where it fits into `STORE_GB` and the folded one where only that fits, so unit `296` can check its own last table up to about 4.8e10 rows.
- 53 660 windows, both ways: the same blocks go in every one of the eight rounds; 2 480 608 vertices and 26 381 852 steps against 1 242 129 and 13 236 547; both HOLD (74 s and 39 s). Random weights that are the same upside down, with and without ties: the same least eta is accepted, the lost blocks are
  the same byte for byte, with the steps kept or not. One weight changed: refused. Round 35's certificate on all windows: its weights are the same upside down.
- **`302`'s last table here:** 46 776 iterations in all, -0.0000029 / -0.0000002, KKT 2.8e-6; 109 of 4 917 157 828 rows violated by more than 1e-3, the worst by 2.15e-3. Not closed by the rule of the loop, which asks for 1e-3; the exact stage began at 08:19 all the same (its value is below `ETA_STOP`), and
  only integers count there.
- **Round 7 of this node as a bound** (`runs/marked-bound-g7`, `session-scripts/g7bound.sh`, waits for the card): a point that satisfies every row at an eta 8 to 20 % above the value 0.00081, then integers. The check is unit `308` (standard, 178 GB), to be submitted when `x.exact.npz` exists.

### 2026-12-31, 09:45: the fifth note; a check in one pass; does longer memory help?

- **[CP]** (`paper/allperiod_05_code_potentials_roadmap`) is evaluated in section 4g of the roadmap: N.1 built, N.6 begun with a census, N.4 in reserve, N.9 adopted as the order of things, N.2, N.3, N.5, N.7 later, N.8 not run.
- **N.1, `CLOSED=1` and `LISTED=PRE`** in `search/marked_check.py` (`csrc/marked_check.c`). A certificate that `search/marked_lean_close.py` has closed gives every block weights, so every step that the table and the windows allow has its inequality and nothing about infinite paths is needed.
  `CLOSED=1` searches for the potentials without keeping a step; `LIST=PRE` writes vertices and potentials; `LISTED=PRE` (`PART_OF='i n'`) reads them from the file and looks at every step once.
  | windows | vertices, steps | search | one pass |
  |---|---|---|---|
  | 53 660 | 3 637 841, 37 799 538 | 62 sweeps, 43 s with a start | 2 s |
  | 53 660, not folded | 7 257 972, 75 341 979 | 62 sweeps, 81 s | - |
  | 70 074 | 35 913 311, 584 241 140 | 83 sweeps, 980 s without a start, 2.3 GB | **34 s, 2.1 GB** |
  (two threads on a busy node). Refused on random weights: one potential less by one, a vertex missing, a list out of order, the weights of a smaller eta. The kept steps of the old check are 58 930 378 vertices and 833 922 220 steps on 70 074 windows, 617 s.
- **The blocks that go**, which the weights of `marked_lean_close.py` need, came from the check with its steps kept (290 GB at 4.4e10 rows). `csrc/marked_build.c` now writes them while it prunes (`GRAPH.gone`). 53 660 windows: the same 1 317 564 blocks as the independent check, round by round
  (1 112 785, 169 487, 30 824, 3 228, 812, 208, 220). The vertices and steps before pruning are those of the closed check exactly.
  The whole way on 53 660 windows, from the pruning's list: the same weights as in the finished Lean certificate, 63 sweeps with the exact stage's start, HOLDS (61 s in all).
- **Last stage** (`checked` in `search/marked_unit.py`): where the check with its steps does not fit into `STORE_GB`, the one without them (34 GB for 1e9 vertices), then the folded one with steps. Units `296`, `302` and `306` use it for every graph that is built from now on. If the weights of the lost
  blocks (`M`) give no potentials within 1 000 sweeps, that says nothing about the certificate and the old way is tried. Not tried yet with eta > 0 on a large graph: the bound from round 7 will be the first, and its check then fits on this node, so unit `308` may not be needed.
- Tests: fold 2, closed 2, store 1, unit 1, closing 2, targets 6 (3 need the card), split 8 and coarsen passed.
- **N.6, census** (scripts of one day, not kept in the repository): the multipliers of a solved table as a Markov chain, every vertex as an upper and a lower node, exact, no sampling; its masses agree with `csrc/marked_defect.c` to 2e-8.
  Two classes a state that may depend on the last m letters separate, against m = 1: 2.45 (m = 2), 4.04 (m = 3) on 12.9 M rows of 53 660 windows. Most of that is known from earlier letters; what is new: 1.75 and 2.19, and 1.55 (m = 2) on 54.1 M rows of 61 871 windows (value 0.0008 / 0.0017).
  The gain of a split (what two classes show beyond the state unsplit), judged by the next two letters: the classes of the present rule 0.01762, the best 0.02187 (1.24 times), 0.00257 of it at 937 states where the present classes show under a tenth; on 61 871 windows 0.05693, 0.06457 (1.13 times), 0.00171.
  The best 1 000 states by two letters gain 0.0207 against 0.0145 of the 1 000 that one letter picks (0.0349 against 0.0242). So: no blind spot worth a network, but a better order of the splits. `AHEAD=2` (classes and order by two letters; states whose use shows a letter later are not merged in the next
  round) runs from the start of `bench/ties_price12`; that loop is at 0 with 17.1 M rows, and 15 % less would be adopted.
- **A slip:** while the copy for this test was made, a folder of last night still had links into the checkout, and for about a minute (09:35 to 09:36) `csrc/marked_defect.c` and `bin/marked_defect` were the version with an extra output. No job was in that step; both are back, the program byte for byte.
- `302`'s last table, exact stage: after 48 000 iterations of phase 2, 534 376 rows are tight and 6 616 undecided (76 808 at 32 000). It goes on.

### 2026-12-31, 09:55: the forecast for all windows, again

- Values (middle of primal and dual) against rows: 0.00118 at 9.92e9, 0.00109 at 1.295e10, 0.00096 at 1.636e10, 0.00084 and 0.00081 at 1.99e10, 0.00078 at 2.30e10 (unit `296`), 0.00072 at 2.47e10 (its second stretch, KKT 9.5e-6 on the near rows, not finished).
- Zero of a straight line in the rows / in their logarithm, last four, five, six values: 6.2 / 13.6, 5.2 / 9.3, 4.7 / 8.8 e10. As a power: -0.55, -0.65, -0.63; that never reaches 0.
- The same two lines where the end is known, from the first two or three rounds (values 0.0018 to 0.0003): 53 660 windows 14.7 to 15.0 M, closed at 16.7; 61 871 windows without ties 92 to 107 M, closed at 160. So they come out too low.
- The forecast of this morning, 3.2 to 4.4e10, is withdrawn: **5 to 15e10 rows**. The limit of units `296` and `306` is 5e10.
- **Round 7's lost blocks:** its graph built again on this node (1 175 s, 23.4e9 rows before pruning, 823 M vertices), the same vertices, degrees and size; `g7.gone` has 381 364 and 137 590 blocks, as many as on round 35's table and on unit `296`'s last one. So the bound from round 7 can be checked here without steps (28 GB).
- Unit `296`, round 2 settled: **24 663 613 877 rows, 0.000726**.
- `302`'s last table, exact stage: 80 000 iterations, 538 132 rows tight, 527 undecided, |T residual| 2.2e-6; 3 800 iterations later the constraints hold to 1.7e-8. On 70 074 windows it settled soon after that point.

### 2026-12-31, 11:05: an exact stage that can be cut off; the exact stage of the 78 282 windows

- **A defect in the last stage.** `finish` in `search/marked_unit.py` began the exact stage again with a new part and deleted the saved point of the second phase (`x.sub.phase2.npz`). On the 4.9e9 rows of 78 282 windows this phase has taken three hours of the V100 so far, and a job of units `296`, `302`, `306`
  is at most 4 to 24 hours long: such a stage could have begun again in every job and never ended. Now `x.part.made` names the point and the settings that a part was made from, and a job that finds them goes on where the last one stopped; so does a second and third part. `tests/test_marked_unit_resume.py`
  cuts it off at four places.
- **78 282 windows, exact stage so far:** round 0 of the second phase came out clean after 96 000 iterations (538 132 rows tight, none undecided, |T residual| 3.6e-10), but among all rows of the part some are violated by up to 0.029; 389 826 rows joined, and round 1 is at 128 947 undecided rows after 16 000 iterations.
  It is stopped at a saved point, so that the test of the two-letter rule and the bound from round 7 get the card, and goes on after them.

### 2026-12-31, 11:15: can far vertices share a potential? (G.2, J.2)

- Question: the table is the bottleneck; can vertices that lie far from every tight cycle be stored in coarse cells? Measured on the exact certificates at value 0 (scripts of one day, not kept in the repository). Width of a vertex: least slack of a path from the core (vertices on endless tight paths both
  ways) to it, plus from it to the core; in units of the value.
- Core: 10 451 of 1 242 129 vertices (53 660 windows), 18 706 of 5 475 997 (61 871), 26 983 on 70 074 windows. Rows out of vertices of width at most 0.1: 0.253, 0.309, 0.319 of all; at most 0.3: 0.450, 0.553, 0.615. The share of the near ones does not fall as the tables grow.
- Lower count for cells of the last three letters of both pairs (near vertices keep their rows, a cell has at least the rows of its largest member): width 0.1: 0.525 and 0.467 of the rows; width 0.3: 0.619 and 0.634 (53 660 and 61 871 windows; not counted on 70 074).
- Do such cells have a potential, with phi, f, Theta as they are? Seven settings on 53 660 windows (whole cells beyond width 1, 0.5, 0.3; steps of 0.1, 0.03, 0.01 in the middle potential): none settled within 250 sweeps. That is no proof that there is none, and phi was not solved anew.
- Groups that hold by construction (a margin of kappa times the width on every row, equal values where the intervals of a cell meet): kappa 0.03 leaves 0.827 of the rows on 53 660 windows and 0.778 on 61 871; kappa 0.1 and more has no potential within 600 sweeps.
- Decision: the gate was a fifth of the rows (G.2) or half (J.2). Neither is in sight, so neither is built.
- **The two-letter loop** ended at 11:10 at its first solve: in the copy the sources were newer than the libraries built from them (copied dates), and the loader refuses that. The dates are those of the originals again, contents compared first; it runs since 11:11.

### 2026-12-31, 11:25: two letters ahead do not pay (N.6); the check without steps with a value above 0; its size rules

- **Splits judged by the next two letters** (`AHEAD=2`, a copy outside the repository), 53 660 windows, same start, price 1.2, 8 000 iterations a round. Rows and primal / dual value: 9 221 746 0.0059936 / 0.0061714; 9 787 517 0.0048415 / 0.0054142; 10 356 002 0.0038906 / 0.0042098;
  10 961 998 0.0022083 / 0.0025485; 11 922 659 0.0011826 / 0.0015825; 13 165 628 0.0001761 / 0.0005702; 15 000 606 -0.0001491 / 0.0000574; 17 421 683 0.0000001 / -0.0000196 (KKT 1.5e-4); 18 003 330 -0.0000002 / 0.0000017 (KKT 7.2e-06), closed. Rows of the present rule (`bench/ties_price12`) at the same middle value, by interpolation:
  0.998, 1.006, 1.010, 0.993, 0.998, 0.932 times; the next two are below what these solves resolve. The gate was 0 with at most 14.5 M rows; the present rule has 0 at 17.1 M. Not adopted. The states that are split for what shows a letter later were 604 to 817 of some 6 000 a round.
- **The check without steps (`CLOSED=1`) had not been tried with eta > 0.** Now on the certificate `A4` of all 94 592 windows (no ties, 288 006 158 rows, eta = 513699/2^26): its graph built again (the same vertices and degrees), the list of 381 364 + 137 590 blocks from the pruning, then `checked` of
  `search/marked_unit.py` as a job would call it: 12 384 565 vertices, 339 343 990 steps, every allowed one, 23 sweeps, 94 s for the search, 2.8 GB, HOLDS with the same eta. The bound from round 7 goes the same way.
- **Size rules of the checks were too small.** Against vertices and rows of the pruned graph the checks on all windows visited 1.33, 1.17, 1.11, 1.083, 1.073, 1.068, 1.052 times the vertices (9.3 M to 783 M) and 1.175 to 1.18 times the steps; `check_needs` had 1.05 for both, so its memory was some 9 % too low at 2e10 rows and its hash
  table could be too small below 1e8 vertices. Corrected (`allowed`), with a test against the seven checks. With 340 GB: folded with steps up to about 4.7e10 rows, without steps 55 GB at 5e10.

### 2026-12-31, 11:32: the bound from round 7 was killed for memory; a marker that was not recognised

- **The bound from round 7 ended at 11:27, about four minutes after its start, without a result:** the job reached its 107.4 GB. The table has 1.99e10 rows (about 37 GB for the graph alone, then the nearly tight rows and the point), and three Lean compiles of some 5 GB each ran beside it. My planning mistake. It is started
  again when the processes of the job hold less than 5 GB (`session-scripts/queue2.sh`). No Lean block was lost.
- **The exact stage of the 78 282 windows then did not go on from its saved point but began to choose a new part**, after which it would have deleted `x.sub.phase2.npz`, some three hours of the V100. Stopped before that (11:28); the file and the part are unchanged. Cause: the marker `x.part.made`, written by hand this morning,
  had the path as seen outside the container (`/gpfs/...`), the program compares with the one inside (`/scratch/...`). Now the marker is the file's name, size and time (`made_from` in `search/marked_unit.py`), and a saved second phase is set aside (`.old`), never deleted. The test goes on through a second path to the same folder.
- 11:30: it goes on in the second phase.

### 2026-12-31, 11:43: unit 296 had stopped growing; its price, and the limits of 296 and 302

- **Unit `296` stands still.** Rows after each round 22 986 986 969, 24 663 613 877, 23 801 005 942 (round 3, being solved). A split adds 43 %, and merging took 19.5, 25.2 and 32.8 % of the rows, with prices 0.6, 0.6 and 1.08. Up to round 6 of this node the price was 0.25, merging took 7 to 12 % and the
  table grew by 21 to 33 % a round. The cause is `MERGE_MOST` of last night (price = the exponent x of value ~ rows^-x, at least 0.6), with x measured between two tables of nearly the same size (7 % more rows). At this size the limit of 5e10 would never have been reached.
- What the high price bought: 0.000726 at 24.66e9 rows, where the last three rounds with 0.25 (x = 0.49) give 0.000755; the same value at 26.7e9 rows. So 8 % of the rows for a loop that no longer grows. Merging hard pays where the value falls steeply (53 660 windows: x about 6 near 0, 17.1 M rows instead of 20.7), not here.
- **The rule now** (`price` in `search/marked_loop.py`): x between the last round and the latest one with at least 15 % fewer rows, and it is used only from 1.5 on; else `MERGE`. Units `296` and `306`: `MERGE=0.25`, `MERGE_MOST=3`. The jobs read the unit when they start, so nothing has to be submitted again.
- **Memory of unit `296`:** 168 GB at most (Slurm) with 24.66e9 rows, 6.8 bytes a row. 340 GB are 5.0e10 rows, with nothing to spare: `MAXROWS` is 4.5e10 now (306 GB). Three rounds of growth from 23.8e9 rows: 29.9, 37.7, 45e9; by x = 0.49 the value there would be about 0.00054 (a forecast).
- **Unit `302`** could not grow either (`MAXROWS` 5e9, its table 4.92e9), and its next job would have repeated the exact stage of this node from a point that is less settled. This node solved 1.99e10 rows on the same card in 107 GB, the unit has 170 GB: `MAXROWS` 1e10, with `NODST`, `SPARSE_MERGE`, `LEAN_ROWS=2e9`,
  `LOG2CAP=30`, `CHECK_LOG2CAP=31`. When it grows it deletes older rounds, so the table that the exact stage here reads is held by hard links now.
- The 31-bit numbers of the vertices on the card end near 5.5e10 rows; the C programs have 32 bits (1.1e11 rows). Beyond that (unit `306`, or an H200) the numbers have to be widened; not needed for `296`.
- **What the growth will tell.** The last nine tables of all windows (4.80 to 24.66e9 rows), middle values, least squares: value = a - b log(rows) gives 0 at 8.0, 10.4, 9.0e10 rows (last nine, seven, five tables) and 0.00035 to 0.00043 at 4.5e10; value ~ rows^-x gives x = 0.52, 0.51, 0.62, never 0, and 0.00051 to 0.00055 at 4.5e10.
  Both fit about equally well (errors of 1e-5 to 6e-5). The sets that closed fell much faster before the end (53 660 windows: x about 6 from 0.006 on). So the tables at 3 to 4.5e10 rows decide whether 1e11 rows are worth planning for: below about 0.00045 at 4.5e10 speaks for the logarithm.

### 2026-12-31, 12:45: the Lean exporter no longer holds the vertices (L.7)

- Its Python part kept key, potential and three derived arrays: about 56 bytes a vertex, some 110 GB at 2e9 vertices, after a C program that needs about 85 GB there (hash 34, numbers 17, vertices and potentials 32, marks 2; computed from the arrays, not run). `Vertices` in `search/marked_lean_export.py` reads the two files piece by piece.
- Checked on the certificate of 53 660 windows: all modules the same as before, in the format with rows in the blocks (19 shards and the main and last modules; the blocks are written by the C program) and in the old format (1 575 files); the manifest differs in the folder's name only. Peak of the Python part 3.52 to 3.38 GB there, nearly all of it window tables
  that do not grow. With 2e7 made-up vertices: 0.12 GB besides the mapped files, 17 s. `tests/test_marked_lean_vertices.py`.

### 2026-12-31, 12:50: help from outside the table: rare windows, and 5 × 5 blocks

Question: if the value of all windows follows the power law (11:43), what besides rows could bring it to 0? Two ideas, measured with the multipliers of unit `296`'s second round (2.47e10 rows, value 0.000726) and of an older table (1.48e9 rows, 0.00297). No GPU was used.

- **Rare windows.** W is a closed set, every window outside it is "rare". A certificate with a price c for each rare window proves: excess ≤ c × frequency of rare windows. By convexity c is at least value / frequency of rare windows in the solution:

  | table | rare = outside 53 660 | outside 61 871 | outside 70 074 | outside 78 282 |
  |---|---|---|---|---|
  | 2.47e10 rows: frequency; c at least | 0.0334; 0.022 | 0.0275; 0.026 | 0.0203; 0.036 | 0.0121; 0.060 |
  | 1.48e9 rows: frequency; c at least | 0.0361; 0.082 | 0.0300; 0.099 | 0.0222; 0.134 | 0.0137; 0.217 |

  These are lower bounds; the c that is really needed was not computed.
- **What real patterns pay.** Every configuration on the cyclic tori Z_N (lower neighbour i + b, 2 ≤ b ≤ N/2), N = 8 to 28, that comes back within 60 generations and is at most 4 cells below density 1/2 for each generation: 266 537 cycles, 5 698 of density 1/2, none above. 126 windows occur at density 1/2; 26, 22, 16, 16 of them lie outside
  the four sets, so they must not have a price. With them in the base sets (53 686 and 78 298 windows), and N up to 27: the least that a cycle pays for each rare window is 0.158 and 0.25. Larger tori can only lower these two numbers.
- **Why it stops all the same.** The argument that would complete the certificate is "every configuration pays at least c for each rare window". That is the conjecture and more, for all configurations, so the certificate with strips would not be needed. If the argument is allowed an error that the strips pay for, it is a sum of two certificates, which kept 1 to 2 % of the gain of one joint table (4c). I had queued solves for the c
  that is needed and took them out again: the answer would not have changed this, and they could have taken memory from the bound of round 7.
- **5 × 5 blocks.** Would it help to ask that the window frequencies come from a law of x on 5 × 5 blocks (3.4e7 of them, 11 741 classes of windows) which is the same on its upper and lower four rows and on its left and right four columns? Proportional fitting, rows and columns by turns: after 50, 100, 200, 325 rounds the windows are off by 0.0036, 0.0010, 0.00018, 0.000044 (sum of absolute differences) and the four rows or columns by 0.0055, 0.0015, 0.00028, 0.00007, still falling.
  So such a law exists up to 0.00004, a sixteenth of the value, and the condition does not help.
  An earlier run enforced the rows only (off by 0.00005 after 350 rounds); its comment that symmetry gives the columns was wrong, hence the second run. A first attempt with a primal-dual method had a sign error and diverged.
- What this does not say: only the frequencies of single windows (x, F(x)) were tested, symmetrised, not the joint law with the third generation or with the marks. Conditions on those are stronger and were not tried.

### 2026-12-31, 12:50: Lean blocks a third smaller

- A block with rows inside (L.7) took 200 bytes a vertex as `.olean` on average (437 blocks, 0.71 GB, 3.58e6 vertices), and the rows of block 10 are 16 bytes a vertex: the rest are the terms of the list, `OfNat.ofNat ℕ n _` for every number. `csrc/marked_lean.c` writes raw literals now (`nat_lit 0x...`): 2 198 408 to 1 411 976 bytes for block 10, compiled side by side in 48 and 45 s,
  and 618 056 to 510 976 for the last block. The text is the same but for `nat_lit` (blocks 10, 11, 436). The blocks of the test that is running keep the old form.
- The chain of the last module, with axioms in place of blocks: 4 000 steps cost nothing measurable, 8 000 steps 7 s more than the axioms alone (29 against 22 s).

### 2026-12-31, 13:40: the new Lean form passes a complete test; unit 296 grows again

- **L.7:** all 1 103 blocks of `Row1` (53 660 windows, rows inside the blocks) and the last module compile; `Row1_density` depends on `propext`, `Classical.choice`, `Quot.sound` only. 15.7 core-hours, three at a time beside the exact stage. `results/lean-marked-nd90-rows`. The theorem itself was known.
- The last module: 412 MB of its own, 6.8 GB of mapped files touched, 13.2 GB of address space, 24 s. The same without the blocks (`StripRow1`): 404 MB, 6.6 GB, 12.5 GB; `StripTiesRows` alone: 381 MB, 6.2 GB, 12.0 GB. So a block costs some 7 kB of memory and 0.6 MB of address space there.
- **Unit `296`:** round 3 (2.380e10 rows) settled on its near rows at 0.000747 / 0.000737 (KKT 9.9e-6; no bound), above round 2 (0.000731 / 0.000721 with 2.466e10 rows), as expected for a smaller table. **Round 4 has 29 226 826 495 rows** (1.130e9 vertices), 23 % more, after the change of the merge price (11:43); it is being solved since 13:30.
- The exact stage of 78 282 windows is in the second round of its second phase (22 654 072 rows, 16 731 added after round 0), 32 000 iterations: 538 489 rows tight, 755 undecided, KKT 23.

### 2026-12-31, 14:15: the sixth note; most of what the merge charges is a constant

- [PR] (`paper/allperiod_06_perioid_reductions_roadmap`) is evaluated in ROADMAP 4i. Its target E asks to move a(k) between h and φ before states are compared: h({k, q}) - a(k) - a(q), φ(k, g) + a(step(k, g)) - a(k), a odd under the flip, changes no row.
- **Measured** with the functions of the merge (one pass, letters weighted by mass), rows freed and cost in parts of the value, at the price 0.25 with `MOST=0.1`: 53 660 windows, 1.80e7 rows, value 0.00016 / 0.00041: 5.8 % for 0.6 % now, 14.8 % for 0.9 % without constants. All windows, 1.48e9 rows, 0.00297: 22.1 % for 2.0 %, 33.6 % for 1.8 %.
  All families merged would cost 2.26e-3 against 2.96e-4, and 1.34e-3 against 2.30e-4.
- **Built** in a copy: `OFFSETS=1` in `search/marked_coarsen.py`. The constants come from a two-way fit (start: all letters alike, exact if constants are all there is; then weighted by mass), h of the point moves along. Test: a point of the merged table spread over the old one with random constants is found again, all possible merges are made, every row keeps its residual to 2e-15, silent steps included.
  Two mistakes on the way, both found by that test: members with mass on different letters only (constant undetermined by the masses), and families that cost nothing either way (constant not taken out).
- **The charge is not the loss.** It counts rows by the mass they have now; after a merge other rows can carry it. Loop on 53 660 windows with the new merge, price 0.25: rounds 1 to 6: 9.13, 9.48, 9.64, about 9.8, 10.00, 10.24 M rows, 0.0063, 0.0061, 0.0059, -, 0.0049, 0.0047. The old merge: 9.31, 9.94, 10.59 M rows, 0.0059, 0.0047, 0.0040.
  At the price 1.2 it stood at 0.0060 to 0.0062 from 9.4 to 9.7 M rows and was stopped. Round 8's table merged to 1.632e7 rows (old) and 1.621e7 (new), 16 000 iterations: 0.00050 / -0.00020 and 0.00071 / -0.00027, neither settled.
- Running: the loop with the new merge until it closes (gate: 17.1 M rows), and two loops with at most 1.15e7 rows, old and new merge.
- **A slip:** at 13:56 I paused (SIGSTOP) the script that would have started the bound after the exact stage; the harness took that for its end and stopped the exact stage of the 78 282 windows with it, at KKT 2.5e-3. Its second phase was saved at 13:53 and goes on after the loops (`queue3.sh`).

### 2026-12-31, 14:40: merging without the constants is worse for growth; unit 296 at 0.0006

- **Loop on 53 660 windows, `OFFSETS=1`, price 0.25, 18 rounds** (rows in M: value / dual): 9.13: 0.0063 / 0.0064, 9.78: 0.0053 / 0.0054, 10.45: 0.0046 / 0.0046, 11.19: 0.0038 / 0.0040, 11.75: 0.0030 / 0.0033, 12.48: 0.0025 / 0.0028. The present merge: 9.31: 0.0059 / 0.0061, 9.94: 0.0047 / 0.0053, 10.59: 0.0040 / 0.0040, 11.60: 0.0022 / 0.0024, 13.22: 0.0011 / 0.0017. Stopped there.
- **At most 1.15e7 rows, 12 rounds:** present merge 0.0023 / 0.0024 at 11.38 M (round 4) and 0.0013 / 0.0018 at 11.27 M (round 5), then the merge freed 1 % and the loop ended for want of room; the new one ends at 0.0040 / 0.0041 with 10.81 M.
- So R.1 is not adopted for growth. It is in the main checkout, off; with it off the merge writes the same 15 files as before (round 8's table).
- Worth noting for unit `296`: **a round at the same number of rows still lowered the value** (0.0023 to 0.0013 / 0.0018, not settled), and the loop then ended only because the price was too low to make room.
- **Unit `296`, round 4 (2.923e10 rows), not finished:** near rows 0.000615 / 0.000605 (KKT 9.3e-6) after the third choice of rows, largest violation on all rows 0.029 before it. The two laws of 11:43 give about 0.00063 (logarithm, 0 at 9e10) and 0.00066 (power 0.52) there.
- The exact stage of the 78 282 windows goes on since 14:34 from its second phase of 13:53.

### 2026-12-31, 14:50: unit 302 did not grow; a finished growth run can be reopened

- **Correction.** At 11:55 the limit of unit `302` was raised from 5e9 to 1e10 rows so that its next job would grow. It did not: `u3/last` = 10 says that the growth is over, and `spent` stands at 19.34 of 20 hours. The job that started at 14:13 solves round 10's table (4.917e9 rows) on, the same table whose exact stage runs on the interactive node.
  It is not useless: a second point for an exact stage. After 18 000 iterations 0.0000027 / 0.0000023, largest violation on all rows 1.8e-3 (2.2e-3 after 9 000, 2.1e-3 after 13 000); 1e-3 is asked for.
- `search/marked_grow.py`: a file `OUT/more`, made by hand, reopens a run that had ended: the files of its end go to `OUT/ended<r>/`, nothing is deleted, the hours count anew. Not if the last table has reached 0. Tested. To be used if the exact stage of the 78 282 windows fails; `302` has no further job in the queue, so it would have to be submitted again.
- Unit `296` has neither problem: no `last`, 4.0 of 30 hours at the start of round 4.

### 2026-12-31, 16:50: the 78 282 windows are solved exactly on a part, but one cycle outside it is violated; unit 296 near 0.0005

- **No certificate yet.** The exact stage solved its part (48 079 354 rows, slack below 0.0179) in whole numbers with eta = 0 (538 987 tight rows, D = 201 326 592, 16:10). On all 4 917 157 828 rows the point does not settle: a potential moves by up to 2.16e-2 (7.6e-3 on 70 074 windows, where it settled), still rises by 8.9e-4 after 200 sweeps in floating point and by a steady 1.3e-4 a sweep in whole numbers. That is a cycle of positive gain through rows the part does not have.
- I ended the check in whole numbers by hand at 16:31: at that rate it would have needed some 7 500 sweeps to notice. The program then wrote the next part itself (the violated rows join, the old ones stay); its second phase runs since 16:43.
- `search/marked_work_exact.py`: the check of all rows now gives up when a potential has risen by 0.01 (`RISE`), not by 1. A larger rise than that cannot be repaired by settling, so nothing true is lost: the outcome "next part" only comes earlier.
- **Unit `296`:** round 4 settled at 0.000610 (0.0006145 / 0.0006052, KKT 9.3e-6, worst violation on all rows 1.0e-2) with 29 226 826 495 rows, below both laws of 11:43 (0.00063 and 0.00066). Round 5 has **37 223 214 622 rows** (1 415 323 427 vertices, 2 812 613 states) and reads 0.0005013 / 0.0004918 on its near rows, not finished. No bound: a solve on near rows lies below the value.
- **Lean at that size:** unit `304` took 128 core-hours for 474 million rows, 0.97 ms a row. A table of 5e10 to 7e10 rows would take 13 000 to 19 000 core-hours, one of 4.9e9 some 1 300. A faster test is being measured (I.3).

### 2026-12-31, 17:30: many rows at once in Lean: proved, and faster on real blocks

- **Counts** (`blk.c`, `tile.c`, kept in `runs/session-scripts/lean-blocks`): sources grouped by the last three letters and kinds of both states, cut into tiles. Rows a (block, letter) / rows a (block, letter, target): 53 660 windows 1.4 / 1.3, 61 871 2.6 / 2.0, 70 074 7.8 / 4.1 (5 % sample), 78 282 (4.9e9 rows) 19 / 10 (0.4 and 1.2 % samples).
- **Theorems** (standard axioms, all three modules compile in about 30 s): `StripLanes` (sums, differences, masks, columns and rows of numbers of 64-bit lanes), `StripBlocks` (`blk_ok`: the test of a block gives what `RowsOK` asks of each of its sources, but for the order), `StripRepeat` (`exists_sorted`: a pair may be stored repeatedly and in any order; `oscillator_density_of_blocks`, `longtime_of_blocks`).
- **Kernel, three real blocks of the 53 660-window certificate**, one core, less the 0.1 s that any file takes: 6 160 rows in 505 ms, 775 in 56, 896 in 56; the old test 1 600 rows in 492, 775 in 214, 896 in 298. So 82, 73, 62 against 307, 276, 333 µs a row, at only 2.6 to 3.6 rows a target. The gate was a factor of 4 on such a piece: 3.7, 3.8 and 5.4. Passed in substance, since the large tables have 10 rows a target.
- The first form fetched every target by itself (101, 142 and 98 µs a row): a record costs 340 µs from the tree, a state 240, the vector work for a target 70 to 130 (32 to 1 024 lanes). So the records now come in chunks, once a block, and the eight records of the next windows too.
- Not done: the exporter. The blocks were cut by a script that takes targets from the old certificate; no whole certificate has been checked in this form.
- **Runs:** second part of the 78 282 windows in phase 2 (KKT not settled); `296` round 5: 0.0004992 / 0.0004898 on near rows (KKT 9.4e-6), not finished.

### 2026-12-31, 18:40: the exporter for the fast Lean check; numbers from binary files

- **`BLOCKS=1`** in `search/marked_lean_export.py` with `csrc/marked_blocks.c`: states numbered by class (last three letters, kind), vertices block by block in the order of the older letters, tiles of 64 x 60 states, the last block repeated up to a multiple of 1024; from 2^28 vertices on the
  start vertices stand in front once more (Lean's table has 28 bits for them). `tests/test_marked_lean_blocks.py` reads the blocks back: every step of every vertex has its target, no list holds a target without a step, with and without the second copy of the start vertices (one minute). The old formats come out
  byte for byte as before.
- **Two changes of the Lean side.** The test fetches only the window records that the letters of a block need (`mq`; a missing one counts as 0, which only makes the test stricter); proved again, standard axioms. And the numbers come from binary files (`GolDensity/LoadNats.lean`, `StripLoad.lean`):
  reading 1 MB of data as text costs 4.6, 7.7 and 25 s for numerals of 1 280, 5 120 and 24 576 hex digits (the time for one grows with the square of its length), from the file 0.25 s. The commands add the same definitions; the kernel checks them. `lean-blocks` units carry the `.bin` files and delete those they write.
- **First form, 53 660 windows** (3 576 507 vertices, 29.3 M letters): 2 420 070 blocks, 1.5 sources, 8.3 letters, 1.23 rows a target. A module of 2 700 blocks takes 22 s, so some 8 ms a block and 5.5 core-hours in all (15.7 before).
- **First form, 70 074 windows** (35 150 493 vertices, 474 M letters): 3 424 998 blocks, 10.3 sources and 138 rows on average, but most blocks are small and most rows lie in few large ones. **A module with large blocks passed, but held 43 GB** (120 s). The targets came in whole chunks, up to 96 of them, and every look-up
  copied the rest of that number, up to 1 MB, which the kernel keeps to the end of the theorem.
- **Final form:** the test fetches each target's record by itself (`bW` in `StripBlocks.lean`); the kernel keeps the chunk it lies in. `C`, `nc`, the padding and two hypotheses of the theorem are gone. The writer cuts blocks with more than 1 500 targets and theorems by an estimate of the memory. Same module: 19 GB.
- **The rest was Lean's asynchronous elaboration:** 944 threads for 470 theorems, each keeping its memory until the end of the module. With `set_option Elab.async false`: 8.4 GB at most, 7.5 of them mapped library files, 108 s. The blocks of unit `304` held up to 23.8 GB, probably for the same reason (not tested).
- **Where the time goes** (`Kernel.whnf` timed by itself, best of three): 4.3 ms for a block without letters (three states, records, windows), 0.35 to 0.44 ms a target: 82 us to fetch its record, some 35 steps of 8 us. The theorem costs the same as the evaluation (`decide +kernel` and `rfl` alike); the profiler's larger numbers include waiting.
- Unit `309` is this certificate (`B70074`), 0.8 GB of source for its tables.
- **Unit `304` by kind of module** (128 core-hours): rows 105.1, data shards 15.2, windows 3.4, ties 2.5, states 1.6.
- Found on the way: a chain of 260 parts in one theorem is beyond Lean's default recursion depth; the writer raises it.

### 2026-12-31, 18:55: unit 296 at 3.72e10 rows: the forecast by the logarithm held

- Rounds of unit `296`, value / dual on the near rows (no bounds): 29 226 826 495 rows 0.0006145 / 0.0006052 (KKT 9.3e-6), 37 223 214 622 rows 0.0004989 / 0.0004936 (KKT 6.2e-6; its look at all rows found one violated by 0.012, 2 954 by more than 0.001).
- Forecasts of 11:43 for 3.72e10 rows, fitted before these two rounds: logarithm about 0.00050, power with a fixed exponent about 0.00059.
- Slope as a power between tables: 0.53 from 4.8 to 23.0e9 rows, 1.04 from 23.0 to 29.2e9, 0.86 from 29.2 to 37.2e9. The last five tables alone do not separate the laws: logarithm 0 at 8.7e10 (7.0e10 without the last table), rms 1.2e-5; power -0.92, rms 7e-6.
- For 0 at 8 to 10e10 rows: 540 to 680 GB at 6.8 bytes a row (measured on this unit), and vertex numbers wider than 31 bits on the card from about 5.5e10 rows on. Unit `306` (600 GB, in the queue) has the memory for about 8.5e10 rows; its row limit (5e10) is set by the 31 bits and is read when the job starts. The nodes of `gpu-rtx6000` have 1.5 TB. Plan: G.15.

### 2026-12-31, 19:20: the export for unit 309 once more; vertex numbers of 32 bits (G.15)

- **Export `B70074`, final:** 12 data shards, 761 block modules, the block writer gives the same bytes in the image that units use. Compiled here as samples: the main module, all 12 shards (26 to 96 s), block modules 401 and 5 (154 to 165 s, 8.5 to 8.9 GB of which 7.5 mapped), window module 9 (64 s),
  tie modules 0 and 77, state modules 3 and 19 (55 s). Not compiled: the other 758 block modules, the final module.
- **An error of mine, found by a sample:** I had exported with 2 048 states a theorem and written that unit `304` had the same. It had 512 (the default); 2 048 exceeds the kernel's recursion depth, with and without `Elab.async false`. Exported again with 512, the data shards and the main module came out the same.
- **32-bit vertex numbers:** a target's sign bit said "first row of its vertex". `csrc/marked_wide.cu` builds the kernels of `marked_lists.cu` that large tables need with the flags as bits of their own (a word for 32 rows). The working problem numbers its vertices anew, so nothing else on the card changes; on the host
  targets come back unsigned (`marked_graph.plain`). Used from 2^31 vertices on, or with `VID32=1`.
- **Tests:** `tests/test_marked_wide.py` (8 cases: numbers raised by 0, 2^31 - 77, 2^31 + 12345 and 4.2e9 with the arrays addressed as if they began that much earlier, equal to the old kernels); with `VID32=1` the 14 tests of shortlists and choices and the 10 of row generation, 3 of these also with `NODST=1 SLIM=1`;
  a whole choice of rows and the settling after it on the tables of 53 660 (1.24e6 vertices, 1.3e7 rows) and 70 074 windows (2.95e7, 4.17e8 rows): every number the same, 22 s against 28 s. Still to come: a table that has so many vertices.
- **Unit `306`:** `MAXROWS` 8e10 (was 5e10), `LOG2CAP` 33 (2^32 slots take 3.2e9 vertices before pruning; 8e10 rows need about 3.0e9 after it at 26.3 rows a vertex).
- **Exact stage of 78 282 windows on this node:** stopped at 19:04 after a save (second phase, 89 664 iterations, KKT 76); the bound for all windows from round 7 started at 19:18.

### 2027-01-01, 00:50: unit 296 at its row limit; the bound from round 7 needs more steps, and a value step that fits on the card

- **Unit `296`, round 6:** 44 755 755 657 rows, 1 694 366 579 vertices, 0.0004046 / 0.0004116 on the near rows (KKT 8.3e-6; worst violation on all rows 7.9e-3; no bound). The mark set on 2026-12-31, 11:43 was: below about 0.00045 at 4.5e10 rows speaks for the logarithm. Laws fitted before it: logarithm 0.00035 to 0.00043, power 0.00051 to 0.00055.
- Refitted (middle of value and dual): six tables from 2.30e10 rows on give 0 at 9.2e10 by the logarithm, the last three at 1.06e11 (rms 4e-7); a power of -0.95 fits all six better (rms 6e-6 against 1.3e-5) and never reaches 0. At 8e10 rows (limit of unit `306`): 0.00008 to 0.00013 by the logarithm, 0.00024 by the power.
  So the limit of `306` is probably a little short of 0, unless the value falls faster near the end, as on the sets that closed.
- **Bound from round 7** (19 917 241 768 rows, value 0.000812 / 0.000814): three attempts of 13 000 iterations at eta 0.0009135, 0.0010135, 0.0011135, 1 h 45 min each, none settled. Rows violated by more than 0.01 after each stretch: 887 757, 351 151, 49 458, 261 (first); 854 255, 313 551, 26 027, 32 (second); 820 557, 271 499,
  17 994, 45 (third; largest violation 0.0148, 20 305 rows above 1e-5). They converge, but each attempt began anew from the same point. Since 00:44 the third goes on from its last state with smaller moves (`session-scripts/g7go.sh`).
- **The value step (`marked_work.relax`) ran out of the card's memory**: three copies of h as doubles are 19 GB with 7.8e8 vertices. The same would have happened to unit `296` (1.7e9 vertices, 41 GB on a 40 GB card) and to `306`. `slim_relax` keeps one copy as 32-bit numbers.
- **Unit `302`** ended at 21:14 in its exact stage: after the first round of the second phase 391 625 rows were added, after the second 16 675; the third was running and is saved (21:09). Its next job would go on from there.
- All partitions of the cluster are DOWN since some time before 00:40; running jobs go on, nothing new starts.

### 2027-01-01, 01:30: the end of the exact stage by Newton steps on the active rows (`csrc/tight_point.cpp`)

- Phase 2 of the exact stage (which rows must be tight; a point where they are and all others have slack 1e-5) was the slowest step: first-order steps on all nearly tight rows, 5 h on a V100 for one round and a bit on 78 282 windows. But only the active rows matter.
  New: minimize W^2/2 sum_T r^2 + 1/2 sum_{not T} max(r + eps, 0)^2 by Newton steps, each a sparse least squares problem on the active rows (LSMR, columns scaled, exact line search). At the minimum A^T mu = 0, so a row off T with mu > 0 is tight for every solution and joins T;
  the end is a minimum of 0. Not a proof and need not be one: the equations are solved exactly afterwards and every row is checked in integers.
- **53 660-window test case (471 671 rows), from a point spoiled by 5 %:** the same 18 257 tight rows as the old method in 20 s; the whole exact stage including integers on every row in 79 s without the card.
- **78 282 windows, unit `302`'s state of 21:09** (22 657 319 rows; 528 570 taken as tight because |r| < 1e-7 and the multiplier is above 1): 823 s on four cores, 539 227 rows tight, |r| <= 1.1e-15, every other row with the full slack. Of all 48 081 366 rows of the part 3 are violated.
- What did not work: a start from the LP's point itself (110 000 to 230 000 active rows, steps of length 0.1); so the first-order method still has to bring the point near. W = 1: a missing row on a circulation through L known ones gets only mu = eps / (1 + L / W^2), and stages added 200 to 300 rows each (219, 295);
  with W = 10 6 513, 2 221, 1 300, 623. W = 30 to 50: LSMR needs too many steps. Converging every stage fully: steps of length 0.02, because 8 million rows sit exactly at slack eps; a stage now ends when a step gains less than 0.1 %. This marks a few rows more than necessary (18 289 for 18 257), which does no harm: the point shows that they can be tight together.
- **Bound from round 7:** after one further stretch of 4 000 iterations from the third attempt's state the largest violation on all rows is 6.8e-5, 118 rows above 1e-5 (before: 1.48e-2 and 20 305). Going on instead of beginning anew was all it needed.

### 2027-01-01, 02:55: 78 282 windows at exactly 0; the full Lean check in the fast form is complete

- **Unit `309`: complete** (01:13 to 02:49). `StripRegular.B70074_density`, standard axioms, 834 modules, none failed, 32 core-hours (`304`: 128). `results/lean-blocks-70074`.
- **78 282 windows, table of unit `302` (4 917 157 828 rows, 283 151 472 vertices): value exactly 0.** Every row in integers over D = 2^26 (`marked_work_exact.py whole`, 02:55). The independent check is running; before it says HOLDS this is one program's word.
  The way there, all on this node (V100, 5 cores):
  1. The first part (48 081 366 rows with slack below 0.05), from unit `302`'s state: settled in 14 minutes on the processor, 539 227 tight rows, 3 rows outside the selection violated, second round 6 minutes, exact solution over 3 * 2^26.
  2. On all rows: phi had moved by 2.2e-2 from the point, rows outside the part violated by up to 4.7e-3 (the old method ended at the same place the evening before).
  3. The next part. First try: 7.6 million rows violated at its start, because the sweeps over all rows lift h behind every cycle that gains. Corrected: the exact solution keeps its h on the old part and only the rest settles: **4 rows violated**, part only 147 633 rows larger.
     The rows known to be tight are handed on (`x.sub.known.npy`), so no first-order steps at all.
  4. Settled in 35 s on the card (`search/tight_card.py`), the same 539 227 tight rows; exact over 2^26; phi moved by 2.5e-3; on all 4.9e9 rows 24 sweeps, largest violation 4e-16; integers on every row in 59 s.
- **`search/tight_card.py`**: the Newton steps on the card. The same case as above in 36 s (processor: 823 s; the first-order method had not ended after 5 h). Same numbers: 13 081 against 13 091 steps of LSMR in the first stage, 539 228 against 539 227 tight rows.
- So on the ladder 0 needed 20.7 M, 103 M, 417 M and now at most 4.9e9 rows (this table was at its row limit; nobody has looked for a smaller one). The last step is a factor of at most 12. Round 2 of the same run, 2.79e9 rows, had read -0.00012 / 0.00005 without settling (KKT 1.7e-4), rounds 3 to 9 (3.95 to 4.94e9 rows) between -0.0002 and 0.0003: so 0 may well lie near 3e9 rows, a factor of 7.
  With the exact stage that fast, it can now decide such cases instead of long solves.
- A scratch copy of `search/marked_exact.py` was a link, so unfinished edits were in the main checkout from 01:10 to 01:45. No job had read them (`296` was merging and splitting, nothing else ran from there).
- The bound from round 7: the integer step was ended by its memory guard (two integer steps at once, 103 GB) after 30 minutes and has begun again.

### 2027-01-01, 04:10: start potentials that never worked; solves that were not settled

- **The independent check never profited from its start.** `hint` in `search/marked_unit.py` gave the potential of a vertex (k, q) also to (m(q), m(k)), m the flip of a state. The same strip upside down is (q, k): both pairs are read with the outer row first. On 61 871 windows 23 636 of the second entries
  were vertices and 23 240 of these got a wrong value, half of them too high (by up to 1.04), which lifts everything behind them. Corrected: **1 sweep, 0 values raised**, instead of 52 sweeps; same verdict. On 78 282 windows the check had made three sweeps of 130 s with 3.5e8 to 5e8 values raised
  each; it was ended and begun again. A start is only a hint, so no earlier verdict is touched. (The checks without a fold before 2026-12-31 had half of the vertices at 0, with the same effect.)
- **The Lean exporter's search takes a start too** (`START=GRAPH,X` in `search/marked_lean_export.py`, `csrc/marked_lean.c`): state numbers of the Lean form, and the middle cell counted one column later, h - D (x + y - 1 of the middle column's middle cell). 61 871 windows: 7 sweeps, all for the vertices that the
  pruning had taken out. Test: `test_a_start_is_only_a_hint`.
- **Pruning counts of the independent check on 78 282 windows:** 308 727 431 vertices, 6 156 471 945 steps; after four rounds 283 151 472 and 4 917 157 828, the numbers of `csrc/marked_build.c`.
- **Does a table at its row limit go on to 0 by merging and splitting alone?** Begun on 53 660 windows at 11.3 M and 13.7 M rows, and ended: the control showed that the fall came largely from the solver. Values (eta / dual), 13.72 M rows, the same table: 8 000 steps 0.00040 / 0.00077 (KKT 3.7e-4); 21 000 steps
  0.00048 / 0.00047 (KKT 2.1e-5, violation norm 0.05 or more); 48 000 steps 0.00029 / 0.00031; 75 000 steps 0.000295 / 0.000314 (KKT 2.0e-5, violation norm 9.5e-4). So it does not close, and its value is half of what the loop had written down. **Equal eta and dual and a KKT error of 2e-5 do not mean that
  a solve has settled**: the error divides the violation norm by the norm of the right-hand side, which is in the thousands.
- `SWAP` (`search/marked_loop.py`) and `FREE` (`search/marked_coarsen.py`): at the limit of the rows a merge frees enough for the next split. Tested, not installed, since its use is not shown.
- **Unit `296`, round 6:** 3 008 steps on the card in 12 123 s, 13 minutes of 3.4 hours; most stretches ended after 64 steps, with KKT below 1e-5 at a violation norm of 0.25. Its values are probably too high, and its splits are made from points that are not solutions. Being tested on 53 660 windows: the same loop
  with 40 000 steps a round.
- An augmented Lagrangian with Newton steps on the active rows for the value itself (scratch only): with a weak proximal term the steps are 1e-5 to 1e-3 of full length, with a strong one they are full but the progress is that of the first-order method. Not pursued for now.

### 2027-01-01, 04:45: 78 282 windows HOLD; long solves are worth a factor of ten near 0

- **The independent check accepts the certificate for 78 282 windows** (04:44): 283 151 472 vertices, 4 917 157 828 steps, 1 sweep, 0 values raised, every step tested once more, 2 617 s on five cores, 50.5 GB. Density <= 1/2 for every oscillator whose windows lie in this set; in integers by two programs, not in Lean.
  `results/strip-marked-78282-exact`, certificate in `runs/marked-exact-78282`.
- **Long solves** (53 660 windows). One round of the loop from the table of 13.72 M rows after 48 000 steps on it, then 50 000 steps: **16.53 M rows, 0.0000407 / 0.0000868** (KKT 4.6e-5, no row violated by more than 3.9e-4). The reference loop with 8 000 steps a round: 0.00051 / 0.00099 at 16.53 M, 0.00016 / 0.00041 at 18.03 M,
  0 at 20.7 M. At larger values the two agree (9.31 M rows: 0.00596 / 0.00598 against 0.00585 / 0.00607). Part of the gain is the better value of the same table, part the better split; not told apart.
- **Units `296` and `306`: `TOL` 1e-7 instead of 1e-5**, so that every stretch takes all its steps (up to 26 000 a round with the tail instead of 3 000; about 1.8 h more a round). Read by the next job of `296` (05:45).
  What to expect: lower values from round 8 on, also at the same number of rows. The forecasts of section 4g rest on values of short solves, so they have to be made anew from the first long ones.

### 2027-01-01, 05:25: unit 296 has room for 6.5e10 rows; a guard that would have ended 296 and 306

- **Growth with long solves, 53 660 windows, continued:** 19 413 784 rows, -0.0000076 / 0.0000046 (KKT 1.2e-5, worst violation 2.0e-4): closed by the loop's rule. The reference loop with 8 000 steps closed at 20 678 926. So long solves save one round and 6 % of the rows. What they change is the value that is read near 0.
- **At a fixed limit (1.4e7 rows, `SWAP=0.12`, 50 000 steps a round):** means 0.000236, 0.000231, 0.000230, 0.000226 after 0.000298. The first exchange helps, then nothing. `SWAP` and `FREE` are in `search/marked_loop.py` and `search/marked_coarsen.py`, off, and stay off.
- **Memory of unit `296`** (Slurm's peak of each job against the largest table it solved on): 180.3 GB at 24.66e9 rows, 189.1 at 29.23e9, 218.2 at 37.22e9, 238.8 at 44.76e9, 240.2 at 44.13e9 (the running job so far). Least squares: 101.8 GB + 3.10 bytes a row, errors -2.1 to 3.3 GB. I had set `MAXROWS` by 6.8 bytes a row,
  the first of these numbers divided by its rows. The job has 365 GB (340 GiB). Now `MAXROWS=6.5e10`: 303 GB, hash table filled to 0.60, about 25 of 40 GB of the card for the vertices in the passes over all rows. Unit `306`: 1e11 rows, 463 of 644 GB.
- **A guard I had overlooked:** `csrc/marked_orbits.c` ended with "too many vertices for int32" at 2^31 allowed vertices, also where targets are worked out and numbers are unsigned everywhere. Yesterday's note that the C programs could do this already was wrong there. `306` would have stopped in the build of its first table
  above some 5.4e10 rows. Now the guard holds only where targets are stored; the other path ends at 2^32. Tests with the limit set to small numbers (3 771 820 allowed vertices): above it and below twice as many, the lean path gives the same seven files as the old program, the other path refuses; above twice as many both refuse.
  A table with more than 2^31 vertices has still not been run.
- **How the change came in:** I edited a file of a scratch copy that was a link into the main checkout, so `csrc/marked_orbits.c` changed there before it was tested (05:14:45 to 05:19), and the loop on this node built `bin/marked_build` from it. No cluster job built a graph in that time.
- **The corrected start potentials have a test:** `test_independent_check_has_the_same_threshold` now gives the checker the exact stage's potentials: one sweep, 0 raised (5 cases). With the old function it fails (3 sweeps, 124 raised).
- **Lean export `B78282`:** 304 778 437 vertices, 5 131 632 984 letters, 3 923 modules, 58 minutes, 18.2 GB at most; potentials after 17 sweeps. Samples are being compiled before a unit is proposed.

### 2027-01-01, 05:35: small steps of growth are worth more; the bound from round 7 had begun from stale potentials

- **One large step against two small ones** (53 660 windows, from the same table of 13.72 M rows and its point after 48 000 steps, 50 000 steps a round): 45 % at once gives 20 493 850 rows with 0.0000300 / 0.0000829, not closed (KKT 5.3e-5). 20 % gives 16 525 723 rows with 0.0000407 / 0.0000868, and 20 % more 19 413 784 rows, closed.
  So the rows that a large step adds beyond the first 20 % are nearly worthless: later splits need the solution of the earlier ones. `GROW` of `296` and `306` is 0.25 now instead of 0.4 (`HOURS` of `296` 36 instead of 30, it had used 11.7 after round 6). Growth by 10 % a round is being tried.
- **Where `296`'s splits lie** (round 7): the first 20 % of rows take 54 % of the separable mass, 50 % take 80 %, 109 % all.
- **The bound from round 7 was slow because of an error of mine.** I had made its state from the file that is saved after a stretch of steps, before the look that settles h outside the working set. The integer step therefore began with rows violated by up to 0.021 (rises of 1 414 848 units; 2 units at the last bound),
  and with only 3e-5 of room a step the waves of corrections needed hundreds of sweeps: at sweep 50, after 24 minutes, 7.4 million vertices were active. Ended at 05:27. `runs/session-scripts/g7settle.py` settled h on the card (16 sweeps, 5 minutes; 27 292 145 vertices had been off by more than 1e-3, by up to 0.05; largest violation on all rows
  now 8.6e-5, 584 rows above 1e-5), and the integer step began again at 05:36. Units are not touched by this: their value step settles h.
- **Unit `296`, round 7:** 44 127 017 813 rows, 0.0003708 / 0.0003805 (KKT 9.7e-6, 2 368 iterations; worst violation on all rows 7.1e-3; no bound); a short solve still (`TOL` 1e-5).
- **The merge price that follows the slope, again:** x measured 1.62 between rounds 5 and 7 (0.000496 at 3.72e10 rows, 0.000376 at 4.41e10), just over the threshold of 1.5, so round 8 began with a merge at that price: 3 203 383 -> 2 500 467 states, 39.1 % of the rows for 1.05e-4 of the value 0.00038. The job's time ended (05:45) before the
  merged graph was written, so the next job merges again, with `MERGE_MOST=0.25` (8 to 10 % of the rows in the rounds before). `306` the same.
- **Growth by 10 %** (53 660 windows): 15 060 128 rows, 0.0000481 / 0.0001100 (KKT 6.2e-5), where the step of 20 % had 0.0000407 / 0.0000868 at 16 525 723. Going on.

### 2027-01-01, 05:57: growth by 10 % a round closes with 13 % fewer rows than the old loop

| 53 660 windows | rows at which the loop closes | rounds from 13.7 M |
|---|---|---|
| reference: 20 % a round, 8 000 steps | 20 678 926 | 4 (from 13.2 M) |
| 20 % a round, 50 000 steps | 19 413 784 | 2 |
| **10 % a round, 50 000 steps** | **18 032 879** | 3 |
| 45 % at once, 50 000 steps | not closed at 20 493 850 (0.00003 / 0.00008) | 1 |

- The rounds of 10 %: 15 060 128 rows 0.0000481 / 0.0001100; 16 481 348 rows 0.0000003 / 0.0000286; 18 032 879 rows -0.0000124 / -0.0000067 (KKT 5.7e-6). Shrinking a closed table afterwards gave 13.2 M, so growth still wastes a quarter.
- **The bound from round 7, room:** from settled potentials at eta + 3e-5 the active vertices fell to 48 149 in sweep 3 and then grew again (19.4 million at sweep 50, largest rise 27 664 -> 411 350): some cycles lie above that bound. No row is violated by more than 8.62e-5, so at eta + 9e-5 every row holds by itself. Begun again at 05:56 with that
  room; the bound will be 0.50060 instead of 0.50057.

### 2027-01-01, 06:45: unit `310`, the 78 282 windows in Lean

- All 59 data shards (0.76 core-hours, 7.3 GB each, the last five up to 15.3 GB), the main module and samples of every kind of module compile on the GPU node. Core-seconds: blocks of rows 370, 97, 144, 177 (the last, nearly empty one 22), S 109, W 68, T 30. That makes about 200 core-hours; by letters and unit `309` (27.15 core-hours for
  4.74e8 letters) 290. The earlier forecasts of 20 to 55 and of 100 core-hours were too low.
- Memory: a block of rows peaks at 11.7 GB, of which 0.9 GB is its own and the rest mapped files that all processes share; the program that writes a block takes 2.2 GB. Twenty at a time fit in 140 GB, twenty shards would not: `shard_jobs` 8.
- Not tried here: the final module (it needs every block).

### 2027-01-01, 06:48: every oscillator has density <= 0.500601829

- Round 7 of all windows with MORE=9e-5: eta = 80776/2^26, every one of 19 917 241 768 rows in integers (5 sweeps, 960 s, largest rises 760, 253, 146 units). `search/marked_check.py` (CLOSED=1, no kept steps): 823 233 432 vertices, 23 396 259 488 steps, 9 sweeps, 2 098 s, 41.8 GB, **HOLDS**. Not in Lean. `results/strip-marked-all-g7-exact`.
  The distance to 1/2 falls from 0.001057 to 0.000602. Unit `308` is not needed any more.
- **Growth by 5 % a round** (53 660 windows, 50 000 steps): 14 418 657 rows 0.0000680 / 0.0001318; 15 162 602 rows 0.0000207 / 0.0000631; 15 924 440 rows -0.0000032 / 0.0000201 (KKT 2.3e-5, not closed yet). Going on.

### 2027-01-01, 06:58: growth by 5 % a round closes at 16.8 million rows

| 53 660 windows, 50 000 steps a solve, from 13.72 M rows | closes at | rounds |
|---|---|---|
| 20 % a round | 19 413 784 | 2 |
| 10 % | 18 032 879 | 3 |
| **5 %** | **16 766 905** (-0.0000110 / 0.0000006, KKT 1.2e-5) | 4 |

- Against the old loop (20 678 926) 19 % fewer rows. Each halving of the step saves about 7 %, and roughly doubles the solves for the same growth.
- **For the large units:** `306` has 60 h for the way from about 6.5e10 to 1e11 rows, so it takes steps of 12 % (`GROW` 0.25 before). `296` stays at 25 %: 15.5 of its 36 h are spent, a round takes 3 to 4 h with short solves, and its limit of 6.5e10 rows is two such steps away.
- Begun: 61 871 windows from 55.9 M rows with steps of 12 % and 30 000 iterations (`runs/session-scripts/c1small.sh`). With steps of 30 % and 8 000 iterations that loop read 0.0000014 / 0.0000126 at 120.9 M rows and closed at 135.8 M. Does the gain hold on a larger set?

### 2027-01-01, 07:17: 61 871 windows close at 70.6 million rows instead of 135.8

| 61 871 windows, same start (55.9 M rows) | old loop: 30 % a round, 8 000 iterations | 12 % a round, 30 000 iterations |
|---|---|---|
| round 1 | 69 175 944: 0.0005960 / 0.0014452 | 58 638 912: 0.0005732 / 0.0008480 |
| round 2 | 79 031 141: 0.0000170 / 0.0006555 | 63 852 595: 0.0001138 / 0.0003689 |
| round 3 | 97 313 912: -0.0002313 / 0.0001948 | **70 634 832: 0.0000001 / -0.0000008, closed** (KKT 6.2e-6, worst violation 1.8e-4) |
| rounds 4 to 6 | 120 869 787, 103 204 127, 135 827 627: closed | |

- 48 % fewer rows at the closing, against 7 to 19 % on 53 660 windows: the gain grows with the set here. Two things changed at once (the step and the length of the solves), and the criterion is the loop's, not an exact certificate. The new loop ends about where shrinking the old closed table ended (70.9 M).
- **Unit `296`:** `GROW` 0.15 from its next job on (before 0.25). In round 7 (11 724 s) the iterations took 20 minutes, 0.25 s each; the rest went into the passes over all rows (about 18 minutes a stretch). So long solves add 30 to 40 minutes a round, and three rounds to 6.37e10 rows fit in the 20.5 h that are left.
- Begun at 07:18: the same on 70 074 windows (`runs/session-scripts/u2small.sh`, `ladder/u2_step12`), from 186.3 M rows, with rows chosen for the card as in `296`. The old loop closed at 417.3 M.

### 2027-01-01, 08:10: two rounds on 70 074 windows; predictions for unit `296`

- 70 074 windows, 12 % a round, 30 000 to 44 000 iterations: 208 148 639 rows 0.0005658 / 0.0007176 (KKT 1.5e-4), 225 166 297 rows 0.0002946 / 0.0003249 (KKT 3.0e-5, worst violation on all rows 2.5e-3). The old loop read 0.0008 at 245 M and 0.0002726 / 0.0003894 at 314 M: the same value at 28 % fewer rows. Going on.
- **Unit `296`, next job** (started 07:31, new settings): merge before round 8 gives up 4.6 % of the rows for 0.56 % of the value (at the price that followed the slope it was 39 %).
- **Written down before round 8 is known** (about 4.85e10 rows, from 0.000376 at 4.41e10): the slope of rounds 4 to 6, 0.00048 per factor e, gives 0.00033 there and 0 at 9.4e10 rows. If small steps and long solves make it twice as steep, 0.00028 and 0 at 6.4e10. On 70 074 windows the slope went from 0.0012 to 0.0019 (old loop) to 0.0042 (the two rounds above).

### 2027-01-01, 09:07: 70 074 windows close at 277 million rows instead of 417

| 70 074 windows, same start (186.3 M rows) | old loop: 30 % a round, 8 000 to 16 000 iterations | 12 % a round, 30 000 to 44 000 iterations |
|---|---|---|
| round 1 | 244 646 521: about 0.0008 | 208 148 639: 0.0005658 / 0.0007176 |
| round 2 | 313 991 728: 0.0002726 / 0.0003894 | 225 166 297: 0.0002946 / 0.0003249 |
| round 3 | 417 262 130: closed | 250 460 685: 0.0001596 / 0.0002055 |
| round 4 | | **277 382 112: -0.0000502 / -0.0000670, closed** (KKT 1.7e-5, worst violation on all rows 7.7e-4) |

- The loop's criterion, not yet a certificate; the exact stage was begun at 09:08 (`runs/session-scripts/u2exact.sh`, `runs/marked-u2-step12`).
- Rows at the closing, new against old: 53 660 windows 0.81 (steps of 5 %), 61 871 windows 0.52, 70 074 windows 0.66. So the gain does **not** simply grow with the set, as the entry of 07:17 has it from two sets. The same factors on the forecast of 80 to 105e9 rows for all windows give 42 to 85e9.
- All three runs started from tables of the old loop. Open: does a start from a smaller table close with fewer rows still? (61 871 windows, from about 30 M rows.) It decides whether `306` should go on from the last table of `296` or from an early one.
- Unit `296`, round 8: 48 763 230 896 rows, being solved. Unit `310` runs since 08:51: 59 shards and the first blocks passed.

### 2027-01-01, 09:31: the table of 277 million rows holds exactly

- 70 074 windows, 277 382 112 rows: exact stage 1 001 s (16 484 471 nearly tight rows), all rows in integers with eta = 0 (3 sweeps, 89 s), independent check 254 s: 40 249 117 vertices, 554 275 081 steps, 1 sweep, 0 raised, **HOLDS**. So the 34 % are real, not an early reading of the loop. `results/strip-marked-70074-small`. No new theorem.
  On 53 660 and 61 871 windows the sizes at the closing are still by the loop's criterion only.
- Unit `296`, round 8 (48.76e9 rows), after the first 3 000 iterations: 0.0003212 / 0.0003428 (KKT 2.2e-5), on the nearly tight rows, unfinished.
- The interactive job ends at 09:50. Next on a free card: the loop with small steps from a smaller table.

### 2027-01-01, 09:50: where should the loop with small steps start? (interactive job 2702679, 50 h)

- All runs with small steps so far began at tables of the old loop. Two tests on 53 660 windows, 10 % a round, 50 000 iterations, everything else as in `ties_step10` (from 13 720 097 rows: closed at 18 032 879):
  - `ties_early10` from 7 693 935 rows (table of the 27th of December, `small/gt/m4`);
  - `ties_seed10` from the smallest marked table (`mk90c/g0`, 37 608 states), which has 2 418 394 rows on these windows, solved from nothing, with the ties from the start.
- **Rule, before the results:** if the earlier start closes at clearly fewer rows (below about 16 M), the loop on all windows is grown again on this node from an early table in steps of 12 % (kept with their points: rounds 22, 25, 30, 35 with 0.95, 1.37, 2.55, 4.80e9 rows), and its
  values are compared with the old loop at equal rows. Otherwise it is grown from round 35. On this node a round of the old loop took 27 to 54 minutes of solving between 6e9 and 2e10 rows.
- **`ties_seed10` stopped (09:50): its start was not valid.** `marked_check.check_runs` says "a word without a run" for `mk90c/g0` (an old table without `kind`): some strips have no path through it, so a value 0 on it would have meant nothing. `ties_early10`'s table covers every word (87 036 states, at most 2 silent steps in a row).
  A table that begins a run is now put through `check_runs` first.
- Smaller valid starts can be made instead by merging: `marked_coarsen.py` only unites states, so every word keeps its run.
- **Third start, by merging** (`ties_merged10`): the solved table of 13 720 097 rows, four passes of `marked_coarsen.py` with `SHARE=0.5` (11 379 439, 9 950 761, 8 961 029, 8 299 457 rows; a pass can only undo the last split of a state), 87 893 states, every word has a run. Then 10 % a round as the others. If it beats the early table at equal rows, the large
  table of all windows can be condensed in the same way instead of going back to an early one.
- `ties_early10` so far: 8 443 459 rows 0.0059533 / 0.0059761, 8 937 636 rows 0.0051505 / 0.0051749. The old loop: 9 314 651 rows 0.0058502 / 0.0060695, 9 935 704 rows 0.0047335 / 0.0053423.
- The start tables of all windows cover every word (`check_runs`): seed22 253 867 states, seed25 321 868, seed35 719 975. The graph of seed22 (948 785 310 rows) is built in `runs/marked-grow-small/seed22`.

### 2027-01-01, 10:16: both early starts beat the old loop; all windows are condensed and grown again

| 53 660 windows, 10 % a round | value (eta / dual) at rows |
|---|---|
| old loop | 0.0040272 / 0.0040482 at 10 592 516; 0.0022175 / 0.0023718 at 11 604 205 |
| from the early table (`ties_early10`) | 0.0042809 / 0.0042845 at 9 556 945; 0.0026557 / 0.0027829 at 10 161 737; 0.0024787 / 0.0025737 at 10 972 774 (KKT 1.2e-3, not settled) |
| from the merged table (`ties_merged10`) | 0.0041619 / 0.0042438 at 9 171 755; 0.0025426 / 0.0025813 at 9 907 675 |

- **Large tables hold more waste.** One merge at a high price on 53 660 windows (13.72 M rows, value 0.00031): price 2 frees 3.7 % of the rows, 8 frees 7.4 %, 30 frees 18.8 %. On all windows the merge before round 7 (19.99e9 rows, value 0.00084, price 0.6 to 1.5) freed 26.1 % for 9.7 % of the value, in 8 minutes on this node.
- **Change to the rule of 09:50**, before its tests have ended: all windows start neither from round 22 nor from round 35, but from round 7's table of 19.9e9 rows, condensed (`runs/session-scripts/allcond.sh`, `runs/marked-grow-small/cond`; price 4, five passes). Reason: the merged start is the best of the three at equal rows so far, and it saves about twenty
  rounds. If the early table closes with clearly fewer rows than the merged one, this is to be looked at again (the graph of round 22 is ready).
- Then steps of 12 % with 18 000 iterations up to 2e10 rows. **What it has to beat** (old loop, short solves, the mean of eta and dual): 0.001094 at 12.95e9 rows, 0.000962 at 16.36e9, 0.000836 at 19.99e9, 0.000813 at 19.92e9.
- **Condensed (10:23):** 19 917 241 768 -> about 10 129 493 579 rows (-49.1 %), 1 897 893 -> 1 205 896 states, in 10 minutes, for at most 4.75e-4 of the value 0.000814 (the sum of the merge prices, an upper estimate before the next solve). In the first pass, price 2 frees 30.9 % of the rows for 15.8 % of the value, 16 frees 35.0 % for 35.8 %: most of the
  waste goes cheaply, the last passes are dear. So the condensed table by itself is no better than the old one of 9.92e9 rows (0.0011761); the small steps have to show the gain. The old loop interpolated at 1.13e10 rows, the size after round 1: about 0.00113.
- 53 660 windows: `ties_merged10` 10 765 175 rows 0.0016624 / 0.0017198, 11 678 489 rows 0.0010608 / 0.0011884; `ties_early10` 10 544 185 rows 0.0021000 / 0.0022023. The old loop: 13 220 332 rows 0.0010779 / 0.0016737.

### 2027-01-01, 12:00: starting earlier or condensing first does not help; the merge price does

- **All windows, condensed and grown by one step** (`marked-grow-small/cond`, round 1): 11 371 104 288 rows, 0.0011287 / 0.0011400 (KKT 1.1e-5, 18 000 iterations). The old loop interpolated at that size: 0.001134. **No gain.** Price 4 was far above what rows are worth there: between 9.9e9 and 2.0e10 rows the old loop fell like rows^-0.53.
- **On all windows a short solve reads too LOW, not too high.** By stretches, condensed table: 0.0010881 / 0.0010877 (5 000 iterations), 0.0011129 / 0.0011199 (11 000), 0.0011287 / 0.0011400 (18 000). Unit `296`, round 8 (48.76e9 rows): 0.0003212 / 0.0003428 (3 000), 0.0003271 / 0.0003575 (7 000), 0.0003530 / 0.0004371 (12 000, KKT 2.5e-4, not
  settled). The working set misses violated rows at first, and each look adds them. What I wrote this morning (short solves read too high near 0) holds for solves on all rows with KKT 1e-4, on the small sets. So the values of rounds 1 to 7 of all windows are too low by an unknown amount, and every forecast made from them (0 at 64, 80 to 105, 42 to 85e9 rows) is too
  good or void. Of the two predictions of 08:10 for round 8, 0.00033 and 0.00028, neither is supported.
- **53 660 windows, the starts** (price 0.25, 10 % a round, 50 000 iterations), ended before they closed: from the early table 13 486 245 rows 0.0005199 / 0.0005905; from the merged table 13 682 846 rows 0.0004181 / 0.0005145, 14 817 806 rows 0.0003381 / 0.0004274. `ties_step10` had 0.0000481 / 0.0001100 at 15 060 128 rows, from a table that had been grown with price 1.2.
- **The run of 2026-12-31 with price 1.2** (`ties_price12`, same early table, 20 % a round, 8 000 iterations): 14 837 871 rows 0.0000606 / 0.0002834, settled at 0 at 17 092 907. So from the same start a price of 1.2 is worth more than small steps and long solves at price 0.25, and this morning's 16.8 to 19.4 M owe much to their start.
  What stands: 61 871 windows (70.6 against 135.8 M) and 70 074 windows (277 against 417 M), where both loops had the same start and the same price.
- **Idea to test:** a merge pays up to the exponent x of value ~ rows^-x. On 53 660 windows x is about 6, so 1.2 is a fifth of it; on all windows x is 0.5 to 1.2, and 0.25 is a similar share. Begun from the early table: price 3, growth 35 %, 20 000 iterations (`ties_p3_g35`); price 1.2, growth 20 %, 50 000 iterations (`ties_p12_long`). To beat: 17.1 M.

