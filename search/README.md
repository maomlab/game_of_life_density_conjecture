# Search code (untrusted; outputs enter Lean only as data checked by the kernel)

Requirements: Python 3.10, numpy, scipy, highspy (HiGHS 1.15), python-flint (exact rational
linear algebra), python-sat (SAT searches), torch with MPS (GPU solver in `ext/`).

| script | purpose |
|---|---|
| `certlib.py` | windows, constraints, admissible-pattern enumeration, LPs, decision trees, elimination proofs, Lean export (`Cert`, `ECert`, `DCert`, DFS prefix lemmas), exact rational reconstruction |
| `count2d.py`, `lp2d.py`, `cert2d.py` | 2D LP relaxations for sets with maximum degree `m` (Elkies' problem) |
| `elkies_cert.py` | the 3×3 Elkies certificate → `GolDensity/Certs/ElkiesData.lean` |
| `cert813.py`, `cert813e.py` | the classical 8/13 certificate (brute force / elimination proof) → `Cert813Data.lean` |
| `lp3d.py`, `lp3dcut.py`, `lp3dfull.py` | space-time LP relaxations on box windows `a×b×T` (`lp3dfull.py`: HiGHS IPM on the full constraint set, the one that works) |
| `exact332.py` | exact rational optimal solution (value 16/31) for the 3×3×2 window, from the tight constraints of the IPM solution (`exact332.pkl`) |
| `cert332_dfs.py` | exports the 3×3×2 certificate (`K = 0`: exact 16/31 from `exact332.pkl`) → `Cert332Data.lean`, `Cert332Dfs{0..3}.lean`, `Cert332Combine.txt` |
| `m5_lp.py`, `m5_cert.py` | period-2 single-phase LP on pair windows; certificate with `c = 2679/5000` → `CertM5*.lean` |
| `shape_lp.py` | LP values for other window shapes |
| `agar_sat.py` | SAT search for space-time periodic orbits (oscillators and moving agars) of density > 1/2 on small tori (caveat (a)) |
| `primal332.py`, `bnb_sim.py` | diagnostics (primal pseudo-measure; branch-and-bound node counts) |
| `incenum.py` | column-major incremental enumeration of admissible patterns for large pair windows (chunked, `int8` neighbour counts) |
| `p2avg_lp.py` | period-2 average LP on `k×l` pair windows (forward and backward rule, spatial terms), HiGHS IPM |
| `ext/extlp.py`, `ext/e1.py`, `ext/diag_lp.py`, `ext/primal.py` | 3×3×2 variants: 5×5 context restriction, extra shift vectors, support of the optimal pseudo-measure (all 16/31) |
| `ext/smooth_lp.py`, `ext/smooth_gpu.py` | entropy-smoothed dual `min_h (1/β) log Σ_P exp(β v_P(h))`, L-BFGS with β continuation (CPU / torch MPS) |
| `ext/st_gpu.py a b T` | general space-time `a×b×T` window on the GPU → `ext/st_{abT}.log`, `.npy` |
| `ext/p2big.py k l` | period-2 average LP on a `k×l` pair window on the GPU → `ext/p2avg_{kl}.log`, `.npy` |
| `torus/cycles.c` | all cycles of Life on `ℤ²/⟨(a,0),(s,b)⟩` (`cc -O3 -o cycles cycles.c`; `cycles a b s`) |
| `torus/run_all.py Nmin Nmax jobs` | runs `cycles` on every lattice of index `N` (Hermite normal form, up to D4) → `cycles_*.log` |
| `torus/check_step.py` | validates the C step function against the plane rule |
| `torus/pk_sat.py a b s p` | SAT: period-`p` orbit on the torus with more than `pN/2` live cell-phases (`sat_batch.sh`, use shell `timeout`) |
| `torus/defect_sat.py bg M p` | SAT: localized defect of positive excess in a density-1/2 background (`defect_batch.sh`) |
| `strip/strip2.py w p` | exact positive-cycle test on the column-pair graph of orbits with vertical period `w` and time period dividing `p` |
| `torus/cycles.c` (single phases) | also records the densest phase overall, for period 2 and per period (`P2PHASE`, `PHASE34` lines); `DUMP_HALF=1` prints every density-1/2 cycle (`HALF` lines); `DUMP_BEST=1` prints, per lattice and period, the densest cycle and the cycle with the densest phase (`BEST` lines) → `torus/phases_*.log`, `torus/best_1_28.log` |
| `torus/bg_defects.py LOG…` | defect SAT search in every distinct density-1/2 background from `HALF` lines → `torus/bg_defects_M8.log` |
| `rows/r22.c` | rule-22 cycles (configurations with uniform rows): random starts, Brent cycle detection, densest phase |
| `m5_support.py`, `m5_shapes.py` | single-phase period-2 LP with smaller transfer supports / non-rectangular pair windows (the 21-cell window `x` on 4×3, `life x` on 3×3 gives 8/15) |
| `exact_lp.py` | exact rational certificate from an IPM solution (active set, python-flint), with exact integer check |
| `m5_exact.py` | exact 8/15 single-phase certificate on the 21-cell window → `logs/m5_exact.pkl` |
| `p2exact_cert.py` | Lean export of the 8/15 certificate for the branch-and-bound checker → `CertP2Data.lean`, `CertP2Bnb{0..7}.lean`, `CertP2Combine.txt` |
| `st_shapes.py`, `st_exact.py` | general space-time LP on two-layer windows of different shapes (lower 4×3, upper 3×3: 88/171); exact certificate → `logs/st_exact.pkl` |
| `stability_lp.py` | density − κ·activity LP on the 3×3×2 window (value max(1/2, 16/31 − 10κ/31)) |
| `cyl_lp.py`, `eca_lp.py` | LPs for oscillators on cylinders (period vector (a, 0)); row-uniform configurations as elementary rule 22 |
| `gcert_export.py cyl A h\|v`, `act`, `twist A B c [D]` | generalized certificates (`GolDensity/General.lean`): cylinder windows, the activity certificate, twisted period vectors → `CertCyl*`, `CertAct*`, `CertTw*` (data, prefix lemmas, combine text) |
| `twist.py a b [D]` | window for a twisted period vector: classes of ℤ²/⟨s⟩ represented by d·e + m·s′; LP probe |
| `make_cylinder_lean.py`, `make_twist_lean.py` | write `GolDensity/Cylinder.lean`, `GolDensity/Twisted.lean` from the exported certificates |
| `transpose_cert.py A` | the (0, A) cylinder certificate from the (A, 0) one by the symmetry (i, j) ↔ (j, i), checked exactly |
| `st_twist.py a b k w h [nowrap\|split\|avg]` | LP probe for oscillators with a space-time period vector (life^[k] x is x moved by (a, b)): k layers of a w×h block, references modulo (a, b, k) |
| `st_export.py a b k w h` | exact space-time certificate (`GolDensity/SpaceTime.lean`, `SCert`); window ordered by two functionals vanishing on S (primitive S) |
| `make_st_lean.py TAG…` | write `GolDensity/SpaceTimeCerts.lean` (with the umbrella theorem when all 25 tags are present) |
| `ext/pk_gpu.py 0 0 k w h` | period-k LP (time shift (0, 0, k)), time-averaged objective, on the GPU |
| `pk_export.py k` | exact period-k certificate: GPU solution, trust region (only rows within 6δ of 1/2 enter the IPM), exact reconstruction, exact check on all patterns → `CertP{k}*` |
| `make_pk_lean.py k` | write `GolDensity/Period{k}.lean` (`oscillator_density_period{k}`) |
| `ext/pk_struct_gpu.py k` | period-k LP with time-structured tables (sum over t of one table on two consecutive layers) |
| `pk_maxplus.py k`, `pk_smooth.py k` | period-k LP without enumeration: admissible patterns are closed walks in the 512-node layer graph; max-plus oracle and smoothed dual (1/β) log tr E^k in log space on the GPU |
| `pd_test.py k l L`, `pd_cuts.py k l L [rounds] [site\|domino]` | positive-definiteness test for period-2 pseudo-measures (roadmap E5): joint SDP, or cutting planes (HiGHS LP over pseudo-measures + SCS block-Toeplitz completion SDP) |
| `tight_tiling.py nmax [w h c]` | exact period-2 certificate, its tight patterns, and SAT tests of which boxes / strips / tori they can tile |
| `pk_export_struct.py k`, `pk_act_export.py` | period-k certificate with time-split 12-cell tables and generation-major window order (feasible kernel check); the density-plus-activity variant |
| `torus/moving_defect_sat.py` | SAT search for moving defects (shift w every q generations) in density-1/2 backgrounds |
| `torus/p2dump.c` | every period-2 orbit on a torus `<(a,0),(s,b)>` (`P2` lines), for the tests below |
| `ext/p2big.py 3 k`, `ext/p2thin.py`, `ext/p2shape_gpu.py w0 h0 w1 h1`, `ext/st_shape_gpu.py h0 h1` | thin period-2 windows (3 columns), coarse outer rows, phases of different shapes; all-period thin shapes |
| `strip_lp.py`, `strip_smooth.py` | period-2 LP on 3-column strips with the vertical direction exact and transfers read by a finite automaton (validated: 16/31, 88/171); smoothed spectral-radius solver (experimental) |
| `p2cert.py gpu\|export w0 h0 w1 h1 ...` | period-2 certificates on shaped thin windows: GPU solve, trust-region polish, rounding, slack-aware tree compression, Lean export (`CertP2C*`); `make_p2t_lean.py` writes `GolDensity/Period2Thin.lean` |
| `p2_export.py` | first version for equal 3 x h blocks (superseded by `p2cert.py`; its 36 MB tables were too large for Lean) |
| `p2_split.py split\|half FILE\|--reps` | stator/rotor test for period 2: can the rotor be split into two parts that each give, with the stator, a set of maximal degree 3 (then Elkies' theorem would give 1/2)? Five of the nine types of density-1/2 period-2 cycles split, four do not |
| `p2_critical.py w` | critical graphs of the period-2 cylinder problem (vertical period `w`): the column-pair edges on cycles of mean exactly 1/2; their walks are all density-1/2 orbits of vertical period `w` (growth rates of the components) |
| `p2_coboundary.py COLS ROWS` | tightness test: is there a certificate on the pair window that is tight on every pattern of every known density-1/2 orbit (tori ≤ 32 cells, plus cylinder orbits with `CYL=2,3,...`)? A linear system; inconsistency would prove c(W) > 1/2 |
| `p2_genuine_mass.py COLS ROWS` | splits the optimal period-2 pseudo-measure into genuine extremal patterns and glue, by type (static, complementary, mixed) |

Regeneration (from this directory):
```
python3 elkies_cert.py /tmp/ElkiesData.body
python3 cert813e.py /tmp/Cert813Data.body
python3 exact332.py 1e-6 31000000       # writes exact332.pkl
python3 cert332_dfs.py ../GolDensity/Certs 0 0
python3 m5_cert.py ../GolDensity/Certs
python3 m5_exact.py 1e-6 15000000 logs/m5_exact.pkl
python3 p2exact_cert.py ../GolDensity/Certs
python3 gcert_export.py act ../GolDensity/Certs
for a in 1 2 3 4; do python3 gcert_export.py cyl $a h ../GolDensity/Certs; done
for a in 1 2 3; do python3 gcert_export.py cyl $a v ../GolDensity/Certs; done
python3 transpose_cert.py 4 ../GolDensity/Certs
sh logs/twist_batch.sh                       # twisted vectors (plus 1x1 1xm1 1x2 2x1 1xm2 2xm1)
sh logs/st_batch.sh                          # the 25 space-time certificates
python3 ext/pk_gpu.py 0 0 3 3 3 && python3 pk_export.py 3 ../GolDensity/Certs 9 16
cd .. && python3 search/make_twist_lean.py 1x1 1xm1 1x2 2x1 1xm2 2xm1 1x3 3x1 1xm3 3xm1 2x2 2xm2 2x3 3x2 2xm3 3xm2
python3 search/make_pk_lean.py 3
```
(the `.body` outputs need the one-line Lean header found at the top of the corresponding
`GolDensity/Certs/*.lean` file).
