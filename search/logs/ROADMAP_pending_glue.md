<!-- Pending ROADMAP entries (written while ROADMAP.md was open in an editor); merge and delete. -->

* **Fake glue does not cluster: each occurrence costs at least one live cell**
  (`search/p2_glue_cluster.py 3 3 52` with `FAKE=1 NS=40,...,52 DMAX=6`,
  `logs/p2_glue_cluster_33_fake.log`; all 998 tori with 40 ≤ N ≤ 52, every count exact). For each
  deficit d ≤ 6, the largest number of windows equal to one of the 8 glue patterns of the 20/39
  vertex in a period-2 orbit. The 8 patterns are closed under the phase swap, so fake windows come
  in pairs (one occurrence = one position, both phase orders).
  - One occurrence: smallest deficit 2 (N = 48, 50, 52), 3 (N = 45, 47, 49, 51), 4 (N = 40, 46);
    none within deficit 6 for N = 41–44.
  - Two occurrences: deficit 4 (N = 40, ⟨(5,0),(0,8)⟩), 6 (N = 48, 50 on several lattices), and
    2 on the 5×10 torus (N = 50). That orbit is invariant under the glide reflection
    (i, j) ↦ (3 − i, j + 5), which exchanges the two occurrences: on the quotient Klein bottle
    (25 cells, not among the tori searched) it is one occurrence at deficit 1. Its two phases are
    mirror images, x_t(i, −j) = x_{t+1}(i, j).
  - Never more than two occurrences up to deficit 6.
  So the costs add up (superadditive on most lattices): every orbit found has density
  ≤ 1/2 − φ_fake/2, against density 1/2 + φ/4 credited to the same windows by the 3×3 relaxation.
  The fake vertex is fake because its glue is spread at frequency 2/39 at zero cost, while each real
  occurrence costs a cell. Solver notes: anchoring one counted window at the origin (translations
  and the time shift act transitively on the 2N windows) is essential; plain existence at deficit
  ≤ d is the max-density problem on the torus and is much harder for SAT.
* **The glue threshold of the relaxation shrinks with the window**
  (`search/p2_glue_tradeoff.py 3 4 thresh`, `logs/p2_glue_threshold_34.log`). λ* = smallest λ with
  max (density − λ φ_glue) = 1/2, by Newton on this convex piecewise-linear function (3 LP solves,
  about 1 CPU-h): **3×3: 1/4; 3×4: 3/40** (value at λ = 0.075 is 1/2 to 1e-8). So on 3×4 windows
  density ≤ 1/2 + (3/40) φ_glue. 4×3 is the transpose and has the same λ*. In the families the
  real coefficient is negative (−1/56 … −1/14, G6); λ* > 0 as long as the LP value exceeds 1/2.
