
# Structure to exploit in strip-certificate LPs — roadmap summary (9 Dec 2026)


Ok I've taken the above guidance an used it to develop and progress a new ROADMAP captured in (https://github.com/maomlab/game_of_life_density_conjecture).

Based on this guidance, the main LLM agent has optimized the sector theorems to be more efficient. Im curious if there are other ways to consider to improve the optimization? Is there mathematical or geometric structure that can be exploited? 

Again, please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.

######################
Written against maomlab/game_of_life_density_conjecture at commit d0d72d7. The full manuscript (29 pp.) was delivered in chat as `period2_structure_roadmap.pdf/.tex`.

## Context
- **Lean:** sector theorems are proved for 69, 111, 123, 128, 134 and 144 classes. 18 of the 162 target classes remain.
- **LP speedups:**
  - SCC_ONLY (only edges on cycles) and SYM (generation swap × vertical flip; φ(vk, flip g) = −φ(k,g)) made the centre LP about 90× faster.
  - On D2 the LP went from 4.2 h to 41 min to 2 min.
- **Closed lines:**
  - S.1 carry-over repair: not local.
  - S.3 Moore minimization: loses η=0, with η = 4.8e-4.
  - S.4 pruning/memory split: no size gain.
  - S.7 asymmetric depths: lose η=0.
  - Reset skeleton: too large (1.25M states).
  - HiPO: does not run.
- **Binding constraint:** scale. The final A3 skeleton is expected at 10^6–10^7 states.

## Main claims (proofs in the appendix)
- **Empirical exponent:** LP time ∝ rows^α with α ≈ 2–2.3, so exact reductions compound.
- **Height theorem:** η* is the height above the origin of the mean-cycle polytope Q = conv{(δ_γ/|γ|, χ_γ/|γ|)}.
  - Refinement lifts Q; merging states projects it.
  - The S.3 failure was a "merge fake".
  - Margin-safe merging gives a certificate-preserving compression.
- **Colour refinement:** equitable partitions, a strict generalization of SYM.
  - The analytic centre is constant on the classes.
  - The tight set T is a union of row classes, so the reduction is exact for centre rounding.
- **Gauge lemma:** φ + df with f: K → R leaves the potential P unchanged, giving a (|K|−1)-dim lineality. Fix it on a spanning arborescence.
- **Exact graph reductions:**
  - Merge product vertices with identical futures (they differ only in the oldest column letter, with the same allowed-next set).
  - Series-reduce vertices of in-degree 1; tight sets correspond.
- **Working-set centre theorem:** if the centre of a row subset extends strictly to all cycle edges, its tight set equals the full T. This makes row generation safe.
- **IPM early identification:** Mehrotra–Ye, and the Tapia indicator (El-Bakry–Tapia–Zhang). Matrix-free IPM is the fallback, since N ⪯ 2(L_Π ⊕ L_Φ).
- **Necklace dichotomy:**
  - A band-mixture fake whose top and bottom row-pair processes agree is a combination of genuine doubly periodic configurations.
  - Otherwise a word of length ≤ 2L distinguishes top from bottom (Fine–Wilf), and a KMP automaton for that word removes the fake.
- **Localized refinement S ⋉_U A:** runs a definite word automaton only on the states the fake visits. This is the proposed alternative to global depth 5 for 0db6d.
- **Defect-cost bounds:**
  - Lower bound: κ ≥ min ratio cycle with the carried-over φ.
  - Upper bound: κ ≤ −val(x)/f_c(x) for any fake x.
  - Used for F.1 triage.
- **Lean:**
  - Level lemma (SCC levels): rational checks only on cycle edges.
  - Orbit-representative lemma: up to 4× fewer rational checks.

## Task IDs
- **X.1:** colour refinement.
- **X.2:** vertex merge and series reduction.
- **X.3:** gauge fixing.
- **X.4:** working-set centre LP.
- **X.5:** IPM early identification.
- **X.6:** matrix-free IPM, only if the final LP exceeds 48 h.
- **X.7:** fake-guided partial minimization.
- **R.1:** necklace test on 0db6d's fake.
- **R.2:** localized word refinement for 0db6d.
- **K.1:** κ triage.
- **L.a / L.b / L.c:** Lean level lemma, symmetry lemma, compression.

## Conjectures
- **Local memory suffices for A3:** S4 ⋉_U A_D carries η=0 for words of length ≤ 16.
- **Tight sets are inherited:** across consecutive unions, up to new-class cycles.

## Key references added
- Grohe–Kersting–Mladenov–Selman (ESA 2014).
- Bödi–Herr–Joswig (Math. Program. 2013).
- Mehrotra–Ye (1993).
- El-Bakry–Tapia–Zhang (SIAM Rev. 1994).
- Gondzio, matrix-free IPM (2012).
- Frangioni–Gentile (2004).
- Júdice et al. (2003).
- Fine–Wilf (1965).
- KMP (1977).
- Aho–Corasick (1975).
- Henzinger et al., lazy abstraction (2002).
- Megiddo (1979).
- Paige–Tarjan (1987).
- Buchholz–Kemper (2003).
