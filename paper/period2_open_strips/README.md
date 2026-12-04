
# Guidance for the Period 2 Open Strips

## Prompting Opus 5.5 with this prompt
Based on this analysis, I have had the main LLM make progress at developing evidence, conjectures, and proofs around these ideas. Please review the progress in https://github.com/maomlab/game_of_life_density_conjecture. Many of the lines of work involve scaling up checking different sorts of configurations of larger and larger sizes, but we're beginning to hit barriers in terms of how much compute we have available.

Now, please give guidance how best to proceed to make progress towards a proof of the period-2 density conjecture. If scaling the checking to larger configuration sizes will make progress towards a proof, then suggest strategies to more efficiently search, e.g. by developing structural/algebraic/geometric theorems that allow to consider fewer cases. We have already developed a number of tricks, but there may be strategies to develop. If the evidence is sufficient to formulate specific conjectures e.g. of stronger/more structured theorems that imply the main conjecture that are easier to prove, then provide guidance in how to proceed to prove these proofs. Reformulating the problem in another mathematical domain that provides new constraints and then transforming back like with langlands program and modular forms. If there are new connections to be developed more to e.g. statistical physics, entropy, and ground state characterization that may provide links  other bodies of research, including gauge theory then provide guidance there about how to proceed.

Please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.

########################
I'll start by pulling the latest repo to see what has changed since November 29.

The earlier clone isn't in this session, so I'll clone it fresh.

I have the current state of the repo. Before writing, I'll verify the key references the roadmap will lean on.

I have what I need from the repo and the literature. Now I'll write the roadmap manuscript, starting with the preamble and introduction.

Now the bibliography and the assembly into a single document.

The roadmap manuscript is ready as `period2_roadmap.pdf` and `period2_roadmap.tex` (31 pages, compiles cleanly). I also saved the `.tex` to this Project. It is based on the repo at commit `f1955a4` (3 December). I read the results there but did not re-run any computations, per your instructions.

My main recommendation is to stop scaling falsification and change the kind of argument. The case for this rests on three results proved in the manuscript:

- **Open strips are exact.** Take a vertical strip of width w, impose the period-2 rule on it, and let the two side columns be free. Define λ(w) as the largest average excess (stators minus dead cells) per row. Then density ≤ ½ + λ(w)/(2w) for every w, and the period-2 conjecture is *equivalent* to λ(w) = o(w).
  - λ is subadditive in w, and every exact value of λ(w) is already a theorem.
  - Cylinders and translation families don't have this exactness, because periodic sub-classes needn't converge to the true maximum.
- **One finite linear program can cover every width.** Suppose the strip potential is computed by a finite automaton reading each row left to right from the strip edge. Then whether it certifies a bounded λ(w) for *all* w is decided by one linear program whose size doesn't depend on w.
  - The edge of the strip gives the automaton a fixed starting point; a left-to-right scan of an infinite row in the plane has none.
- **Small automata reproduce the window barrier.** Automata that only remember the last few columns give exactly the window certificates already ruled out. So a working certificate needs genuine long-range memory, such as the phase of the dense strip it is in or the type of the last rotor cluster.

**What to run first.** Search for such an automaton by abstraction refinement. Whenever the linear program fails, its dual is a concrete "fake" showing which long-range information is missing, and that feature gets added to the automaton.
- Start on the A3 sector. Success there gives the A3 sector theorem for all widths without the 3×14 enumeration of ~3·10¹⁰ words.
- The Lean path needs only finite checks. The strip bound and a generic soundness theorem can be written now, before any certificate exists.

**Supporting programs:**
- **Rotor-free sets.** HB for rotor-free sets reduces exactly to a statement about a boundary layer of width 2. It has no density content, so a local rule (found and checked like the still-life rule) should be able to prove it. All density content therefore sits in sets containing rotors.
- **Pruning lemmas.** An exchange lemma for minimal maximizers gives new sound pruning clauses, for example no interior 2×2 dead block.
- **Violator size bound.** If the existing window linear program can be re-solved with its boundary constant at most ½, every HB violator must have more than about 3,600 cells. That would justify stopping all box searches.
- **Ground states.** Whether the ground-state window set is finite decides whether finite-memory certificates are plausible. The cheapest test is a targeted search for a density-½ configuration containing `0x09d4e`.

**Connections you asked about:**
- **Gauge theory.** HB is Gauss's law with a bounded field and has the shape of a Bogomolny bound; tight sets are the calibrated sets. Axial gauge (fixing the field by integrating from a boundary) explains why open strips are the right setting.
- **Non-linearity.** By a heuristic I argue but don't prove, the linear (Coulomb-gauge) construction fails on random ground states. This is the discrete counterpart of the Bourgain–Brezis theorem.
- **Statistical mechanics.** The automaton certificates are tropical matrix-product fixed points, so tropical tensor networks and corner transfer matrices connect directly.
- **"Langlands-style" transfer.** I haven't claimed anything of that depth. §7 instead gives a table of exact dictionaries, marking which ones bring genuinely new constraints and which only reformulate.

**Plan and caveats.** §9 lists the tasks with costs, stopping rules and a decision tree. If refinements keep growing, each tied to a dense strip not seen before, that is itself a finding: ground states aren't of finite type, and §7.5 gives the fallback routes.
- **Correction.** The previous note called HB's perimeter bound a form of hyperuniformity. In two dimensions that's inaccurate, and Remark 6.7 corrects it.
- **Needs checking.** The appendix proofs are mine. The exactness theorem (4.4) and the maximizing-measure proposition (6.2) use standard ergodic-theory tools and deserve a careful human read.
- **References.** I checked the newly added references against publisher, arXiv or OEIS records where I could. A few classic ones (Bogomolny, Harvey–Lawson, Creutz) are from memory and should be checked.

Sources:
- [Chu & Stuckey, maximum density still life (via OEIS A055397)](https://oeis.org/A055397)
- [Phuc & Torres, divergence-measure fields](https://www.math.purdue.edu/~torresm/pubs/Divergence-measure-fields.pdf)
- [Jeandel & Rao, An aperiodic set of 11 Wang tiles](https://arxiv.org/abs/1506.06492)
- [Lombardy & Mairesse (cites Krob 1994)](https://www.cambridge.org/core/journals/rairo-theoretical-informatics-and-applications/article/series-which-are-both-maxplus-and-minplus-rational-are-unambiguous/92AB14F2CABD713E6B596A8897200B7B)
- [Holsztynski & Slawny, Peierls condition](https://link.springer.com/article/10.1007/BF01609493)
- [Tadmor, hierarchical bounded solutions](https://arxiv.org/abs/1003.1525)
- [Bourgain & Brezis, Sur l'équation div u = f](https://www.numdam.org/item/CRMATH_2002__334_11_973_0)
- [Liu, Wang & Zhang, tropical tensor networks](https://link.aps.org/doi/10.1103/PhysRevLett.126.090506)
- [Generic tensor networks (SIAM J. Sci. Comput.)](https://par.nsf.gov/biblio/10458431)
- [Hochman & Meyerovitch](https://annals.math.princeton.edu/2010/171-3/p12)
- [Kawahara et al., frontier-based search](https://www.jstage.jst.go.jp/article/transfun/E100.A/9/E100.A_1773/_article/-char/en)
- [Henley, Coulomb phase](https://arxiv.org/pdf/0912.4531)
- [Formal verification of the empty hexagon number](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2024.35)
