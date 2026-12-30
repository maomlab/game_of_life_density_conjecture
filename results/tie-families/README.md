# Which simple ties in time cannot prove the conjecture? (ROADMAP G.8)

A tie Θ(x, F(x)) − Θ(F(x), F(F(x))) cancels over the generations of an oscillator. If for some Θ the mean of e = x + F(x) − 1 + Θ(x, F(x)) − Θ(F(x), F(F(x))) is at most 0 on every configuration, the conjecture follows.
A family of ties (Θ depends on a few features only) is **refuted** by weights w ≥ 0 of sum 1 on real patterns with Σ w·d = 0, d the change of the features' frequencies: then for every Θ of the family one of the
patterns has a mean of at least Σ w·c. This says nothing against ties with more features.

| family | Θ depends on | result |
|---|---|---|
| `cells` | the centre cell in x and in F(x) | **refuted**: 4 patterns on 9 × 9, 12 × 12 and 9 × 14, mean ≥ 34/789 = 0.0431 for every Θ (`cells.json`) |

Found by `search/tie_real.py` (annealing on a GPU and an LP by turns), made exact and checked by `search/tie_refute.py`, in rational numbers with its own Life rule: `python3 search/tie_refute.py check results/tie-families/cells.json`.
