# Which simple ties in time cannot prove the conjecture? (ROADMAP G.8)

A tie Θ(x, F(x)) − Θ(F(x), F(F(x))) cancels over the generations of an oscillator. If for some Θ the mean of e = x + F(x) − 1 + Θ(x, F(x)) − Θ(F(x), F(F(x))) is at most 0 on every configuration, the conjecture follows.
A family of ties (Θ depends on a few features only) is **refuted** by weights w ≥ 0 of sum 1 on real patterns with Σ w·d = 0, d the change of the features' frequencies: then for every Θ of the family one of the
patterns has a mean of at least Σ w·c. This says nothing against ties with more features.

| family | Θ depends on | result |
|---|---|---|
| `cells` | the centre cell in x and in F(x) | **refuted**: 4 patterns on 9 × 9, 12 × 12 and 9 × 14, mean ≥ 34/789 = 0.0431 for every Θ (`cells.json`) |
| `x` | the centre cell and the number of its live neighbours in x: 18 numbers | **refuted**, barely: 14 patterns on 4 × 5 to 10 × 12 (some on tori that close with a shift, written out on plain ones), mean ≥ 3/16153 = 0.00019 for every Θ (`x.json`) |

Found by `search/tie_real.py` (annealing on a GPU and an LP by turns), made exact and checked by `search/tie_refute.py`, in rational numbers with its own Life rule: `python3 search/tie_refute.py check results/tie-families/*.json`.

The family `x` survived eight rounds of annealing on tori up to 14 × 14. It fell to an LP by turns with **every** configuration on 68 small tori (`csrc/tie_small.c`, up to 30 cells) and annealing (`search/tie_cut.py`, log in `x.log`):
18 corrections from the small tori, then 472 new patterns on 10 × 10. Annealing alone is a weak test of a tie.

## Families that survive (2026-12-30; evidence, not proof)

`search/tie_cut_all.py`: complete enumeration (`csrc/tie_all.c`) of every torus R × C with 9 to 28 cells, R, C from 3 to 10, closing with every shift, by turns with an LP for the tie and annealing on larger tori (8 192 runs each).

| family | what Θ sees | state |
|---|---|---|
| full | the 3 × 3 block of x and of F(x), as every table of the programme uses it | one correction of 0.009, then nothing above 0 on the small tori nor by annealing on 12 larger ones, 9 × 9 to 20 × 20 (`logs/full.log`) |
| `block` | the 3 × 3 block of x alone, up to the eight symmetries: 102 numbers | 43 corrections, then nothing on the small tori; annealing on larger ones stopped part of the way (`logs/block.log`); later, with more corrections, a choice that holds for vertical periods 3 to 7 at any length, up to 10⁻⁵ (`results/tie-cylinders`) |
