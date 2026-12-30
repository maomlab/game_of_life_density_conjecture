# Shards and contracts: how to cut the all-period strip program so that it fits in memory

## Prompt Opus 5.6 Extra Effort

Ok I've taken the above guidance and used it to develop and progress a new ROADMAP captured in (https://github.com/maomlab/game_of_life_density_conjecture, across multiple branches). The goal is the all periods density theorem, where the key obstruction is the table size, estimated to be 10–25 billion rows from the all-window tables, 40–100 billion from the smaller window sets and being able to fit it into memory. I'd like to revisit the ideas around sharding--breaking the problem into sub-problems that can be solved in parallel or sequentially and then combined. While this may increase the overall size of the problem and therefore the time cost, if it means it can fit in memory then it is at least possible to run. While I think the solve is not directly decomposable, is it possible to use a change of variables that makes it more decomposable? Or, changing the constriants to be more conservative so that when they are solved in distinct shards they can be combined back together?

Again, please summarize the guidance in a scholarly manuscript that provides credible references, clear definitions and context and precise conjectures and statements. Don't try to directly numerically explore or prove them here, as we have more compute resources with the main LLM coding model to tackle them. Here I just want to develop an updated roadmap of where we should guide our effort going forwards. Generate the manuscript as a pdf/latex document.~


###################

Guidance note, 30 December 2026 (20 pp., PDF + LaTeX delivered in chat). Written against commit `e6844e0` of `state-splitting-bnd5`. No linear program about Life was solved for it. Statements "proved here" have paper proofs, not reviewed, not in Lean.

## Answer to the question
- **Two memories, two answers.** The full row list (main memory, 17 bytes a row at the peak) splits exactly. The optimization (nearly tight rows on the card, 5-8 % of all, about 40 bytes each) does not split into independent parts, but may run with a much smaller set.
- **Settling by shards (Thm 4.1):** same least potential as without shards; c+1 rounds if the best walks cross shards at most c times. One shard in memory at a time.
- **Change of variables (Thm 5.1, "contracts"):** one copy of each number per role (read with + or -). Shards combine if every minus-copy <= every plus-copy, and the sum over the eight images of min_j f_j >= 0. Exact: the least constant is unchanged; the global constant is the worst shard's.
- **Frozen interface (Prop 5.3):** independent shards always fit together; loss at most 10 x the error of the frozen numbers. Good for finishing, checking and Lean, not for finding the interface.
- **Why turns stall and sums fail:** H.1 and I.4 explained. Rule: cut the rows, not the memory.
- **Core and cycles (Thm 6.1):** keep rows with a multiplier, add whole violated cycles, proximal term on the tables only (h free). Never stalls, finite, each repetition ends with a better certificate. Trades card memory for looks at the full list.
- **Choose rows by detour, not slack:** least total slack of a walk from the core through the row and back.
- **Pieces:** rows fall into dense source x target pieces (97,191 for 88.3 M rows); storing vertices instead of rows would take about 20 bytes a vertex, under 1.5 bytes a row.

## Seen in the solver code (`search/marked_work.py`)
- Rows are already files and already pass to the card in 36 consecutive portions; h is updated only at the end of a pass (21 passes in round 35). Reading portions from file and settling each while it is on the card are small changes.
- Two limits before 10^11 rows: vertices are numbered in 31 bits (ends at 3-5 x 10^10 rows); a look holds 20 bytes for every vertex on the card.
- What fills the 12 bytes beyond the 5-byte rows is not measured; up to 8 x 10^8 nearly tight rows are kept at 20 bytes each.

## Estimates (assumptions, not measurements)
| | 2.5e10 rows | 1e11 rows |
|---|---|---|
| main memory today | 425 GB | 1,700 GB |
| rows on disk: main memory / disk | 12-21 / 140-150 GB | 48-86 / 560-600 GB |
| one look at 2 GB/s, 21 passes | 25 min | 100 min |
| card, working set 5-8 % | 50-80 GB | 200-320 GB |
| card, working set 2 % | 20 GB | 80 GB |

So 2.5e10 rows need no cut of the optimization (one 96-141 GB card); 1e11 needs a working set of about 2 % or several cards in step.

## Plan K
- K.1 census of pieces; K.2 shard keys and the crossing number c; K.3 census of detours and fragments (G.1 of [SB])
- **K.4** core and shards on 61,871 windows with at most 5, 2, 1, 0.5 % of the rows on the card (most informative)
- **K.5** look with rows read from file, on round 35 (safest; first list what fills the 17 bytes)
- K.6 growth loop by shards; K.7 certificates as contract + shard files; K.8 two cards in step, only if K.4 fails; K.9 the run to 2.5e10, then further only if the value is below 5e-4 or still falls like R^-0.3
- Start K.3, K.4, K.5 together. Keep units 296 and 302 running.

## Not recommended
Independent shards without a contract; contracts improved by turns; sums of certificates by memory or window class; 10^5 or more tiny pieces with prices; pooled potentials.

## Open
How the number of looks grows as the working set shrinks (in small random examples it was very large at the minimum size). Whether the value on all windows reaches 0 at any finite size.