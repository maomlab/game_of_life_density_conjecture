# Lean: the 70 074 windows again, a hundred rows at a time (2027-01-01)

`StripRegular.B70074_density`: the same statement as `W70074_density` (`../lean-marked-70074`): an oscillator of any period whose windows lie in this set of 70 074 of the 94 592 has density at most 1/2.
Axioms: propext, Classical.choice, Quot.sound (`axioms.log`). **Not a new theorem; the point is the cost.** It is the first complete certificate in the form that tests all rows of a target at once
with a few operations on very large numbers (`GolDensity/StripBlocks.lean`, `GolDensity/StripRepeat.lean`, `GolDensity/StripLoad.lean`; ROADMAP I.3).

- Certificate: `../strip-marked-70074-exact` (417 262 130 rows, value exactly 0), exported by `search/marked_lean_export.py` with `BLOCKS=1 LETTERS=6e6 SBLOCK=512 WBLOCK=4 VLATER=1`.
- Unit `309`: 834 modules, none failed, **96 minutes on 20 cores, 32 core-hours** (unit `304`, row by row: 128). At most 15.1 GB a module.
- Where the time went (hours of modules): 485 modules of blocks 24.6, 128 of windows 1.5, 79 of states 1.3, 128 of ties 0.7, 12 of data 0.3. So 0.21 ms a row, all 20 cores of the node busy; the forecast from single modules had been 0.15.
- The files: 0.81 GB of data modules; the blocks are written by the unit itself (checksums of the exported files in `files.sha256.gz`).
