# Saturated HB orientations as dimer covers of a planar bipartite graph

Encoding (cells of a period-2 configuration; S = stator, R = rotor, D = dead):

- Bit b_e = 1 iff grid edge e is reversed relative to the reference orientation (east / south).
  Saturated in-degree c (S: 1, R: 2, D: 3) means b_E + b_S - b_W - b_N = c - 2.
- Each cell gets a gadget on ports W, N, E, S (clockwise); a port is "external" iff
  b XOR [port in {W, S}].
  - rotor:  4-cycle W-N-E-S-W
  - stator: edges W-N, W-S, W-u, E-u   (one internal node u)
  - dead:   edges W-N, N-E, N-u, S-u   (one internal node u)
- Each grid edge becomes one middle node joined to the two facing ports (a NOT gate).

Facts checked here (not proofs):
- `gadget_search.py`: all planar gadgets with ports in cyclic order and <= 2 internal nodes;
  14 flip sets admit gadgets for all three cell types; {W, S} gives the 4-cycle rotor.
- `run_check3.py` (and `global_check.py`, `fast_orient.py`): on tori, the number of perfect
  matchings equals the weighted number of saturated orientations (rotor weights: one alternating
  configuration 2, all others 1, i.e. free-fermion: c1 c2 = a1 a2 + b1 b2), including HB-violating
  patterns (both 0) and tight ones. 137 patterns, 0 mismatches.
- `structure_check.py`: on 200 random grids, the box graph is planar, the torus graph is
  bipartite, and #white - #black = #S - #D (stators and dead cells are colour defects).

Run: `python3 run_check3.py`, `python3 structure_check.py`, `python3 gadget_search.py`.
