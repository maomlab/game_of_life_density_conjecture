import Mathlib

/-!
# The gadget table of the dimer encoding (height-function note, Thm. `thm:dimer`, Table `tab:gadgets`)

The local part of the dimer encoding of saturated orientations, as a finite check.

A cell has four ports `W = 0, N = 1, E = 2, S = 3`. Stators and dead cells also have an internal
vertex `u = 4`. The gadgets are:
* rotor: the 4-cycle `W N E S W`;
* stator: the edges `WN, WS, Wu, Eu`;
* dead cell: the edges `WN, NE, Nu, Su`.

With bits `b_p` relative to the east/south reference orientation and the flip set `F = {W, S}`,
port `p` is external (matched to its connector) iff `b_p xor [p ∈ F]`. This file proves:
* the number of perfect matchings of a gadget with its external ports removed is the weight of
  Table `tab:gadgets`. That weight is nonzero exactly when the cell is saturated,
  `b_E + b_S - b_W - b_N = cap - 2`, and it equals 2 only for a rotor in the alternating pattern
  `(1,0,0,1)` (`gadget_table`, `gadget_pos_iff`);
* each gadget edge joins a black vertex to a white one, the colouring of part (a) of the theorem
  (`gadget_bipartite`);
* the rotor weights satisfy the free-fermion condition (`rotor_free_fermion`).

The global statement (matchings of the whole graph correspond to saturated orientations with
these multiplicities) is the product of these local counts over the cells. It is not formalized
here: it needs the connector bookkeeping of the torus.
-/

namespace GolDensity.Gadget

/-- The three cell types of a period-2 configuration. -/
inductive CellType
  | rotor
  | stator
  | dead
  deriving DecidableEq

/-- Gadget edges on the vertices `W = 0, N = 1, E = 2, S = 3, u = 4`. -/
def edges : CellType → List (ℕ × ℕ)
  | .rotor => [(0, 1), (1, 2), (2, 3), (3, 0)]
  | .stator => [(0, 1), (0, 3), (0, 4), (2, 4)]
  | .dead => [(0, 1), (1, 2), (1, 4), (3, 4)]

/-- The capacity (`cp`): stators 1, rotors 2, dead cells 3. -/
def cap : CellType → ℤ
  | .rotor => 2
  | .stator => 1
  | .dead => 3

/-- The bits `(b_W, b_N, b_E, b_S)` as a function of the port. -/
def bit (bW bN bE bS : Bool) : ℕ → Bool
  | 0 => bW
  | 1 => bN
  | 2 => bE
  | _ => bS

/-- Port `p` is external (matched to its connector) iff `b_p xor [p ∈ {W, S}]`. -/
def external (bW bN bE bS : Bool) (p : ℕ) : Bool :=
  xor (bit bW bN bE bS p) (p == 0 || p == 3)

/-- The vertices left in the gadget: the non-external ports, and `u` for stators and dead cells. -/
def remaining (t : CellType) (bW bN bE bS : Bool) : List ℕ :=
  ([0, 1, 2, 3].filter fun p => !external bW bN bE bS p) ++ (if t = .rotor then [] else [4])

/-- A set of edges is a perfect matching of the vertex list `R`: every edge lies inside `R`, and
every vertex of `R` is covered exactly once. -/
def isPM (R : List ℕ) (M : List (ℕ × ℕ)) : Bool :=
  M.all (fun e => R.contains e.1 && R.contains e.2) &&
    R.all fun v => (M.filter fun e => e.1 == v || e.2 == v).length == 1

/-- The number of perfect matchings of the gadget of type `t` with its external ports removed. -/
def pmCount (t : CellType) (bW bN bE bS : Bool) : ℕ :=
  ((edges t).sublists.filter (isPM (remaining t bW bN bE bS))).length

/-- The in-degree in terms of the bits: `indeg = 2 - b_W - b_N + b_E + b_S`. -/
def indeg (bW bN bE bS : Bool) : ℤ :=
  2 - bW.toNat - bN.toNat + bE.toNat + bS.toNat

/-- Table `tab:gadgets`: weight 0 unless saturated; 2 for a rotor in the pattern `(1,0,0,1)`;
1 otherwise. -/
def weight (t : CellType) (bW bN bE bS : Bool) : ℕ :=
  if indeg bW bN bE bS = cap t then
    (if t = .rotor ∧ bW = true ∧ bN = false ∧ bE = false ∧ bS = true then 2 else 1)
  else 0

theorem gadget_table_rotor (bW bN bE bS : Bool) :
    pmCount .rotor bW bN bE bS = weight .rotor bW bN bE bS := by
  revert bW bN bE bS; decide

theorem gadget_table_stator (bW bN bE bS : Bool) :
    pmCount .stator bW bN bE bS = weight .stator bW bN bE bS := by
  revert bW bN bE bS; decide

theorem gadget_table_dead (bW bN bE bS : Bool) :
    pmCount .dead bW bN bE bS = weight .dead bW bN bE bS := by
  revert bW bN bE bS; decide

/-- **The gadget table.** The number of perfect matchings of each gadget with its external ports
removed is the weight of Table `tab:gadgets`. -/
theorem gadget_table (t : CellType) (bW bN bE bS : Bool) :
    pmCount t bW bN bE bS = weight t bW bN bE bS := by
  cases t
  · exact gadget_table_rotor bW bN bE bS
  · exact gadget_table_stator bW bN bE bS
  · exact gadget_table_dead bW bN bE bS

/-- A gadget has a perfect matching exactly when the cell is saturated (`indeg = cp`). -/
theorem gadget_pos_iff (t : CellType) (bW bN bE bS : Bool) :
    0 < pmCount t bW bN bE bS ↔ indeg bW bN bE bS = cap t := by
  rw [gadget_table]
  unfold weight
  split_ifs <;> simp_all

/-- At most two matchings, and two only for a rotor in the pattern `(1,0,0,1)`. -/
theorem gadget_two_iff (t : CellType) (bW bN bE bS : Bool) :
    pmCount t bW bN bE bS = 2 ↔
      (t = .rotor ∧ bW = true ∧ bN = false ∧ bE = false ∧ bS = true) := by
  rw [gadget_table]
  cases t <;> revert bW bN bE bS <;> decide

/-- The free-fermion condition for the rotor weights: `w(0000) w(1111) + w(1010) w(0101)`
`= w(1001) w(0110)`. -/
theorem rotor_free_fermion :
    weight .rotor false false false false * weight .rotor true true true true +
      weight .rotor true false true false * weight .rotor false true false true =
      weight .rotor true false false true * weight .rotor false true true false := by
  decide

/-- Colour of a gadget vertex: `true` = black. `W`, `E` and the internal vertex of a dead cell are
black; `N`, `S` and the internal vertex of a stator are white. -/
def black (t : CellType) (v : ℕ) : Bool :=
  v == 0 || v == 2 || (v == 4 && t = .dead)

/-- Part (a), locally: every gadget edge joins a black vertex to a white one. -/
theorem gadget_bipartite (t : CellType) :
    (edges t).all (fun e => black t e.1 != black t e.2) = true := by
  cases t <;> decide

end GolDensity.Gadget
