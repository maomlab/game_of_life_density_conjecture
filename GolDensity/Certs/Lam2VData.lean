import GolDensity.Bitslice

/-! Threshold planes of the column-pair potentials for laminated configurations, 2 free rows
between vstripes slabs (`search/laminated_lean.py 2 vstripes`): `lam2VT1` for pairs whose right column is
even, `lam2VT0` for odd; plane `a` holds the pairs with potential ≥ a + 1. -/

def lam2VP0_0 : List ℕ := [
  0x8000000000000000800000000000000080008000800080008000
]

def lam2VP0_1 : List ℕ := [
  0x8000000000000000800000000000000080008000800080008000
]

def lam2VT0 : List ℕ := [Bitslice.assemble 256 lam2VP0_0, Bitslice.assemble 256 lam2VP0_1]

def lam2VP1_0 : List ℕ := [
  0x8000
]

def lam2VP1_1 : List ℕ := [
  0x8000
]

def lam2VT1 : List ℕ := [Bitslice.assemble 256 lam2VP1_0, Bitslice.assemble 256 lam2VP1_1]

