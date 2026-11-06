import GolDensity.Bitslice

/-! Threshold planes of the column-pair potentials for laminated configurations, 1 free row
between hstripes slabs (`search/laminated_lean.py 1 hstripes`): `lam1HT1` for pairs whose right column is
even, `lam1HT0` for odd; plane `a` holds the pairs with potential ≥ a + 1. -/

def lam1HP0_0 : List ℕ := [
  0x8
]

def lam1HT0 : List ℕ := [Bitslice.assemble 16 lam1HP0_0]

def lam1HP1_0 : List ℕ := [
  0x8
]

def lam1HT1 : List ℕ := [Bitslice.assemble 16 lam1HP1_0]

