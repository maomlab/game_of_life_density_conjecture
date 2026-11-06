import GolDensity.Bitslice

/-! Threshold planes of the column-pair potentials for laminated configurations, 1 free row
between vstripes slabs (`search/laminated_lean.py 1 vstripes`): `lam1VT1` for pairs whose right column is
even, `lam1VT0` for odd; plane `a` holds the pairs with potential ≥ a + 1. -/

def lam1VP0_0 : List ℕ := [
  0x8888
]

def lam1VT0 : List ℕ := [Bitslice.assemble 16 lam1VP0_0]

def lam1VT1 : List ℕ := []

