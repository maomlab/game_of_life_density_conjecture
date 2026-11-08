

/-!
# Binary search trees for certificate tables

`KT` maps natural-number keys to integers (missing keys give `0`); `KTT` maps keys to `KT`
sub-tables (missing keys give the empty table).  Lookups compare keys with `Nat` order, which the
kernel evaluates with GMP, so a balanced tree of `n` entries costs about `log₂ n` comparisons.
-/

namespace ThinCoupled

inductive KT where
  | nil : KT
  | node (k : Nat) (v : Int) (l r : KT) : KT

def KT.find : KT → Nat → Int
  | .nil, _ => 0
  | .node k v l r, q => if q < k then l.find q else if k < q then r.find q else v

inductive KTT where
  | nil : KTT
  | node (k : Nat) (t : KT) (l r : KTT) : KTT

def KTT.findT : KTT → Nat → KT
  | .nil, _ => .nil
  | .node k t l r, q => if q < k then l.findT q else if k < q then r.findT q else t

end ThinCoupled
