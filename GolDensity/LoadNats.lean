import Lean

/-!
# Large numbers from a binary file

A certificate holds numbers of many kilobytes.  Written as text they are slow to read: the time for one numeral grows with the square of its length.  `load_nats "FILE"` reads them from a file next to the
source and adds, for each, the definition that the text `def NAME : ℕ := NUMBER` would add.  Nothing is trusted here: the definitions go through the kernel like any others, and the theorems about them
are checked by the kernel from the numbers that stand in the compiled module.

The file: for every number the length of its name and its own length in bytes (two 64-bit numbers, the lowest byte first), the name, the number (the lowest byte first), both filled up with zeros to a
multiple of 8 bytes.
-/

open Lean Elab Command

namespace LoadNats

/-- The 64-bit number at the place `i`. -/
def word (b : ByteArray) (i : Nat) : Nat := (b.extract i (i + 8)).toUInt64LE!.toNat

/-- The number whose bytes stand from `lo` up to `hi`, the lowest first; 8 divides `hi - lo`. -/
partial def number (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo + 8 then (if hi ≤ lo then 0 else word b lo)
  else
    let mid := lo + (hi - lo) / 16 * 8
    number b lo mid ||| number b mid hi <<< (8 * (mid - lo))

/-- The next multiple of 8. -/
def full (n : Nat) : Nat := (n + 7) / 8 * 8

/-- The file next to the source. -/
def file (s : String) : CommandElabM ByteArray := do
  IO.FS.readBinFile (((System.FilePath.mk (← getFileName)).parent.getD ".") / s)

elab "load_nats " s:str : command => do
  let b ← file s.getString
  let ns ← getCurrNamespace
  let mut i := 0
  while i < b.size do
    let n := word b i
    let m := word b (i + 8)
    let name := String.fromUTF8! (b.extract (i + 16) (i + 16 + n))
    let lo := i + 16 + full n
    let v := number b lo (lo + full m)
    liftCoreM <| addDecl <| .defnDecl
      { name := ns ++ Name.mkSimple name, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit v, hints := .regular 1, safety := .safe }
    i := lo + full m

end LoadNats
