import GolDensity.LoadNats
import GolDensity.StripRepeat

/-!
# Blocks from a binary file

`load_blocks "FILE"` adds the lists of blocks (`MPack.Blk`) that the file next to the source holds, as `load_nats` does for single numbers: the same definitions as from text, checked by the kernel, but
without the parser.  Written by `csrc/marked_blocks.c`.

The file is a row of 64-bit numbers, the lowest byte first.  For every list: the length of its name in bytes, the name filled up to a multiple of 8, the number of its blocks.  For every block its fields from
`ns` to `qs`, the number of the entries of `l`, and for each entry its first number, how many numbers follow, and these.  A number: its length in bytes, a multiple of 8, then the number.
-/

open Lean Elab Command

namespace LoadNats

/-- One number and the place after it. -/
def next (b : ByteArray) (i : Nat) : Nat × Nat :=
  let m := word b i
  (number b (i + 8) (i + 8 + m), i + 8 + m)

def nat : Expr := mkConst ``Nat
def nats : Expr := mkApp (mkConst ``List [0]) nat
def entry : Expr := mkApp2 (mkConst ``Prod [0, 0]) nat nats
def entries : Expr := mkApp (mkConst ``List [0]) entry
def blk : Expr := mkConst ``StripRegular.MPack.Blk
def natNil : Expr := mkApp (mkConst ``List.nil [0]) nat
def natCons : Expr := mkApp (mkConst ``List.cons [0]) nat
def entryNil : Expr := mkApp (mkConst ``List.nil [0]) entry
def entryCons : Expr := mkApp (mkConst ``List.cons [0]) entry
def entryMk : Expr := mkApp2 (mkConst ``Prod.mk [0, 0]) nat nats
def blkNil : Expr := mkApp (mkConst ``List.nil [0]) blk
def blkCons : Expr := mkApp (mkConst ``List.cons [0]) blk
def blkMk : Expr := mkConst ``StripRegular.MPack.Blk.mk

/-- `n` numbers from the place `i`. -/
def readNats (b : ByteArray) (i n : Nat) : Array Expr × Nat := Id.run do
  let mut out := Array.mkEmpty n
  let mut i := i
  for _ in [0:n] do
    let (v, j) := next b i
    out := out.push (mkRawNatLit v)
    i := j
  return (out, i)

def toList (nil cons : Expr) (x : Array Expr) : Expr := x.foldr (fun h t => mkApp2 cons h t) nil

/-- One block from the place `i`. -/
def readBlock (b : ByteArray) (i : Nat) : Expr × Nat := Id.run do
  let (fields, j) := readNats b i 16
  let mut i := j + 8
  let mut out := #[]
  for _ in [0:word b j] do
    let (u, j) := next b i
    let (x, k) := readNats b (j + 8) (word b j)
    out := out.push (mkApp2 entryMk (mkRawNatLit u) (toList natNil natCons x))
    i := k
  return (mkApp (mkAppN blkMk fields) (toList entryNil entryCons out), i)

elab "load_blocks " s:str : command => do
  let b ← file s.getString
  let ns ← getCurrNamespace
  let mut i := 0
  while i < b.size do
    let n := word b i
    let name := String.fromUTF8! (b.extract (i + 8) (i + 8 + n))
    let m := word b (i + 8 + full n)
    i := i + 16 + full n
    let mut out := Array.mkEmpty m
    for _ in [0:m] do
      let (r, j) := readBlock b i
      out := out.push r
      i := j
    liftCoreM <| addDecl <| .defnDecl
      { name := ns ++ Name.mkSimple name, levelParams := [], type := mkApp (mkConst ``List [0]) blk, value := toList blkNil blkCons out, hints := .regular 1, safety := .safe }

end LoadNats
