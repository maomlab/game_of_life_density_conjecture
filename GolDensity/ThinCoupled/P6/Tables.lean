import GolDensity.ThinCoupled.Proto6Density
import GolDensity.ThinCoupled.P6.HP0
import GolDensity.ThinCoupled.P6.HP1
import GolDensity.ThinCoupled.P6.HP2
import GolDensity.ThinCoupled.P6.HP3
import GolDensity.ThinCoupled.P6.HP4
import GolDensity.ThinCoupled.P6.HP5
import GolDensity.ThinCoupled.P6.HP6
import GolDensity.ThinCoupled.P6.HP7
import GolDensity.ThinCoupled.P6.HP8
import GolDensity.ThinCoupled.P6.HP9
import GolDensity.ThinCoupled.P6.HP10
import GolDensity.ThinCoupled.P6.HP11
import GolDensity.ThinCoupled.P6.HP12
import GolDensity.ThinCoupled.P6.HP13
import GolDensity.ThinCoupled.P6.HP14
import GolDensity.ThinCoupled.P6.HP15
import GolDensity.ThinCoupled.P6.HP16
import GolDensity.ThinCoupled.P6.VP0
import GolDensity.ThinCoupled.P6.VP1
import GolDensity.ThinCoupled.P6.VP2
import GolDensity.ThinCoupled.P6.VP3
import GolDensity.ThinCoupled.P6.VP4
import GolDensity.ThinCoupled.P6.VP5
import GolDensity.ThinCoupled.P6.VP6
import GolDensity.ThinCoupled.P6.VP7
import GolDensity.ThinCoupled.P6.VP8
import GolDensity.ThinCoupled.P6.VP9
import GolDensity.ThinCoupled.P6.VP10
import GolDensity.ThinCoupled.P6.VP11
import GolDensity.ThinCoupled.P6.VP12
import GolDensity.ThinCoupled.P6.VP13
import GolDensity.ThinCoupled.P6.VP14
import GolDensity.ThinCoupled.P6.VP15
import GolDensity.ThinCoupled.P6.VP16
import GolDensity.ThinCoupled.P6.ZP
import GolDensity.ThinCoupled.P6.Zt
import GolDensity.ThinCoupled.P6.SL

/-! Dispatch for the 3x6 certificate in packed prefix tables (search/thin_cert_lean2.py). -/

set_option maxRecDepth 100000

namespace ThinCoupled.P6
open ThinCoupled

noncomputable def HPT : KNT := (.node 8 HP8 (.node 4 HP4 (.node 2 HP2 (.node 1 HP1 (.node 0 HP0 .nil .nil) .nil) (.node 3 HP3 .nil .nil)) (.node 6 HP6 (.node 5 HP5 .nil .nil) (.node 7 HP7 .nil .nil))) (.node 13 HP13 (.node 11 HP11 (.node 10 HP10 (.node 9 HP9 .nil .nil) .nil) (.node 12 HP12 .nil .nil)) (.node 15 HP15 (.node 14 HP14 .nil .nil) (.node 16 HP16 .nil .nil))))
noncomputable def VPT : KNT := (.node 8 VP8 (.node 4 VP4 (.node 2 VP2 (.node 1 VP1 (.node 0 VP0 .nil .nil) .nil) (.node 3 VP3 .nil .nil)) (.node 6 VP6 (.node 5 VP5 .nil .nil) (.node 7 VP7 .nil .nil))) (.node 13 VP13 (.node 11 VP11 (.node 10 VP10 (.node 9 VP9 .nil .nil) .nil) (.node 12 VP12 .nil .nil)) (.node 15 VP15 (.node 14 VP14 .nil .nil) (.node 16 VP16 .nil .nil))))

noncomputable def HPf (p : ℕ) : ℕ := (HPT.findT (p % 17)).find p
noncomputable def VPf (p : ℕ) : ℕ := (VPT.findT (p % 17)).find p
noncomputable def ZPf (a b : ℕ) : ℕ := ZP.find (a * 64 + b)

/-- The certificate's potentials as functions of the interface keys. -/
noncomputable def hH (q : ℕ) : ℤ := slotZ (HPf (q % 2 ^ 20)) (q / 2 ^ 20)
noncomputable def hV (q : ℕ) : ℤ := slotZ (VPf (q % 2 ^ 24)) (q / 2 ^ 24)
noncomputable def zq (q : ℕ) : ℤ := Zt.find q
noncomputable def zrS (a b c : ℕ) : ℤ := slotZ (ZPf a b) c

/-- Successor masks of the allowed set (those of the 3x6 prototype: the same A2 windows). -/
noncomputable def msk (a b : ℕ) : ℕ := Int.toNat (Proto6.Mt.find (a * 64 + b))

/-- The allowed third rows after the rows `a, b`. -/
noncomputable def succ (a b : ℕ) : List ℕ := SLt.find (a * 64 + b)

def D : ℕ := 12582912
def Q : ℕ := 1048576
def cn : ℕ := 6373180

end ThinCoupled.P6
