import GolDensity.VPeriodSymBase
import GolDensity.VSymFast

/-!
# Vertical periods by orbit checks: the checks and the density bound

For a symmetric certificate (`GolDensity/VPeriodSymBase.lean`), the orbit check of every pair of
representatives (`orb`, the fast check `vchkF`) gives `live(M) + h(L, M) ≤ p + h(M, R)` on every
valid edge (`step`), hence density at most `1/2` (`density`).
-/

namespace VSym
open Bitslice

namespace SymData
variable (d : SymData)

/-- The orbit check of the pair of representatives `(i, j)`. -/
def orb (i j : ℕ) : Bool :=
  vchkF d.p d.lsOf (rsOf d.p (d.imgs j)) (d.rows j) (d.minv i) (d.rows i) (d.rep i)

variable {d} {n K : ℕ} (F : d.Facts n K)
include F

/-- **The step on representatives**, from the orbit checks. -/
theorem canon_step (horb : ∀ i < n, ∀ j < n, d.orb i j = true) {i L R : ℕ} (hi : i < n) (hL : L < 2 ^ (2 * d.p)) (hR : R < 2 ^ (2 * d.p))
    (he : edgeOK d.p L (d.rep i) R = true) :
    liveBits d.p (d.rep i) + d.h L (d.rep i) ≤ d.p + d.h (d.rep i) R := by
  obtain ⟨hj, hg2, hRe⟩ := F.tab R hR
  set j := d.cOf R
  set g2 := d.gOf R
  have himgs : (d.imgs j).length = 32 := by simp [imgs]
  have hRs : ∀ k < 2 * d.p, ∀ g < 32, ∀ L < 2 ^ (2 * d.p),
      ((rsOf d.p (d.imgs j)).getD k 0).testBit (2 ^ (2 * d.p) * g + L) =
        ((d.imgs j).getD g 0).testBit k :=
    fun k hk g hg L hL => testBit_rsOf himgs hk hg hL
  have hrows : ∀ a, (d.rows i).getD a 0 < 2 ^ 2 ^ (2 * d.p) := by
    intro a
    unfold rows
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hx : (d.pos.getD i [])[a]? with
    | none => simp
    | some l =>
      simp only [Option.map_some, Option.getD_some]
      exact ofPos_lt (F.pos_lt i l (List.mem_of_getElem? hx))
  have hLs : ∀ k < 2 * d.p, d.lsOf.getD k 0 = vmask (2 * d.p + 5) k := by
    intro k hk
    simp [lsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  have hRimg : (d.imgs j).getD g2 0 = R := by
    simp only [imgs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg2,
      Option.map_some, Option.getD_some]
    exact hRe
  have hMinv : (d.minv i).length = 32 := by simp [minv]
  have hsound := vchkF_sound F.hp (F.nested j hj) (F.nested i hi) hrows hLs
    (fun g => (d.imgs j).getD g 0) hRs hMinv (horb i hi j hj) hL hg2 (by rw [hRimg]; exact he)
  have hm : (d.minv i).getD g2 0 = d.sg (d.invOf g2) (d.rep i) := by
    simp [minv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg2]
  rw [hm] at hsound
  rw [h_rep F hi hL]
  exact hsound

/-- **The step on every valid edge.** -/
theorem step (horb : ∀ i < n, ∀ j < n, d.orb i j = true) (L M R : ℕ) (hL : L < 2 ^ (2 * d.p)) (hM : M < 2 ^ (2 * d.p))
    (hR : R < 2 ^ (2 * d.p)) (he : edgeOK d.p L M R = true) :
    liveBits d.p M + d.h L M ≤ d.p + d.h M R := by
  obtain ⟨hc, hg, hMe⟩ := F.tab M hM
  set c := d.cOf M
  set g := d.gOf M
  have hgi := F.inv_lt g hg
  have hM' : d.sg (d.invOf g) M = d.rep c := by rw [← hMe]; exact sg_inv_l F hg (rep_lt F hc)
  have he' : edgeOK d.p (d.sg (d.invOf g) L) (d.rep c) (d.sg (d.invOf g) R) = true := by
    rw [← hM', (edge_inv F hgi L M R).1]; exact he
  have hs := canon_step F horb hc (sg_lt _ _) (sg_lt _ _) he'
  have e1 : d.h L M = d.h (d.sg (d.invOf g) L) (d.rep c) := by
    rw [← h_inv F hg (sg_lt _ _) (rep_lt F hc), sg_inv_r F hg hL, hMe]
  have e2 : d.h M R = d.h (d.rep c) (d.sg (d.invOf g) R) := by
    rw [← h_inv F hg (rep_lt F hc) (sg_lt _ _), sg_inv_r F hg hR, hMe]
  have e3 : liveBits d.p M = liveBits d.p (d.rep c) := by
    rw [← hMe]; exact (edge_inv F hg 0 (d.rep c) 0).2
  rw [e1, e2, e3]
  exact hs

/-- **Density at most `1/2` for vertical period `p`** from a symmetric certificate. -/
theorem density (horb : ∀ i < n, ∀ j < n, d.orb i j = true) : DensBound2 (0, (d.p : ℤ)) (1 / 2) := by
  apply VBits.vperiod_density_le_half_of_pot F.hp d.h K
  · intro X Y
    unfold h rows
    exact le_trans (hcount_le _ _) (by rw [List.length_map]; exact F.len _)
  · exact fun L M R hL hM hR he => step F horb L M R hL hM hR he

end SymData
end VSym
