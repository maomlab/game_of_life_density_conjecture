import GolDensity.SpaceTime

/-!
# Space-time certificates whose transfers do not keep the window order

The branch-and-bound checker reads every factor's cells in window order.  A transfer contributes
two factors with the same table, `h` on the cells `pts + d` and `-h` on the cells `pts`, so both
index lists must be increasing.  For a primitive space-time vector `S` some window order makes
every translation monotone (`search/st_export.py`).  For a non-primitive one, such as
`S = (2, 0, 2)`, the classes modulo `S` form a group with torsion (`(1, 0, 1)` has order `2`), and
a transfer whose cells wrap around through `S` may reverse the order of some of its cells.

Here every factor is first *re-keyed*: its index list is sorted and its table is rebuilt so that
it reads its bits in the sorted order (`rekey`, `rekey_eval`).  The point-level soundness
statement `SCert.Sound` and hence `SCert.oscillator_density_le` are unchanged.
-/

namespace VTree

/-- The decision tree of depth `n` of a function of `n` booleans. -/
def ofFun : ℕ → (List Bool → ℤ) → VTree
  | 0, f => leaf (f [])
  | n + 1, f => node (ofFun n (fun l => f (false :: l))) (ofFun n (fun l => f (true :: l)))

theorem eval_ofFun : ∀ (n : ℕ) (f : List Bool → ℤ) (l : List Bool), l.length = n →
    (ofFun n f).eval l = f l
  | 0, f, [], _ => rfl
  | n + 1, f, b :: bs, h => by
    have h' : bs.length = n := by simpa using h
    cases b <;> simp [ofFun, eval, eval_ofFun n _ bs h']

end VTree

/-- Sort the index list of a factor and permute its table to match. -/
def rekey (p : List ℕ × VTree) : List ℕ × VTree :=
  if sortedLt p.1 then p
  else
    let s := p.1.insertionSort (· ≤ ·)
    (s, VTree.ofFun s.length (fun l => p.2.eval (p.1.map (fun i => l.getD (s.idxOf i) false))))

theorem getD_map_idxOf (s : List ℕ) (b : ℕ → Bool) {i : ℕ} (hi : i ∈ s) :
    (s.map b).getD (s.idxOf i) false = b i := by
  have hlt : s.idxOf i < s.length := List.idxOf_lt_length_of_mem hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
  simp [List.getElem_idxOf hlt]

theorem rekey_eval (p : List ℕ × VTree) (b : ℕ → Bool) :
    (rekey p).2.eval ((rekey p).1.map b) = p.2.eval (p.1.map b) := by
  unfold rekey
  split
  · rfl
  · simp only
    rw [VTree.eval_ofFun _ _ _ (by simp)]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact getD_map_idxOf _ b ((List.perm_insertionSort _ _).mem_iff.mpr hi)

/-- The factors of a space-time certificate, re-keyed. -/
def SCert.factorsR (G : SCert) : List (List ℕ × VTree) := G.factors.map rekey

def SCert.checkStaticR (G : SCert) : Bool :=
  G.base.validT G.S && G.pen.all (fun st => st.kids.isEmpty && st.check G.base) &&
  G.factorsR.all (fun p => sortedLt p.1 && p.1.all (fun i => decide (i < G.base.W.length)))

def SCert.mfactorsR (G : SCert) : List (List ℕ × MTree) :=
  G.factorsR.map (fun p => (p.1, p.2.annotate))

theorem SCert.mfactorsR_erase (G : SCert) : G.mfactorsR.map eraseF = G.factorsR := by
  unfold SCert.mfactorsR
  rw [List.map_map]
  conv_rhs => rw [← List.map_id G.factorsR]
  exact List.map_congr_left (fun p _ => by simp [eraseF, VTree.erase_annotate])

theorem SCert.mfactorsR_ok (G : SCert) : ∀ p ∈ G.mfactorsR, p.2.ok = true := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact VTree.ok_annotate _

/-- **Soundness of a branch-and-bound check with re-keyed factors.** -/
theorem SCert.soundR (G : SCert) (h1 : G.checkStaticR = true)
    (h2 : bdfs G.base.c G.base.W.length 0 G.mfactorsR = true) : G.Sound := by
  intro z hz hcons
  have h1' := h1
  simp only [SCert.checkStaticR, Bool.and_eq_true, List.all_eq_true] at h1'
  obtain ⟨⟨hV, hpen⟩, hscope⟩ := h1'
  have hV' := hV
  simp only [Cert.validT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hV'
  obtain ⟨⟨⟨_, horig⟩, hconsV⟩, hterms⟩ := hV'
  set b := winPat G.base.W z with hb
  have hidx : ∀ K ∈ G.base.cons, K.holdsIdx b = true := fun K hK =>
    (LCon.holdsIdx_eqT G.S (hconsV K hK) z hz).trans (hcons K hK)
  have hinv : DInv 0 G.base.W.length (G.mfactorsR.map eraseF) := by
    rw [G.mfactorsR_erase]
    intro p hp
    have := hscope p hp
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, fun i hi => ⟨Nat.zero_le _, by simpa using this.2 i hi⟩⟩
  have hsum := bdfs_sound _ _ _ _ hinv G.mfactorsR_ok h2 b
  rw [G.mfactorsR_erase] at hsum
  have hre : G.factorsR.map (fun p => p.2.eval (p.1.map b)) =
      G.factors.map (fun p => p.2.eval (p.1.map b)) := by
    unfold SCert.factorsR
    rw [List.map_map]
    exact List.map_congr_left (fun p _ => rekey_eval p b)
  rw [hre] at hsum
  simp only [SCert.factors, List.map_map, List.map_append, List.sum_append] at hsum
  have hpen0 : 0 ≤ ((G.pen.map Step.out).map (fun F => F.val b)).sum := by
    apply List.sum_nonneg
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨st, hst, rfl⟩ := hx
    obtain ⟨hk, hc⟩ := hpen st hst
    have := Step.check_sound hc b hidx
    rw [List.isEmpty_iff.mp hk] at this
    simpa using this
  have hinit := initFactors_sum G.base b
  have e1 : (G.base.initFactors.map (fun F => F.val b)) =
      G.base.initFactors.map ((fun p => p.2.eval (p.1.map b)) ∘ fun F => (F.scope, F.tbl)) := rfl
  have e3 : ((G.pen.map Step.out).map (fun F => F.val b)) =
      (G.pen.map Step.out).map ((fun p => p.2.eval (p.1.map b)) ∘ fun F => (F.scope, F.tbl)) := rfl
  rw [e1] at hinit
  rw [e3, List.map_map] at hpen0
  have horig' : b G.base.iorig = z 0 := getD_map_of_getElem? horig
  have hdelta : G.base.terms.map (fun T => T.deltaIdx b) =
      G.base.terms.map (fun T => T.deltaPt z) :=
    List.map_congr_left (fun T hT => Term.deltaIdx_eqT G.S (hterms T hT) z hz)
  rw [horig', hdelta] at hinit
  simp only [Function.comp_def] at hsum hpen0 hinit
  linarith
