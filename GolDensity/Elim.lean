import GolDensity.Checker

/-!
# An elimination-based checker for certificates (Milestone M2, part 4)

Brute force over all `2^|W|` patterns is infeasible for larger windows.  Instead an
`ECert` supplies a *factor-graph proof* of the certificate inequality, as produced by variable
elimination in an external search program.  The objects are *factors*: a scope (list of window
indices) and a decision-tree table.  The initial factors are the terms of the certificate
inequality.  Each *step* supplies a list of factors `kids`, a list of constraints `cs`, a local
universe `U` and an output factor `out`, and the checker verifies, by enumerating the
`2^|U|` assignments of `U`, that

  `∑ kids ≤ out`   whenever the constraints `cs` hold.

Finally it checks that the kids of all steps together with a list of `roots` are a permutation
of the initial factors together with the outputs of all steps, and that the maxima of the roots
add up to at most `c`.  Summing all local inequalities then proves the certificate inequality,
by a purely algebraic telescoping argument (no acyclicity is needed).
-/

open Finset

namespace VTree

def neg : VTree → VTree
  | leaf v => leaf (-v)
  | node f t => node f.neg t.neg

theorem eval_neg : ∀ (T : VTree) (l : List Bool), T.neg.eval l = -T.eval l
  | leaf v, _ => rfl
  | node f t, [] => eval_neg f []
  | node f t, b :: bs => by cases b <;> simp [neg, eval, eval_neg f bs, eval_neg t bs]

/-- The largest value stored in a tree. -/
def maxv : VTree → ℤ
  | leaf v => v
  | node f t => max f.maxv t.maxv

theorem eval_le_maxv : ∀ (T : VTree) (l : List Bool), T.eval l ≤ T.maxv
  | leaf v, _ => le_rfl
  | node f t, [] => le_trans (eval_le_maxv f []) (le_max_left _ _)
  | node f t, b :: bs => by
    cases b
    · exact le_trans (eval_le_maxv f bs) (le_max_left _ _)
    · exact le_trans (eval_le_maxv t bs) (le_max_right _ _)

end VTree

structure Factor where
  scope : List ℕ
  tbl : VTree
  deriving Repr, DecidableEq

def Factor.val (F : Factor) (b : ℕ → Bool) : ℤ := F.tbl.eval (F.scope.map b)

theorem Factor.val_congr (F : Factor) {b b' : ℕ → Bool} (h : ∀ i ∈ F.scope, b i = b' i) :
    F.val b = F.val b' := by
  unfold Factor.val; rw [List.map_congr_left h]

/-- Window indices read by an index-level constraint. -/
def LCon.scope (K : LCon) : List ℕ :=
  match K.kind with
  | .deg _ => K.ib :: K.ivis
  | _ => K.ib :: K.inext :: K.ivis

theorem LCon.holdsIdx_congr (K : LCon) {b b' : ℕ → Bool} (h : ∀ i ∈ K.scope, b i = b' i) :
    K.holdsIdx b = K.holdsIdx b' := by
  unfold LCon.holdsIdx
  have hvis : K.ivis.map (fun i => bit (b i)) = K.ivis.map (fun i => bit (b' i)) := by
    refine List.map_congr_left (fun i hi => ?_)
    rw [h i (by unfold LCon.scope; cases K.kind <;> simp [hi])]
  have hb : b K.ib = b' K.ib := h _ (by unfold LCon.scope; cases K.kind <;> simp)
  rw [hvis, hb]
  cases hk : K.kind with
  | life =>
    have : b K.inext = b' K.inext := h _ (by unfold LCon.scope; rw [hk]; simp)
    rw [this]
  | deg m => rfl
  | lifeBack =>
    have : b K.inext = b' K.inext := h _ (by unfold LCon.scope; rw [hk]; simp)
    rw [this]

structure Step where
  U : List ℕ
  cs : List LCon
  kids : List Factor
  out : Factor
  deriving Repr

structure ECert where
  base : Cert
  steps : List Step
  roots : List Factor
  deriving Repr

/-- The initial factors: `den * P(0)` and `±h` for every term. -/
def Cert.initFactors (C : Cert) : List Factor :=
  ⟨[C.iorig], .node (.leaf 0) (.leaf C.den)⟩ ::
    C.terms.flatMap (fun T => [⟨T.i1, T.tbl⟩, ⟨T.i0, T.tbl.neg⟩])

def Step.localOK (s : Step) (P : ℕ) : Bool :=
  !(s.cs.all (fun K => K.holdsIdx (fun i => P.testBit (s.U.idxOf i)))) ||
    decide ((s.kids.map (fun F => F.val (fun i => P.testBit (s.U.idxOf i)))).sum ≤
      s.out.val (fun i => P.testBit (s.U.idxOf i)))

def Step.valid (C : Cert) (s : Step) : Bool :=
  s.kids.all (fun F => F.scope.all (fun i => s.U.contains i)) &&
  s.out.scope.all (fun i => s.U.contains i) &&
  s.cs.all (fun K => decide (K ∈ C.cons) && K.scope.all (fun i => s.U.contains i))

def Step.check (C : Cert) (s : Step) : Bool :=
  s.valid C && allBelow s.localOK (2 ^ s.U.length)

def ECert.check (E : ECert) : Bool :=
  E.base.valid && E.steps.all (Step.check E.base) &&
  (E.steps.flatMap Step.kids ++ E.roots).isPerm (E.base.initFactors ++ E.steps.map Step.out) &&
  decide ((E.roots.map (fun F => F.tbl.maxv)).sum ≤ E.base.c)

/-! ## Soundness -/

theorem testBit_idxOf (U : List ℕ) (b : ℕ → Bool) {i : ℕ} (hi : U.contains i = true) :
    (ofBits (U.map b)).testBit (U.idxOf i) = b i := by
  rw [testBit_ofBits]
  have hmem : i ∈ U := by simpa using hi
  have hlt : U.idxOf i < U.length := List.idxOf_lt_length_of_mem hmem
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
  simp [List.getElem_idxOf hlt]

/-- A checked step gives its local inequality for every global assignment satisfying the
constraints. -/
theorem Step.check_sound {C : Cert} {s : Step} (hs : s.check C = true) (b : ℕ → Bool)
    (hb : ∀ K ∈ C.cons, K.holdsIdx b = true) :
    (s.kids.map (fun F => F.val b)).sum ≤ s.out.val b := by
  simp only [Step.check, Bool.and_eq_true] at hs
  obtain ⟨hv, hall⟩ := hs
  simp only [Step.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hkids, hout⟩, hcs⟩ := hv
  set P := ofBits (s.U.map b)
  have hP : P < 2 ^ s.U.length := by simpa using ofBits_lt (s.U.map b)
  have hloc := allBelow_spec _ _ hall P hP
  simp only [Step.localOK, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false,
    Bool.not_eq_true, decide_eq_true_eq] at hloc
  rcases hloc with ⟨K, hK, hfalse⟩ | hineq
  · rw [LCon.holdsIdx_congr K (b' := b) (fun i hi => testBit_idxOf _ _ ((hcs K hK).2 i hi))]
      at hfalse
    rw [hb K (hcs K hK).1] at hfalse
    exact absurd hfalse (by simp)
  · rw [Factor.val_congr s.out (b' := b) (fun i hi => testBit_idxOf _ _ (hout i hi))] at hineq
    have : s.kids.map (fun F => F.val (fun i => P.testBit (s.U.idxOf i))) =
        s.kids.map (fun F => F.val b) :=
      List.map_congr_left (fun F hF =>
        Factor.val_congr F (fun i hi => testBit_idxOf _ _ (hkids F hF i hi)))
    rw [this] at hineq
    exact hineq

theorem sum_flatMap' {α : Type*} (l : List α) (f : α → List ℤ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem initFactors_sum (C : Cert) (b : ℕ → Bool) :
    (C.initFactors.map (fun F => F.val b)).sum =
      (C.den : ℤ) * (bit (b C.iorig) : ℤ) + (C.terms.map (fun T => T.deltaIdx b)).sum := by
  unfold Cert.initFactors
  rw [List.map_cons, List.sum_cons]
  congr 1
  · cases h : b C.iorig <;> simp [Factor.val, VTree.eval, h, bit]
  · rw [List.map_flatMap, sum_flatMap']
    congr 1
    refine List.map_congr_left (fun T _ => ?_)
    simp [Factor.val, Term.deltaIdx, VTree.eval_neg, sub_eq_add_neg]

/-- **Soundness of the elimination checker** (index level). -/
theorem ECert.check_sound_idx (E : ECert) (hE : E.check = true) (b : ℕ → Bool)
    (hb : ∀ K ∈ E.base.cons, K.holdsIdx b = true) :
    (E.base.den : ℤ) * (bit (b E.base.iorig) : ℤ) +
      (E.base.terms.map (fun T => T.deltaIdx b)).sum ≤ E.base.c := by
  simp only [ECert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hE
  obtain ⟨⟨⟨_, hsteps⟩, hperm⟩, hroots⟩ := hE
  rw [← initFactors_sum]
  set V : Factor → ℤ := fun F => F.val b
  have hperm' := (List.isPerm_iff.mp hperm).map V
  have hsum := hperm'.sum_eq
  simp only [List.map_append, List.sum_append, List.map_flatMap, sum_flatMap'] at hsum
  have hloc : (E.steps.map (fun s => (s.kids.map V).sum)).sum ≤
      ((E.steps.map Step.out).map V).sum := by
    rw [List.map_map]
    apply List.sum_le_sum
    intro s hs
    exact Step.check_sound (hsteps s hs) b hb
  have hr : (E.roots.map V).sum ≤ (E.roots.map (fun F => F.tbl.maxv)).sum := by
    apply List.sum_le_sum
    intro F _
    exact VTree.eval_le_maxv _ _
  linarith

/-- Index-level soundness implies point-level soundness. -/
theorem Cert.sound_of_idx (C : Cert) (hV : C.valid = true)
    (h : ∀ b : ℕ → Bool, (∀ K ∈ C.cons, K.holdsIdx b = true) →
      (C.den : ℤ) * (bit (b C.iorig) : ℤ) + (C.terms.map (fun T => T.deltaIdx b)).sum ≤ C.c) :
    C.Sound := by
  intro z hz
  have hval' := hV
  simp only [Cert.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval'
  obtain ⟨⟨⟨_, horig⟩, hcons⟩, hterms⟩ := hval'
  have h := h (fun i => (C.W.map z).getD i false) (fun K hK => by
    rw [LCon.holdsIdx_eq (hcons K hK)]; exact hz K hK)
  rw [getD_map_of_getElem? horig] at h
  have : C.terms.map (fun T => T.deltaIdx (fun i => (C.W.map z).getD i false)) =
      C.terms.map (fun T => T.deltaPt z) :=
    List.map_congr_left (fun T hT => Term.deltaIdx_eq (hterms T hT) z)
  rw [this] at h
  exact h

/-- **Soundness of the elimination checker.** -/
theorem ECert.sound (E : ECert) (hE : E.check = true) : E.base.Sound := by
  have hval : E.base.valid = true := by
    simp only [ECert.check, Bool.and_eq_true] at hE; exact hE.1.1.1
  exact E.base.sound_of_idx hval (fun b hb => E.check_sound_idx hE b hb)

theorem ECert.valid (E : ECert) (hE : E.check = true) : E.base.valid = true := by
  simp only [ECert.check, Bool.and_eq_true] at hE; exact hE.1.1.1
