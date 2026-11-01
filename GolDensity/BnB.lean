import GolDensity.DFS

/-!
# Branch-and-bound certificate checking

The DFS checker of `GolDensity/DFS.lean` visits all `2^|W|` assignments of the window.
Constraints enter as penalty factors that are very negative where the constraint fails, so most
of those assignments are hopeless long before they are complete.  This file gives a
branch-and-bound variant: every decision tree is annotated with an upper bound on its values
(`MTree`), and a branch is closed as soon as the sum of the bounds of the current subtrees is at
most `c`.  Soundness only needs `eval ≤ top`.  The annotation is computed by `VTree.annotate`,
so existing `DCert` data can be checked without change (`BCert.ofDCert`).
-/

/-- A decision tree whose nodes carry an upper bound on the values below them. -/
inductive MTree where
  | leaf (v : ℤ)
  | node (m : ℤ) (f t : MTree)
  deriving Repr, Inhabited

namespace MTree

def top : MTree → ℤ
  | leaf v => v
  | node m _ _ => m

def ok : MTree → Bool
  | leaf _ => true
  | node m f t => decide (f.top ≤ m) && decide (t.top ≤ m) && f.ok && t.ok

def erase : MTree → VTree
  | leaf v => .leaf v
  | node _ f t => .node f.erase t.erase

theorem eval_le_top : ∀ (T : MTree), T.ok = true → ∀ l : List Bool, T.erase.eval l ≤ T.top
  | leaf v, _, l => by cases l <;> simp [erase, VTree.eval, top]
  | node m f t, h, l => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hf, ht⟩, hfo⟩, hto⟩ := h
    cases l with
    | nil => exact le_trans (eval_le_top f hfo []) (by simpa [top] using hf)
    | cons b bs =>
      cases b
      · exact le_trans (eval_le_top f hfo bs) (by simpa [top] using hf)
      · exact le_trans (eval_le_top t hto bs) (by simpa [top] using ht)

end MTree

namespace VTree

/-- Annotate every node with the maximum of the values below it. -/
def annotate : VTree → MTree
  | leaf v => .leaf v
  | node f t => .node (max f.annotate.top t.annotate.top) f.annotate t.annotate

theorem erase_annotate : ∀ T : VTree, T.annotate.erase = T
  | leaf _ => rfl
  | node f t => by simp [annotate, MTree.erase, erase_annotate f, erase_annotate t]

theorem ok_annotate : ∀ T : VTree, T.annotate.ok = true
  | leaf _ => rfl
  | node f t => by
    simp [annotate, MTree.ok, ok_annotate f, ok_annotate t, MTree.top]

end VTree

/-- Assign cell `k` the value `v` in an annotated factor state. -/
def mstep (k : ℕ) (v : Bool) : List ℕ × MTree → List ℕ × MTree
  | (i :: is, T) =>
    if i == k then
      (is, match T with
        | .node _ f t => cond v t f
        | .leaf x => .leaf x)
    else (i :: is, T)
  | ([], T) => ([], T)

def eraseF (p : List ℕ × MTree) : List ℕ × VTree := (p.1, p.2.erase)

theorem eraseF_mstep (k : ℕ) (v : Bool) (p : List ℕ × MTree) :
    eraseF (mstep k v p) = dstep k v (eraseF p) := by
  obtain ⟨sc, T⟩ := p
  cases sc with
  | nil => rfl
  | cons i is =>
    by_cases hik : i = k
    · subst hik
      cases T <;> cases v <;> simp [mstep, dstep, eraseF, MTree.erase]
    · have : (i == k) = false := by simpa using hik
      simp [mstep, dstep, eraseF, this]

theorem ok_mstep (k : ℕ) (v : Bool) (p : List ℕ × MTree) (h : p.2.ok = true) :
    (mstep k v p).2.ok = true := by
  obtain ⟨sc, T⟩ := p
  cases sc with
  | nil => exact h
  | cons i is =>
    by_cases hik : i = k
    · subst hik
      cases T with
      | leaf x => simp [mstep, MTree.ok]
      | node m f t =>
        simp only [MTree.ok, Bool.and_eq_true] at h
        cases v <;> simp [mstep, h.1.2, h.2]
    · have : (i == k) = false := by simpa using hik
      simpa [mstep, this] using h

def topSum (fs : List (List ℕ × MTree)) : ℤ := (fs.map (fun p => p.2.top)).sum

/-- `bdfs c n k fs`: all assignments of the cells `k, …, k+n-1` give factor sum `≤ c`; a branch
is closed as soon as the bounds of the current subtrees already sum to at most `c`. -/
def bdfs (c : ℤ) (n : ℕ) : ℕ → List (List ℕ × MTree) → Bool :=
  Nat.rec (motive := fun _ => ℕ → List (List ℕ × MTree) → Bool)
    (fun _ fs => decide (topSum fs ≤ c))
    (fun _ ih k fs => decide (topSum fs ≤ c) ||
      (ih (k + 1) (fs.map (mstep k false)) && ih (k + 1) (fs.map (mstep k true))))
    n

theorem bdfs_zero (c : ℤ) (k : ℕ) (fs : List (List ℕ × MTree)) :
    bdfs c 0 k fs = decide (topSum fs ≤ c) := rfl

theorem bdfs_succ (c : ℤ) (n k : ℕ) (fs : List (List ℕ × MTree)) :
    bdfs c (n + 1) k fs = (decide (topSum fs ≤ c) ||
      (bdfs c n (k + 1) (fs.map (mstep k false)) && bdfs c n (k + 1) (fs.map (mstep k true)))) :=
  rfl

theorem sum_le_topSum (fs : List (List ℕ × MTree)) (hok : ∀ p ∈ fs, p.2.ok = true)
    (b : ℕ → Bool) :
    ((fs.map eraseF).map (fun p => p.2.eval (p.1.map b))).sum ≤ topSum fs := by
  rw [List.map_map]
  unfold topSum
  apply List.sum_le_sum
  intro p hp
  exact MTree.eval_le_top p.2 (hok p hp) _

theorem map_eraseF_mstep (k : ℕ) (v : Bool) (fs : List (List ℕ × MTree)) :
    (fs.map (mstep k v)).map eraseF = (fs.map eraseF).map (dstep k v) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left (fun p _ => eraseF_mstep k v p)

theorem bdfs_sound (c : ℤ) : ∀ (n k : ℕ) (fs : List (List ℕ × MTree)),
    DInv k n (fs.map eraseF) → (∀ p ∈ fs, p.2.ok = true) → bdfs c n k fs = true →
    ∀ b : ℕ → Bool, ((fs.map eraseF).map (fun p => p.2.eval (p.1.map b))).sum ≤ c
  | 0, k, fs, _, hok, hd, b => by
    rw [bdfs_zero, decide_eq_true_eq] at hd
    exact le_trans (sum_le_topSum fs hok b) hd
  | n + 1, k, fs, hinv, hok, hd, b => by
    rw [bdfs_succ, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hd
    rcases hd with hd | hd
    · exact le_trans (sum_le_topSum fs hok b) hd
    · have key : ∀ v, b k = v → bdfs c n (k + 1) (fs.map (mstep k v)) = true →
          ((fs.map eraseF).map (fun p => p.2.eval (p.1.map b))).sum ≤ c := by
        intro v hv hdv
        have hinv' : DInv (k + 1) n ((fs.map (mstep k v)).map eraseF) := by
          rw [map_eraseF_mstep]; exact dstep_inv k n v _ hinv
        have hok' : ∀ p ∈ fs.map (mstep k v), p.2.ok = true := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact ok_mstep k v q (hok q hq)
        have := bdfs_sound c n (k + 1) _ hinv' hok' hdv b
        rw [map_eraseF_mstep, List.map_map, ← hv] at this
        simpa only [Function.comp_def, dstep_eval] using this
      cases hb : b k
      · exact key false hb hd.1
      · exact key true hb hd.2

/-- Apply a prefix assignment to the cells `k, k+1, …`. -/
def applyMPrefix : ℕ → List Bool → List (List ℕ × MTree) → List (List ℕ × MTree)
  | _, [], fs => fs
  | k, v :: vs, fs => applyMPrefix (k + 1) vs (fs.map (mstep k v))

/-- The search can be split into `2^r` independent runs, one per prefix assignment. -/
theorem bdfs_of_prefixes (c : ℤ) (n : ℕ) : ∀ (r k : ℕ) (fs : List (List ℕ × MTree)),
    (∀ l : List Bool, l.length = r → bdfs c n (k + r) (applyMPrefix k l fs) = true) →
    bdfs c (n + r) k fs = true
  | 0, k, fs, h => by simpa [applyMPrefix] using h [] rfl
  | r + 1, k, fs, h => by
    rw [show n + (r + 1) = (n + r) + 1 by omega, bdfs_succ, Bool.or_eq_true, Bool.and_eq_true]
    right
    constructor
    · refine bdfs_of_prefixes c n r (k + 1) _ (fun l hl => ?_)
      have := h (false :: l) (by simp [hl])
      simpa [applyMPrefix, show k + (r + 1) = k + 1 + r by omega] using this
    · refine bdfs_of_prefixes c n r (k + 1) _ (fun l hl => ?_)
      have := h (true :: l) (by simp [hl])
      simpa [applyMPrefix, show k + (r + 1) = k + 1 + r by omega] using this

/-! ## Certificates checked by branch and bound -/

/-- The certificate soundness argument of `DCert.sound`, from any proof of the factor bound. -/
theorem DCert.sound_of_bound (D : DCert) (h1 : D.checkStatic = true)
    (h2 : ∀ b : ℕ → Bool, (D.factors.map (fun p => p.2.eval (p.1.map b))).sum ≤ D.base.c) :
    D.base.Sound := by
  simp only [DCert.checkStatic, Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨⟨hV, hpen⟩, _⟩ := h1
  refine D.base.sound_of_idx hV (fun b hb => ?_)
  have hsum := h2 b
  simp only [DCert.factors, List.map_map, List.map_append, List.sum_append] at hsum
  have hpen0 : 0 ≤ ((D.pen.map Step.out).map (fun F => F.val b)).sum := by
    apply List.sum_nonneg
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨hk, hc⟩ := hpen s hs
    have := Step.check_sound hc b hb
    rw [List.isEmpty_iff.mp hk] at this
    simpa using this
  rw [← initFactors_sum]
  have e1 : (D.base.initFactors.map (fun F => F.val b)) =
      D.base.initFactors.map ((fun p => p.2.eval (p.1.map b)) ∘ fun F => (F.scope, F.tbl)) := rfl
  have e2 : ((D.pen.map Step.out).map (fun F => F.val b)) =
      (D.pen.map Step.out).map ((fun p => p.2.eval (p.1.map b)) ∘ fun F => (F.scope, F.tbl)) := rfl
  rw [e1]
  rw [e2, List.map_map] at hpen0
  simp only [Function.comp_def] at hsum hpen0 ⊢
  linarith

/-- The factors of a `DCert`, annotated with upper bounds. -/
def DCert.mfactors (D : DCert) : List (List ℕ × MTree) :=
  D.factors.map (fun p => (p.1, p.2.annotate))

theorem DCert.mfactors_erase (D : DCert) : D.mfactors.map eraseF = D.factors := by
  unfold DCert.mfactors
  rw [List.map_map]
  conv_rhs => rw [← List.map_id D.factors]
  exact List.map_congr_left (fun p _ => by simp [eraseF, VTree.erase_annotate])

theorem DCert.mfactors_ok (D : DCert) : ∀ p ∈ D.mfactors, p.2.ok = true := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact VTree.ok_annotate _

/-- Soundness of a `DCert` from a branch-and-bound run over its annotated factors. -/
theorem DCert.sound_bnb (D : DCert) (h1 : D.checkStatic = true)
    (h2 : bdfs D.base.c D.base.W.length 0 D.mfactors = true) : D.base.Sound := by
  refine D.sound_of_bound h1 (fun b => ?_)
  have hinv : DInv 0 D.base.W.length (D.mfactors.map eraseF) := by
    rw [D.mfactors_erase]
    simp only [DCert.checkStatic, Bool.and_eq_true, List.all_eq_true] at h1
    intro p hp
    have := h1.2 p hp
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1, fun i hi => ⟨Nat.zero_le _, by simpa using this.2 i hi⟩⟩
  have := bdfs_sound _ _ _ _ hinv D.mfactors_ok h2 b
  rwa [D.mfactors_erase] at this
