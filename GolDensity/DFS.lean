import GolDensity.Elim

/-!
# A depth-first checker with simultaneous tree descent (Milestone M2, part 5)

For certificates whose terms overlap too much for variable elimination (e.g. the 3×3×2
space-time window) we enumerate all assignments of the window by depth-first search over the
cells `0, 1, …, n-1`.  Every factor is a decision tree keyed by its (strictly increasing)
scope, so at each DFS node every factor whose next scope cell is the current cell descends one
level.  A leaf of the DFS checks that the sum of the factor values is at most `c`.

Constraints are turned into *penalty factors*: a factor that is `≥ 0` whenever the
constraint holds (checked by a `Step` with no kids), and very negative otherwise.
-/

/-- Strictly increasing lists of naturals. -/
def sortedLt : List ℕ → Bool
  | a :: b :: l => decide (a < b) && sortedLt (b :: l)
  | _ => true

theorem sortedLt_tail {a : ℕ} {l : List ℕ} (h : sortedLt (a :: l) = true) : sortedLt l = true := by
  cases l with
  | nil => rfl
  | cons b l => simp only [sortedLt, Bool.and_eq_true] at h; exact h.2

theorem sortedLt_head_lt : ∀ {a : ℕ} {l : List ℕ}, sortedLt (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, x, hx => absurd hx (List.not_mem_nil)
  | a, b :: l, h, x, hx => by
    simp only [sortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (sortedLt_head_lt h.2 x hx)

/-- Assign cell `k` the value `v` in a factor state `(remaining scope, current subtree)`. -/
def dstep (k : ℕ) (v : Bool) : List ℕ × VTree → List ℕ × VTree
  | (i :: is, T) =>
    if i == k then
      (is, match T with
        | .node f t => cond v t f
        | .leaf x => .leaf x)
    else (i :: is, T)
  | ([], T) => ([], T)

def leafSum (fs : List (List ℕ × VTree)) : ℤ := (fs.map (fun p => p.2.eval [])).sum

/-- `dfs c n k fs`: all assignments of the cells `k, …, k+n-1` give factor sum `≤ c`. -/
def dfs (c : ℤ) (n : ℕ) : ℕ → List (List ℕ × VTree) → Bool :=
  Nat.rec (motive := fun _ => ℕ → List (List ℕ × VTree) → Bool)
    (fun _ fs => decide (leafSum fs ≤ c))
    (fun _ ih k fs => ih (k + 1) (fs.map (dstep k false)) && ih (k + 1) (fs.map (dstep k true)))
    n

theorem dfs_zero (c : ℤ) (k : ℕ) (fs : List (List ℕ × VTree)) :
    dfs c 0 k fs = decide (leafSum fs ≤ c) := rfl

theorem dfs_succ (c : ℤ) (n k : ℕ) (fs : List (List ℕ × VTree)) :
    dfs c (n + 1) k fs = (dfs c n (k + 1) (fs.map (dstep k false)) &&
      dfs c n (k + 1) (fs.map (dstep k true))) := rfl

/-- Invariant: scopes are strictly increasing and lie in `[k, k + n)`. -/
def DInv (k n : ℕ) (fs : List (List ℕ × VTree)) : Prop :=
  ∀ p ∈ fs, sortedLt p.1 = true ∧ ∀ i ∈ p.1, k ≤ i ∧ i < k + n

theorem dstep_eval (k : ℕ) (b : ℕ → Bool) (p : List ℕ × VTree) :
    (dstep k (b k) p).2.eval ((dstep k (b k) p).1.map b) = p.2.eval (p.1.map b) := by
  obtain ⟨sc, T⟩ := p
  cases sc with
  | nil => rfl
  | cons i is =>
    simp only [dstep]
    by_cases hik : i = k
    · subst hik
      simp only [beq_self_eq_true, ite_true, List.map_cons]
      cases T with
      | leaf x => rfl
      | node f t => cases hb : b i <;> simp [VTree.eval]
    · have : (i == k) = false := by simpa using hik
      simp only [this]
      rfl

theorem dstep_inv (k n : ℕ) (v : Bool) (fs : List (List ℕ × VTree)) (h : DInv k (n + 1) fs) :
    DInv (k + 1) n (fs.map (dstep k v)) := by
  intro p' hp'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨hs, hr⟩ := h p hp
  obtain ⟨sc, T⟩ := p
  cases sc with
  | nil => exact ⟨rfl, fun i hi => absurd hi List.not_mem_nil⟩
  | cons i is =>
    simp only at hs hr
    simp only [dstep]
    by_cases hik : i = k
    · subst hik
      simp only [beq_self_eq_true, ite_true]
      refine ⟨sortedLt_tail hs, fun j hj => ?_⟩
      have h1 := sortedLt_head_lt hs j hj
      have h2 := (hr j (List.mem_cons_of_mem _ hj)).2
      omega
    · have : (i == k) = false := by simpa using hik
      simp only [this]
      refine ⟨hs, fun j hj => ?_⟩
      have hi := hr i (List.mem_cons_self)
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · have h1 := sortedLt_head_lt hs j hj
        have h2 := (hr j (List.mem_cons_of_mem _ hj)).2
        omega

theorem dfs_sound (c : ℤ) : ∀ (n k : ℕ) (fs : List (List ℕ × VTree)), DInv k n fs →
    dfs c n k fs = true → ∀ b : ℕ → Bool, (fs.map (fun p => p.2.eval (p.1.map b))).sum ≤ c
  | 0, k, fs, hinv, hd, b => by
    rw [dfs_zero, decide_eq_true_eq] at hd
    have : fs.map (fun p => p.2.eval (p.1.map b)) = fs.map (fun p => p.2.eval []) := by
      refine List.map_congr_left (fun p hp => ?_)
      have : p.1 = [] := by
        cases h : p.1 with
        | nil => rfl
        | cons i is =>
          have := (hinv p hp).2 i (by rw [h]; exact List.mem_cons_self)
          omega
      rw [this]; rfl
    rw [this]; exact hd
  | n + 1, k, fs, hinv, hd, b => by
    rw [dfs_succ, Bool.and_eq_true] at hd
    have key : ∀ v, b k = v → dfs c n (k + 1) (fs.map (dstep k v)) = true →
        (fs.map (fun p => p.2.eval (p.1.map b))).sum ≤ c := by
      intro v hv hdv
      have := dfs_sound c n (k + 1) _ (dstep_inv k n v fs hinv) hdv b
      rw [List.map_map] at this
      rw [← hv] at this
      simpa only [Function.comp_def, dstep_eval] using this
    cases hb : b k
    · exact key false hb hd.1
    · exact key true hb hd.2

/-- Apply a prefix assignment to the cells `k, k+1, …`. -/
def applyPrefix : ℕ → List Bool → List (List ℕ × VTree) → List (List ℕ × VTree)
  | _, [], fs => fs
  | k, v :: vs, fs => applyPrefix (k + 1) vs (fs.map (dstep k v))

/-- A DFS can be split into `2^r` independent DFS runs, one per prefix assignment
(useful to split a large kernel computation into several declarations). -/
theorem dfs_of_prefixes (c : ℤ) (n : ℕ) : ∀ (r k : ℕ) (fs : List (List ℕ × VTree)),
    (∀ l : List Bool, l.length = r → dfs c n (k + r) (applyPrefix k l fs) = true) →
    dfs c (n + r) k fs = true
  | 0, k, fs, h => by simpa [applyPrefix] using h [] rfl
  | r + 1, k, fs, h => by
    rw [show n + (r + 1) = (n + r) + 1 by omega, dfs_succ, Bool.and_eq_true]
    constructor
    · refine dfs_of_prefixes c n r (k + 1) _ (fun l hl => ?_)
      have := h (false :: l) (by simp [hl])
      simpa [applyPrefix, show k + (r + 1) = k + 1 + r by omega] using this
    · refine dfs_of_prefixes c n r (k + 1) _ (fun l hl => ?_)
      have := h (true :: l) (by simp [hl])
      simpa [applyPrefix, show k + (r + 1) = k + 1 + r by omega] using this

/-! ## Certificates checked by DFS -/

structure DCert where
  base : Cert
  /-- penalty factors, one `Step` (with no kids) per constraint -/
  pen : List Step
  deriving Repr

def DCert.factors (D : DCert) : List (List ℕ × VTree) :=
  (D.base.initFactors ++ D.pen.map Step.out).map (fun F => (F.scope, F.tbl))

/-- Everything but the DFS itself. -/
def DCert.checkStatic (D : DCert) : Bool :=
  D.base.valid && D.pen.all (fun s => s.kids.isEmpty && s.check D.base) &&
  D.factors.all (fun p => sortedLt p.1 && p.1.all (fun i => decide (i < D.base.W.length)))

def DCert.check (D : DCert) : Bool :=
  D.checkStatic && dfs D.base.c D.base.W.length 0 D.factors

theorem DCert.check_of (D : DCert) (h1 : D.checkStatic = true)
    (h2 : dfs D.base.c D.base.W.length 0 D.factors = true) : D.check = true := by
  simp [DCert.check, h1, h2]

theorem DCert.sound (D : DCert) (hD : D.check = true) : D.base.Sound := by
  simp only [DCert.check, DCert.checkStatic, Bool.and_eq_true, List.all_eq_true] at hD
  obtain ⟨⟨⟨hV, hpen⟩, hscope⟩, hdfs⟩ := hD
  refine D.base.sound_of_idx hV (fun b hb => ?_)
  have hinv : DInv 0 D.base.W.length D.factors := by
    intro p hp
    have := hscope p hp
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, fun i hi => ⟨Nat.zero_le _, by simpa using this.2 i hi⟩⟩
  have hsum := dfs_sound _ _ _ _ hinv hdfs b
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

theorem DCert.valid (D : DCert) (hD : D.check = true) : D.base.valid = true := by
  simp only [DCert.check, DCert.checkStatic, Bool.and_eq_true] at hD; exact hD.1.1.1
