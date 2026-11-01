import GolDensity.Telescope

/-!
# Local weighting certificates and their reflective checker (Milestone M2, part 2)

A certificate consists of
* a finite window `W : List Pt` of space-time points containing the origin;
* a list of *local constraints*, each one a valid local consequence of the dynamics
  (B3/S23 steps, possibly with a partially visible neighbourhood) or of a degree bound;
* a list of *terms* `(d, W', h)`: a vector `d`, a sub-window `W'` with `W' ⊆ W` and
  `W' + d ⊆ W`, and a table `h : (W' → Bool) → ℤ` given as a binary decision tree;
* an integer bound `c` and a positive denominator `den`.

The checker `Cert.check` enumerates all `2^|W|` patterns on `W` (as bitmasks) and verifies that
every pattern satisfying the constraints satisfies

  `den * P(0) + ∑ (h (P|W'+d) - h (P|W')) ≤ c`.

`Cert.check_sound` turns a successful check into the pointwise inequality for every
configuration `z : Pt → Bool` satisfying the constraints.
-/

open Finset

/-! ## Value tables as binary decision trees -/

inductive VTree where
  | leaf (v : ℤ)
  | node (f t : VTree)
  deriving Repr, Inhabited, DecidableEq

namespace VTree

/-- Evaluate a decision tree on a list of booleans (`false` → left, `true` → right). -/
def eval : VTree → List Bool → ℤ
  | leaf v, _ => v
  | node f _, [] => f.eval []
  | node f t, b :: bs => cond b (t.eval bs) (f.eval bs)

/-- A bound on the absolute values stored in a tree. -/
def bound : VTree → ℕ
  | leaf v => v.natAbs
  | node f t => max f.bound t.bound

theorem abs_eval_le : ∀ (T : VTree) (l : List Bool), |T.eval l| ≤ (T.bound : ℤ)
  | leaf v, _ => by simp [eval, bound]
  | node f t, [] => le_trans (abs_eval_le f []) (by simp [bound])
  | node f t, b :: bs => by
    cases b
    · exact le_trans (abs_eval_le f bs) (by simp [bound])
    · exact le_trans (abs_eval_le t bs) (by simp [bound])

end VTree

/-! ## Local constraints -/

/-- Kinds of local constraints. -/
inductive CKind where
  /-- `base + (0,0,1)` is obtained from `base` by the B3/S23 rule; only the neighbours with
  offsets in `vis` are visible, the others may be live or dead. -/
  | life
  /-- If `base` is live, at most `m` of its visible neighbours (same layer) are live. -/
  | deg (m : ℕ)
  /-- `base - (0,0,1)` is obtained from `base` by the B3/S23 rule (valid in orbits of
  period 2, where the previous generation equals the next one). -/
  | lifeBack
  deriving Repr, DecidableEq

/-- The neighbour of a space-time point in its layer. -/
def nbr (b : Pt) (o : ℤ × ℤ) : Pt := b + (o.1, o.2, 0)

/-- The point one time step later. -/
def up (b : Pt) : Pt := b + (0, 0, 1)

/-- The point one time step earlier. -/
def down (b : Pt) : Pt := b + (0, 0, -1)

structure LCon where
  kind : CKind
  base : Pt
  vis : List (ℤ × ℤ)
  /-- index of `base` in the window -/
  ib : ℕ
  /-- index of the target `C.target` in the window (not used by `deg`) -/
  inext : ℕ
  /-- indices of `nbr base o`, `o ∈ vis` -/
  ivis : List ℕ
  deriving Repr, DecidableEq

/-- The rule check given the current state, the visible live count, the number of hidden
neighbours and the next state. -/
def ruleOK (k : CKind) (cur : Bool) (cnt hid : ℕ) (nxt : Bool) : Bool :=
  match k with
  | .life => (List.range (hid + 1)).any (fun e => lifeRule cur (cnt + e) == nxt)
  | .deg m => !cur || decide (cnt ≤ m)
  | .lifeBack => (List.range (hid + 1)).any (fun e => lifeRule cur (cnt + e) == nxt)

/-- The cell whose state the rule determines. -/
def LCon.target (C : LCon) : Pt :=
  match C.kind with
  | .lifeBack => down C.base
  | _ => up C.base

/-- Point-level semantics of a constraint. -/
def LCon.holdsPt (C : LCon) (z : Pt → Bool) : Bool :=
  ruleOK C.kind (z C.base) (C.vis.map (fun o => bit (z (nbr C.base o)))).sum
    (8 - C.vis.length) (z C.target)

/-- Index-level semantics of a constraint, for a pattern `b : ℕ → Bool` on the window. -/
def LCon.holdsIdx (C : LCon) (b : ℕ → Bool) : Bool :=
  ruleOK C.kind (b C.ib) (C.ivis.map (fun i => bit (b i))).sum (8 - C.vis.length) (b C.inext)

/-- Indices listed in `is` point to `f q` for the corresponding `q ∈ qs`. -/
def idxOK {α : Type} (W : List Pt) (f : α → Pt) (is : List ℕ) (qs : List α) : Bool :=
  is.length == qs.length && (is.zip qs).all (fun iq => decide (W[iq.1]? = some (f iq.2)))

def LCon.valid (W : List Pt) (C : LCon) : Bool :=
  decide (W[C.ib]? = some C.base) &&
  (match C.kind with
    | .deg _ => true
    | _ => decide (W[C.inext]? = some C.target)) &&
  idxOK W (nbr C.base) C.ivis C.vis && C.vis.isSublist offsetList

/-! ## Terms -/

structure Term where
  d : Pt
  pts : List Pt
  i0 : List ℕ
  i1 : List ℕ
  tbl : VTree
  deriving Repr

def Term.valid (W : List Pt) (T : Term) : Bool :=
  idxOK W id T.i0 T.pts && idxOK W (· + T.d) T.i1 T.pts

/-- Point-level value of a term: `h (z|W' + d) - h (z|W')`. -/
def Term.deltaPt (T : Term) (z : Pt → Bool) : ℤ :=
  T.tbl.eval (T.pts.map (fun q => z (q + T.d))) - T.tbl.eval (T.pts.map z)

def Term.deltaIdx (T : Term) (b : ℕ → Bool) : ℤ :=
  T.tbl.eval (T.i1.map b) - T.tbl.eval (T.i0.map b)

/-! ## Certificates -/

structure Cert where
  W : List Pt
  iorig : ℕ
  cons : List LCon
  terms : List Term
  c : ℤ
  den : ℕ
  deriving Repr

def Cert.valid (C : Cert) : Bool :=
  decide (0 < C.den) && decide (C.W[C.iorig]? = some 0) &&
  C.cons.all (LCon.valid C.W) && C.terms.all (Term.valid C.W)

def Cert.ineqIdx (C : Cert) (b : ℕ → Bool) : Bool :=
  decide ((C.den : ℤ) * (bit (b C.iorig) : ℤ) + (C.terms.map (fun T => T.deltaIdx b)).sum ≤ C.c)

def Cert.checkPattern (C : Cert) (P : ℕ) : Bool :=
  !(C.cons.all (fun K => K.holdsIdx (fun i => P.testBit i))) || C.ineqIdx (fun i => P.testBit i)

/-- `allBelow f n` checks `f k` for all `k < n` (written with `Nat.rec` so that the kernel
evaluates it efficiently). -/
def allBelow (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun k acc => f k && acc) n

theorem allBelow_spec (f : ℕ → Bool) : ∀ n, allBelow f n = true → ∀ k < n, f k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    have h' : (f n && allBelow f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact allBelow_spec f n h'.2 k hk
    · exact h'.1

def Cert.check (C : Cert) : Bool :=
  C.valid && allBelow C.checkPattern (2 ^ C.W.length)

/-! ## Soundness of the checker -/

/-- Bitmask of a list of booleans. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (ofBits l)

theorem testBit_ofBits : ∀ (l : List Bool) (i : ℕ), (ofBits l).testBit i = l.getD i false
  | [], i => by simp [ofBits]
  | b :: l, 0 => by simp [ofBits]
  | b :: l, i + 1 => by simp [ofBits, Nat.testBit_bit_succ, testBit_ofBits l i]

theorem ofBits_lt : ∀ l : List Bool, ofBits l < 2 ^ l.length
  | [] => by simp [ofBits]
  | b :: l => by
    have := ofBits_lt l
    simp only [ofBits, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

theorem getD_map_of_getElem? {W : List Pt} {z : Pt → Bool} {i : ℕ} {q : Pt}
    (h : W[i]? = some q) : (W.map z).getD i false = z q := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl

theorem map_of_idxOK {α : Type} {W : List Pt} {z : Pt → Bool} {f : α → Pt} :
    ∀ (is : List ℕ) (qs : List α), idxOK W f is qs = true →
      is.map (fun i => (W.map z).getD i false) = qs.map (fun q => z (f q))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [idxOK] at h
  | _ :: _, [], h => by simp [idxOK] at h
  | i :: is, q :: qs, h => by
    simp only [idxOK, List.length_cons, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons]
    rw [getD_map_of_getElem? h.2.1]
    congr 1
    exact map_of_idxOK is qs (by simp [idxOK, h.1, h.2.2])

theorem LCon.holdsIdx_eq {W : List Pt} {C : LCon} (hv : C.valid W = true) (z : Pt → Bool) :
    C.holdsIdx (fun i => (W.map z).getD i false) = C.holdsPt z := by
  simp only [LCon.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hv
  have hcnt : (C.ivis.map (fun i => bit ((W.map z).getD i false))).sum =
      (C.vis.map (fun o => bit (z (nbr C.base o)))).sum := by
    have := congrArg (List.map bit) (map_of_idxOK (z := z) _ _ h3)
    simp only [List.map_map, Function.comp_def] at this
    rw [this]
  unfold LCon.holdsIdx LCon.holdsPt
  dsimp only
  rw [getD_map_of_getElem? h1, hcnt]
  cases hk : C.kind with
  | life =>
    rw [hk] at h2
    simp only [decide_eq_true_eq] at h2
    rw [getD_map_of_getElem? h2]
  | deg m => rfl
  | lifeBack =>
    rw [hk] at h2
    simp only [decide_eq_true_eq] at h2
    rw [getD_map_of_getElem? h2]

theorem Term.deltaIdx_eq {W : List Pt} {T : Term} (hv : T.valid W = true) (z : Pt → Bool) :
    T.deltaIdx (fun i => (W.map z).getD i false) = T.deltaPt z := by
  simp only [Term.valid, Bool.and_eq_true] at hv
  unfold Term.deltaIdx Term.deltaPt
  rw [map_of_idxOK _ _ hv.1, map_of_idxOK _ _ hv.2]
  rfl

/-- **Checker soundness.**  If `C.check = true`, every configuration satisfying the constraints
of `C` satisfies the certificate inequality at the origin. -/
theorem Cert.check_sound (C : Cert) (hC : C.check = true) (z : Pt → Bool)
    (hz : ∀ K ∈ C.cons, K.holdsPt z = true) :
    (C.den : ℤ) * (bit (z 0) : ℤ) + (C.terms.map (fun T => T.deltaPt z)).sum ≤ C.c := by
  simp only [Cert.check, Bool.and_eq_true] at hC
  obtain ⟨hval, hall⟩ := hC
  have hval' := hval
  simp only [Cert.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval'
  obtain ⟨⟨⟨_, horig⟩, hcons⟩, hterms⟩ := hval'
  set P := ofBits (C.W.map z) with hP
  have hPlt : P < 2 ^ C.W.length := by simpa using ofBits_lt (C.W.map z)
  have hpat := allBelow_spec _ _ hall P hPlt
  have hb : (fun i => P.testBit i) = (fun i => (C.W.map z).getD i false) := by
    funext i; exact testBit_ofBits _ i
  simp only [Cert.checkPattern, hb, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false,
    Bool.not_eq_true] at hpat
  rcases hpat with ⟨K, hK, hfalse⟩ | hineq
  · rw [LCon.holdsIdx_eq (hcons K hK)] at hfalse
    rw [hz K hK] at hfalse
    exact absurd hfalse (by simp)
  · simp only [Cert.ineqIdx, decide_eq_true_eq] at hineq
    rw [getD_map_of_getElem? horig] at hineq
    have : (C.terms.map (fun T => T.deltaIdx (fun i => (C.W.map z).getD i false))) =
        C.terms.map (fun T => T.deltaPt z) :=
      List.map_congr_left (fun T hT => Term.deltaIdx_eq (hterms T hT) z)
    rw [this] at hineq
    exact hineq

/-- The pointwise certificate inequality, for all configurations satisfying the constraints. -/
def Cert.Sound (C : Cert) : Prop :=
  ∀ z : Pt → Bool, (∀ K ∈ C.cons, K.holdsPt z = true) →
    (C.den : ℤ) * (bit (z 0) : ℤ) + (C.terms.map (fun T => T.deltaPt z)).sum ≤ C.c

theorem Cert.valid_of_check {C : Cert} (hC : C.check = true) : C.valid = true := by
  simp only [Cert.check, Bool.and_eq_true] at hC; exact hC.1

theorem Cert.sound_of_check {C : Cert} (hC : C.check = true) : C.Sound :=
  fun z hz => C.check_sound hC z hz
