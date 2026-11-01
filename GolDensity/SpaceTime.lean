import GolDensity.General

/-!
# Oscillators with a space-time period vector

An oscillator `x` of period `p` has the **space-time period vector** `(s, k)` (with `k : ℕ`) if
`life^[k] x` is the translate of `x` by `s`: `(life^[k] x) (w + s) = x w` for all `w`, i.e. after
`k` generations the pattern reappears moved by `s`.  Its space-time lift is then invariant under
the translation by `S = (s.1, s.2, k)` (`lift_stPeriod`).  With `k = 0` this is the spatial period
vector of `GolDensity/General.lean`; with `s = 0` it says that the period divides `k`.

A space-time certificate (`SCert`) is checked like a generalized certificate, except that every
window reference (the base and target of a constraint, its neighbours, and the cells of a
transfer table) may point to any window cell congruent modulo `S` (`atT`, `stEq`).  For `k ≥ 1`
the window then needs only the `k` layers `0, …, k - 1`: a Life constraint in layer `k - 1` has its
target in layer `k`, which wraps around to layer `0`.  The main result is
`SCert.oscillator_density_le`.
-/

open Finset

/-- Translation by an integer multiple of a space-time vector. -/
def stK (S : Pt) (k : ℤ) (q : Pt) : Pt := q + (k * S.1, k * S.2.1, k * S.2.2)

/-- `q` and `r` agree modulo the space-time vector `S`: `q = r + m S` for some `|m| ≤ 8`. -/
def stEq (S : Pt) (q r : Pt) : Bool :=
  (List.range 17).any (fun m => q == stK S ((m : ℤ) - 8) r)

theorem stK_val (S : Pt) (z : Pt → Bool) (hz : ∀ q, z (q + S) = z q) (r : Pt) :
    ∀ k : ℤ, z (stK S k r) = z r := by
  intro k
  induction k using Int.induction_on with
  | zero => obtain ⟨r1, r2, r3⟩ := r; simp [stK, Prod.mk_add_mk]
  | succ k ih =>
    rw [← ih, ← hz (stK S k r)]
    congr 1
    obtain ⟨r1, r2, r3⟩ := r
    obtain ⟨s1, s2, s3⟩ := S
    simp only [stK, Prod.mk_add_mk]
    ext <;> simp <;> ring
  | pred k ih =>
    rw [← ih, ← hz (stK S (-(k : ℤ) - 1) r)]
    congr 1
    obtain ⟨r1, r2, r3⟩ := r
    obtain ⟨s1, s2, s3⟩ := S
    simp only [stK, Prod.mk_add_mk]
    ext <;> simp <;> ring

theorem stEq_val (S : Pt) (z : Pt → Bool) (hz : ∀ q, z (q + S) = z q) (q r : Pt)
    (h : stEq S q r = true) : z q = z r := by
  simp only [stEq, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨m, _, rfl⟩ := h
  exact stK_val S z hz r _

/-- Window index `i` holds, modulo `S`, the point `q`. -/
def atT (S : Pt) (W : List Pt) (i : ℕ) (q : Pt) : Bool :=
  match W[i]? with
  | some r => stEq S r q
  | none => false

theorem atT_val (S : Pt) {W : List Pt} {z : Pt → Bool} (hz : ∀ q, z (q + S) = z q) {i : ℕ}
    {q : Pt} (h : atT S W i q = true) : (W.map z).getD i false = z q := by
  unfold atT at h
  cases hW : W[i]? with
  | none => rw [hW] at h; simp at h
  | some r =>
    rw [hW] at h
    rw [getD_map_of_getElem? hW]
    exact stEq_val S z hz r q h

/-- Indices `is` point, modulo `S`, to `f q` for the corresponding `q ∈ qs`. -/
def idxOKT {α : Type} (S : Pt) (W : List Pt) (f : α → Pt) (is : List ℕ) (qs : List α) : Bool :=
  is.length == qs.length && (is.zip qs).all (fun iq => atT S W iq.1 (f iq.2))

theorem map_of_idxOKT {α : Type} (S : Pt) {W : List Pt} {z : Pt → Bool}
    (hz : ∀ q, z (q + S) = z q) {f : α → Pt} :
    ∀ (is : List ℕ) (qs : List α), idxOKT S W f is qs = true →
      is.map (fun i => (W.map z).getD i false) = qs.map (fun q => z (f q))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [idxOKT] at h
  | _ :: _, [], h => by simp [idxOKT] at h
  | i :: is, q :: qs, h => by
    simp only [idxOKT, List.length_cons, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hlen, hhead, htail⟩ := h
    simp only [List.map_cons]
    congr 1
    · exact atT_val S hz hhead
    · exact map_of_idxOKT S hz is qs (by simp [idxOKT, hlen, htail])

def LCon.validT (S : Pt) (W : List Pt) (C : LCon) : Bool :=
  atT S W C.ib C.base &&
  (match C.kind with
    | .deg _ => true
    | _ => atT S W C.inext C.target) &&
  idxOKT S W (nbr C.base) C.ivis C.vis && C.vis.isSublist offsetList

theorem LCon.holdsIdx_eqT (S : Pt) {W : List Pt} {C : LCon} (hv : C.validT S W = true)
    (z : Pt → Bool) (hz : ∀ q, z (q + S) = z q) :
    C.holdsIdx (fun i => (W.map z).getD i false) = C.holdsPt z := by
  simp only [LCon.validT, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hv
  have hcnt : (C.ivis.map (fun i => bit ((W.map z).getD i false))).sum =
      (C.vis.map (fun o => bit (z (nbr C.base o)))).sum := by
    have := congrArg (List.map bit) (map_of_idxOKT S hz _ _ h3)
    simp only [List.map_map, Function.comp_def] at this
    rw [this]
  unfold LCon.holdsIdx LCon.holdsPt
  dsimp only
  rw [atT_val S hz h1, hcnt]
  cases hk : C.kind with
  | life =>
    have h2' : atT S W C.inext C.target = true := by rw [hk] at h2; exact h2
    rw [atT_val S hz h2']
  | deg m => rfl
  | lifeBack =>
    have h2' : atT S W C.inext C.target = true := by rw [hk] at h2; exact h2
    rw [atT_val S hz h2']

def Term.validT (S : Pt) (W : List Pt) (T : Term) : Bool :=
  idxOKT S W id T.i0 T.pts && idxOKT S W (· + T.d) T.i1 T.pts

theorem Term.deltaIdx_eqT (S : Pt) {W : List Pt} {T : Term} (hv : T.validT S W = true)
    (z : Pt → Bool) (hz : ∀ q, z (q + S) = z q) :
    T.deltaIdx (fun i => (W.map z).getD i false) = T.deltaPt z := by
  simp only [Term.validT, Bool.and_eq_true] at hv
  unfold Term.deltaIdx Term.deltaPt
  rw [map_of_idxOKT S hz _ _ hv.1, map_of_idxOKT S hz _ _ hv.2]
  rfl

def Cert.validT (S : Pt) (C : Cert) : Bool :=
  decide (0 < C.den) && decide (C.W[C.iorig]? = some 0) &&
  C.cons.all (LCon.validT S C.W) && C.terms.all (Term.validT S C.W)

/-! ## Space-time certificates -/

structure SCert where
  base : Cert
  /-- space-time period vector: window cells stand for all cells congruent modulo `S` -/
  S : Pt
  /-- penalty factors, one `Step` (with no kids) per constraint -/
  pen : List Step
  deriving Repr

/-- Point-level soundness, for space-time configurations periodic under `S`. -/
def SCert.Sound (G : SCert) : Prop :=
  ∀ z : Pt → Bool, (∀ q, z (q + G.S) = z q) → (∀ K ∈ G.base.cons, K.holdsPt z = true) →
    (G.base.den : ℤ) * (bit (z 0) : ℤ) + (G.base.terms.map (fun T => T.deltaPt z)).sum ≤ G.base.c

def SCert.factors (G : SCert) : List (List ℕ × VTree) :=
  (G.base.initFactors ++ G.pen.map Step.out).map (fun F => (F.scope, F.tbl))

def SCert.checkStatic (G : SCert) : Bool :=
  G.base.validT G.S && G.pen.all (fun st => st.kids.isEmpty && st.check G.base) &&
  G.factors.all (fun p => sortedLt p.1 && p.1.all (fun i => decide (i < G.base.W.length)))

def SCert.mfactors (G : SCert) : List (List ℕ × MTree) :=
  G.factors.map (fun p => (p.1, p.2.annotate))

theorem SCert.mfactors_erase (G : SCert) : G.mfactors.map eraseF = G.factors := by
  unfold SCert.mfactors
  rw [List.map_map]
  conv_rhs => rw [← List.map_id G.factors]
  exact List.map_congr_left (fun p _ => by simp [eraseF, VTree.erase_annotate])

theorem SCert.mfactors_ok (G : SCert) : ∀ p ∈ G.mfactors, p.2.ok = true := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact VTree.ok_annotate _

/-- **Soundness of a branch-and-bound check of a space-time certificate.** -/
theorem SCert.sound (G : SCert) (h1 : G.checkStatic = true)
    (h2 : bdfs G.base.c G.base.W.length 0 G.mfactors = true) : G.Sound := by
  intro z hz hcons
  have h1' := h1
  simp only [SCert.checkStatic, Bool.and_eq_true, List.all_eq_true] at h1'
  obtain ⟨⟨hV, hpen⟩, hscope⟩ := h1'
  have hV' := hV
  simp only [Cert.validT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hV'
  obtain ⟨⟨⟨_, horig⟩, hconsV⟩, hterms⟩ := hV'
  set b := winPat G.base.W z with hb
  have hidx : ∀ K ∈ G.base.cons, K.holdsIdx b = true := fun K hK =>
    (LCon.holdsIdx_eqT G.S (hconsV K hK) z hz).trans (hcons K hK)
  have hinv : DInv 0 G.base.W.length (G.mfactors.map eraseF) := by
    rw [G.mfactors_erase]
    intro p hp
    have := hscope p hp
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, fun i hi => ⟨Nat.zero_le _, by simpa using this.2 i hi⟩⟩
  have hsum := bdfs_sound _ _ _ _ hinv G.mfactors_ok h2 b
  rw [G.mfactors_erase] at hsum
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

/-! ## Space-time bound -/

/-- **Generic bound.**  For a `p`-periodic space-time configuration `y`, invariant under `G.S`,
all of whose translates satisfy the constraints, the live points in `box v n × [0, p)` number at
most `(c/den) p n² + K n p`. -/
theorem SCert.spaceTime_bound (G : SCert) (hV : G.base.validT G.S = true) (hS : G.Sound)
    (y : Pt → Bool) (p : ℕ)
    (hper : ∀ u, y (u + (0, 0, (p : ℤ))) = y u)
    (hsp : ∀ u, y (u + G.S) = y u)
    (hcons : ∀ u, ∀ K ∈ G.base.cons, K.holdsPt (fun q => y (q + u)) = true)
    (v : ℤ × ℤ) (n : ℕ) :
    ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
        (if y (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0)
      ≤ (G.base.c : ℝ) / G.base.den * p * n ^ 2 + G.base.K * n * p := by
  have hden : (0 : ℝ) < G.base.den := by
    have := hV
    simp only [Cert.validT, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1.1.1
  set L := G.base.terms
  let Gk : Fin L.length → Pt → ℝ := fun k u =>
    (L[k.1].tbl.eval (L[k.1].pts.map (fun q => y (q + u))) : ℝ) / G.base.den
  let M : Fin L.length → ℝ := fun k => (L[k.1].tbl.bound : ℝ) / G.base.den
  have hM : ∀ k ∈ (univ : Finset (Fin L.length)), ∀ u, |Gk k u| ≤ M k := by
    intro k _ u
    simp only [Gk, M, abs_div, abs_of_pos hden]
    gcongr
    exact_mod_cast VTree.abs_eval_le _ _
  have hperG : ∀ k ∈ (univ : Finset (Fin L.length)), ∀ i j t,
      Gk k (i, j, t + p) = Gk k (i, j, t) := by
    intro k _ i j t
    simp only [Gk]
    congr 3
    refine List.map_congr_left (fun q _ => ?_)
    rw [← hper (q + (i, j, t))]
    congr 1
    obtain ⟨a, b, c⟩ := q
    simp only [Prod.mk_add_mk]
    ring_nf
  have hloc : ∀ u, (if y u then (1 : ℝ) else 0) +
      ∑ k ∈ (univ : Finset (Fin L.length)), (Gk k (u + L[k.1].d) - Gk k u) ≤
        (G.base.c : ℝ) / G.base.den := by
    intro u
    have hzper : ∀ q, (fun q => y (q + u)) (q + G.S) = (fun q => y (q + u)) q := by
      intro q
      simp only
      rw [← hsp (q + u)]
      congr 1
      abel
    have h := hS (fun q => y (q + u)) hzper (hcons u)
    simp only [zero_add] at h
    have hsum : ∑ k ∈ (univ : Finset (Fin L.length)), (Gk k (u + L[k.1].d) - Gk k u) =
        ((L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum : ℝ) / G.base.den := by
      rw [← Fin.sum_univ_fun_getElem L, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hf : (fun q => y (q + (u + L[k.1].d))) =
          (fun q => (fun q => y (q + u)) (q + L[k.1].d)) := by
        funext q; congr 1; abel
      simp only [Gk, Term.deltaPt, Int.cast_sub, sub_div, hf]
    rw [hsum, le_div_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
    have h' : ((G.base.den : ℤ) * (bit (y u) : ℤ) +
        (L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum : ℝ) ≤ (G.base.c : ℝ) := by
      exact_mod_cast h
    have hb : (if y u then (1 : ℝ) else 0) = (bit (y u) : ℝ) := by
      cases y u <;> simp [bit]
    rw [hb]
    push_cast at h'
    simp only [List.map_map, Function.comp_def] at h'
    linarith
  have := abstract_sound (univ : Finset (Fin L.length)) (fun k => L[k.1].d) Gk M hM p hperG
    (fun u => if y u then (1 : ℝ) else 0) ((G.base.c : ℝ) / G.base.den) hloc v n
  convert this using 2
  unfold Cert.K
  rw [← Fin.sum_univ_fun_getElem L]

/-! ## The space-time lift of an oscillator with a space-time period vector -/

/-- Life commutes with translations. -/
theorem life_translate (x : Config) (s : ℤ × ℤ) :
    life (fun w => x (w + s)) = fun w => life x (w + s) := by
  funext w
  rw [life_apply, life_apply, liveNeighbors_eq, liveNeighbors_eq]
  congr 2
  refine List.map_congr_left (fun d _ => ?_)
  rw [show w + d + s = w + s + d by abel]

theorem iterate_life_translate (x : Config) (s : ℤ × ℤ) :
    ∀ t : ℕ, life^[t] (fun w => x (w + s)) = fun w => (life^[t] x) (w + s) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, life_translate, Function.iterate_succ_apply']

theorem lift_layer_fun (x : Config) (p : ℕ) (t : ℤ) :
    (fun w : ℤ × ℤ => lift x p (w.1, w.2, t)) = life^[(t % (p : ℤ)).toNat] x := by
  funext w
  simp [lift]

theorem lift_add_time (x : Config) (p : ℕ) (hp : 0 < p) (hx : life^[p] x = x) :
    ∀ k : ℕ, ∀ i j t : ℤ,
      lift x p (i, j, t + k) = (life^[k] (fun w => lift x p (w.1, w.2, t))) (i, j) := by
  intro k
  induction k with
  | zero => intro i j t; simp
  | succ k ih =>
    intro i j t
    have e : t + ((k + 1 : ℕ) : ℤ) = (t + k) + 1 := by push_cast; ring
    rw [e, lift_step x p hp hx, Function.iterate_succ_apply']
    congr 1
    funext w
    exact ih w.1 w.2 t

/-- If `life^[k] x` is the translate of `x` by `s`, the space-time lift is invariant under the
translation by `(s, k)`. -/
theorem lift_stPeriod (x : Config) (p : ℕ) (hp : 0 < p) (hx : life^[p] x = x) (s : ℤ × ℤ)
    (k : ℕ) (hsx : ∀ w, (life^[k] x) (w + s) = x w) (u : Pt) :
    lift x p (u + (s.1, s.2, (k : ℤ))) = lift x p u := by
  obtain ⟨i, j, t⟩ := u
  obtain ⟨s1, s2⟩ := s
  set m := (t % (p : ℤ)).toNat
  have h1 : lift x p ((i, j, t) + (s1, s2, (k : ℤ))) =
      (life^[m] (life^[k] x)) (i + s1, j + s2) := by
    simp only [Prod.mk_add_mk]
    rw [lift_add_time x p hp hx k, lift_layer_fun, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply, add_comm]
  have hx' : (fun w => (life^[k] x) (w + (s1, s2))) = x := funext hsx
  have h2 : (life^[m] x) (i, j) = (life^[m] (life^[k] x)) ((i, j) + (s1, s2)) := by
    conv_lhs => rw [← hx']
    rw [iterate_life_translate]
  rw [h1, show lift x p (i, j, t) = (life^[m] x) (i, j) by simp [lift, m], h2]
  rfl

/-! ## Oscillators with a space-time period vector -/

/-- **Oscillators with a space-time period vector.**  If `x` is an oscillator of period `p` such
that `life^[k] x` is the translate of `x` by `s`, and `G` is a checked space-time certificate with
`G.S = (s, k)` and `life` constraints, then the phase-averaged density of `x` is at most `c/den`
(up to `ε`). -/
theorem SCert.oscillator_density_le (G : SCert) (hV : G.base.validT G.S = true)
    (hS : G.Sound) (hlife : G.base.cons.all (fun K => K.kind == .life) = true)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (s : ℤ × ℤ) (k : ℕ)
    (hGS : G.S = (s.1, s.2, (k : ℤ))) (hsx : ∀ w, (life^[k] x) (w + s) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ (G.base.c : ℝ) / G.base.den + ε := by
  have hden : (0 : ℝ) < G.base.den := by
    have := hV
    simp only [Cert.validT, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1.1.1
  have hsub : ∀ K ∈ G.base.cons, K.vis.Sublist offsetList := by
    intro K hK
    have := hV
    simp only [Cert.validT, Bool.and_eq_true, List.all_eq_true] at this
    have h := this.1.2 K hK
    simp only [LCon.validT, Bool.and_eq_true] at h
    exact List.isSublist_iff_sublist.mp h.2
  have hcons : ∀ u, ∀ K ∈ G.base.cons, K.holdsPt (fun q => lift x p (q + u)) = true := by
    intro u K hK
    have hk : K.kind = .life := by simpa using List.all_eq_true.mp hlife K hK
    exact holdsPt_life (lift x p) (fun i j t => lift_step x p hp hx i j t) K hk (hsub K hK) u
  have hsp : ∀ u, lift x p (u + G.S) = lift x p u := by
    intro u
    rw [hGS]
    exact lift_stPeriod x p hp hx s k hsx u
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (G.base.K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hb := G.spaceTime_bound hV hS (lift x p) p (lift_periodic x p) hsp hcons v n
  have hlhs : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
      (if lift x p (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) =
        ∑ t ∈ range p, (liveCount (life^[t] x) (box v n) : ℝ) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [liveCount_box]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [lift_layer x p _ _ t (mem_range.mp ht)]
  rw [hlhs] at hb
  have hK : G.base.K / n ≤ ε := by
    rw [div_le_iff₀ hn']
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 := (div_lt_iff₀ hε).mp hN
    nlinarith [G.base.K_nonneg]
  have hd : phaseAvgDensity x p v n ≤ (G.base.c : ℝ) / G.base.den + G.base.K / n := by
    unfold phaseAvgDensity
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hb
      _ = ((G.base.c : ℝ) / G.base.den + G.base.K / n) * (p * n ^ 2) := by field_simp
  linarith
