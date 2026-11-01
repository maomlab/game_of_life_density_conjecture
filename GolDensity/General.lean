import GolDensity.BnB
import GolDensity.Assembly

/-!
# Generalized certificates: a period vector and extra objective terms

Two extensions of the certificate framework, checked by the branch-and-bound checker:

* **A period vector `s`.**  A constraint may refer, for a neighbour of its base cell, to a window
  cell that differs from that neighbour by `±s`.  This is sound for configurations that are
  periodic under the translation by `s` (`perEq_val`), and lets a small window wrap around a
  cylinder.  With `s = (0, 0)` it is ordinary validity.
* **Extra objective factors.**  The certificate inequality reads
  `den * P(0) + ∑ extra(P) + ∑ (h(P|W'+d) - h(P|W')) ≤ c`, where the extra factors are
  arbitrary tables on window cells.  With an activity factor `-K [P(0) ≠ P(0 - e₃)]` this bounds
  `density - (K / den) * activity`.

The main results are `GCert.oscillator_density_le_periodic` (oscillators invariant under a
translation) and `GCert.oscillator_density_le_activity` (density versus activity).
-/

open Finset

/-- Translation by a planar vector inside a layer. -/
def shiftS (s : ℤ × ℤ) (q : Pt) : Pt := q + (s.1, s.2, 0)

/-- Translation by an integer multiple of a planar vector inside a layer. -/
def shiftK (s : ℤ × ℤ) (k : ℤ) (q : Pt) : Pt := q + (k * s.1, k * s.2, 0)

/-- `q` and `r` agree modulo the period vector `s`: `q = r + k s` for some `|k| ≤ 8`. -/
def perEq (s : ℤ × ℤ) (q r : Pt) : Bool :=
  (List.range 17).any (fun m => q == shiftK s ((m : ℤ) - 8) r)

theorem shiftK_val (s : ℤ × ℤ) (z : Pt → Bool) (hz : ∀ q, z (shiftS s q) = z q) (r : Pt) :
    ∀ k : ℤ, z (shiftK s k r) = z r := by
  intro k
  induction k using Int.induction_on with
  | zero => obtain ⟨r1, r2, r3⟩ := r; simp [shiftK, Prod.mk_add_mk]
  | succ k ih =>
    rw [← ih, ← hz (shiftK s k r)]
    congr 1
    obtain ⟨r1, r2, r3⟩ := r
    simp only [shiftK, shiftS, Prod.mk_add_mk]
    ext <;> simp <;> ring
  | pred k ih =>
    rw [← ih, ← hz (shiftK s (-(k : ℤ) - 1) r)]
    congr 1
    obtain ⟨r1, r2, r3⟩ := r
    simp only [shiftK, shiftS, Prod.mk_add_mk]
    ext <;> simp <;> ring

theorem perEq_val (s : ℤ × ℤ) (z : Pt → Bool) (hz : ∀ q, z (shiftS s q) = z q) (q r : Pt)
    (h : perEq s q r = true) : z q = z r := by
  simp only [perEq, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨m, _, rfl⟩ := h
  exact shiftK_val s z hz r _

/-- Indices `is` point, modulo `s`, to `f q` for the corresponding `q ∈ qs`. -/
def idxOKS {α : Type} (s : ℤ × ℤ) (W : List Pt) (f : α → Pt) (is : List ℕ) (qs : List α) : Bool :=
  is.length == qs.length &&
    (is.zip qs).all (fun iq => match W[iq.1]? with
      | some q => perEq s q (f iq.2)
      | none => false)

theorem map_of_idxOKS {α : Type} (s : ℤ × ℤ) {W : List Pt} {z : Pt → Bool}
    (hz : ∀ q, z (shiftS s q) = z q) {f : α → Pt} :
    ∀ (is : List ℕ) (qs : List α), idxOKS s W f is qs = true →
      is.map (fun i => (W.map z).getD i false) = qs.map (fun q => z (f q))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [idxOKS] at h
  | _ :: _, [], h => by simp [idxOKS] at h
  | i :: is, q :: qs, h => by
    simp only [idxOKS, List.length_cons, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hlen, hhead, htail⟩ := h
    simp only [List.map_cons]
    congr 1
    · cases hW : W[i]? with
      | none => rw [hW] at hhead; simp at hhead
      | some w =>
        rw [hW] at hhead
        rw [getD_map_of_getElem? hW]
        exact perEq_val s z hz w (f q) hhead
    · exact map_of_idxOKS s hz is qs (by simp [idxOKS, hlen, htail])

def LCon.validS (s : ℤ × ℤ) (W : List Pt) (C : LCon) : Bool :=
  decide (W[C.ib]? = some C.base) &&
  (match C.kind with
    | .deg _ => true
    | _ => decide (W[C.inext]? = some C.target)) &&
  idxOKS s W (nbr C.base) C.ivis C.vis && C.vis.isSublist offsetList

theorem LCon.holdsIdx_eqS (s : ℤ × ℤ) {W : List Pt} {C : LCon} (hv : C.validS s W = true)
    (z : Pt → Bool) (hz : ∀ q, z (shiftS s q) = z q) :
    C.holdsIdx (fun i => (W.map z).getD i false) = C.holdsPt z := by
  simp only [LCon.validS, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hv
  have hcnt : (C.ivis.map (fun i => bit ((W.map z).getD i false))).sum =
      (C.vis.map (fun o => bit (z (nbr C.base o)))).sum := by
    have := congrArg (List.map bit) (map_of_idxOKS s hz _ _ h3)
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

def Cert.validS (s : ℤ × ℤ) (C : Cert) : Bool :=
  decide (0 < C.den) && decide (C.W[C.iorig]? = some 0) &&
  C.cons.all (LCon.validS s C.W) && C.terms.all (Term.valid C.W)

/-! ## Generalized certificates -/

structure GCert where
  base : Cert
  /-- period vector: constraints may wrap around modulo `s` -/
  s : ℤ × ℤ
  /-- extra objective factors (tables on window cells) -/
  extra : List Factor
  /-- penalty factors, one `Step` (with no kids) per constraint -/
  pen : List Step
  deriving Repr

def GCert.extraVal (G : GCert) (b : ℕ → Bool) : ℤ := (G.extra.map (fun F => F.val b)).sum

/-- The window pattern of a configuration `z`, as a function of window indices. -/
def winPat (W : List Pt) (z : Pt → Bool) : ℕ → Bool := fun i => (W.map z).getD i false

/-- Point-level soundness, for configurations periodic under `s`. -/
def GCert.Sound (G : GCert) : Prop :=
  ∀ z : Pt → Bool, (∀ q, z (shiftS G.s q) = z q) → (∀ K ∈ G.base.cons, K.holdsPt z = true) →
    (G.base.den : ℤ) * (bit (z 0) : ℤ) + G.extraVal (winPat G.base.W z) +
      (G.base.terms.map (fun T => T.deltaPt z)).sum ≤ G.base.c

def GCert.factors (G : GCert) : List (List ℕ × VTree) :=
  (G.base.initFactors ++ G.extra ++ G.pen.map Step.out).map (fun F => (F.scope, F.tbl))

def GCert.checkStatic (G : GCert) : Bool :=
  G.base.validS G.s && G.pen.all (fun st => st.kids.isEmpty && st.check G.base) &&
  G.factors.all (fun p => sortedLt p.1 && p.1.all (fun i => decide (i < G.base.W.length)))

def GCert.mfactors (G : GCert) : List (List ℕ × MTree) :=
  G.factors.map (fun p => (p.1, p.2.annotate))

theorem GCert.mfactors_erase (G : GCert) : G.mfactors.map eraseF = G.factors := by
  unfold GCert.mfactors
  rw [List.map_map]
  conv_rhs => rw [← List.map_id G.factors]
  exact List.map_congr_left (fun p _ => by simp [eraseF, VTree.erase_annotate])

theorem GCert.mfactors_ok (G : GCert) : ∀ p ∈ G.mfactors, p.2.ok = true := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact VTree.ok_annotate _

/-- **Soundness of a branch-and-bound check of a generalized certificate.** -/
theorem GCert.sound (G : GCert) (h1 : G.checkStatic = true)
    (h2 : bdfs G.base.c G.base.W.length 0 G.mfactors = true) : G.Sound := by
  intro z hz hcons
  have h1' := h1
  simp only [GCert.checkStatic, Bool.and_eq_true, List.all_eq_true] at h1'
  obtain ⟨⟨hV, hpen⟩, hscope⟩ := h1'
  have hV' := hV
  simp only [Cert.validS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hV'
  obtain ⟨⟨⟨_, horig⟩, hconsV⟩, hterms⟩ := hV'
  set b := winPat G.base.W z with hb
  have hidx : ∀ K ∈ G.base.cons, K.holdsIdx b = true := fun K hK =>
    (LCon.holdsIdx_eqS G.s (hconsV K hK) z hz).trans (hcons K hK)
  have hinv : DInv 0 G.base.W.length (G.mfactors.map eraseF) := by
    rw [G.mfactors_erase]
    intro p hp
    have := hscope p hp
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1, fun i hi => ⟨Nat.zero_le _, by simpa using this.2 i hi⟩⟩
  have hsum := bdfs_sound _ _ _ _ hinv G.mfactors_ok h2 b
  rw [G.mfactors_erase] at hsum
  simp only [GCert.factors, List.map_map, List.map_append, List.sum_append] at hsum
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
  have e2 : (G.extra.map (fun F => F.val b)) =
      G.extra.map ((fun p => p.2.eval (p.1.map b)) ∘ fun F => (F.scope, F.tbl)) := rfl
  have e3 : ((G.pen.map Step.out).map (fun F => F.val b)) =
      (G.pen.map Step.out).map ((fun p => p.2.eval (p.1.map b)) ∘ fun F => (F.scope, F.tbl)) := rfl
  rw [e1] at hinit
  rw [e3, List.map_map] at hpen0
  have hextra : G.extraVal b = (G.extra.map ((fun p => p.2.eval (p.1.map b)) ∘
      fun F => (F.scope, F.tbl))).sum := by rw [GCert.extraVal, e2]
  have horig' : b G.base.iorig = z 0 := getD_map_of_getElem? horig
  have hdelta : G.base.terms.map (fun T => T.deltaIdx b) = G.base.terms.map (fun T => T.deltaPt z) :=
    List.map_congr_left (fun T hT => Term.deltaIdx_eq (hterms T hT) z)
  rw [horig', hdelta] at hinit
  simp only [Function.comp_def] at hsum hpen0 hinit hextra
  rw [hextra]
  linarith

/-! ## Space-time bound -/

/-- **Generic bound.**  For a `p`-periodic space-time configuration `y`, periodic under `s`, all of
whose translates satisfy the constraints, the live points plus the extra terms (divided by `den`)
in `box v n × [0, p)` are at most `(c/den) p n² + K n p`. -/
theorem GCert.spaceTime_bound (G : GCert) (hV : G.base.validS G.s = true) (hS : G.Sound)
    (y : Pt → Bool) (p : ℕ)
    (hper : ∀ u, y (u + (0, 0, (p : ℤ))) = y u)
    (hsp : ∀ u, y (shiftS G.s u) = y u)
    (hcons : ∀ u, ∀ K ∈ G.base.cons, K.holdsPt (fun q => y (q + u)) = true)
    (v : ℤ × ℤ) (n : ℕ) :
    ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
        ((if y (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) +
          (G.extraVal (winPat G.base.W (fun q => y (q + (v.1 + i, v.2 + j, (t : ℤ))))) : ℝ) /
            G.base.den)
      ≤ (G.base.c : ℝ) / G.base.den * p * n ^ 2 + G.base.K * n * p := by
  have hden : (0 : ℝ) < G.base.den := by
    have := hV
    simp only [Cert.validS, Bool.and_eq_true, decide_eq_true_eq] at this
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
  have hloc : ∀ u, ((if y u then (1 : ℝ) else 0) +
      (G.extraVal (winPat G.base.W (fun q => y (q + u))) : ℝ) / G.base.den) +
      ∑ k ∈ (univ : Finset (Fin L.length)), (Gk k (u + L[k.1].d) - Gk k u) ≤
        (G.base.c : ℝ) / G.base.den := by
    intro u
    have hzper : ∀ q, (fun q => y (q + u)) (shiftS G.s q) = (fun q => y (q + u)) q := by
      intro q
      simp only
      rw [← hsp (q + u)]
      congr 1
      simp only [shiftS]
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
    rw [hsum]
    have h' : ((G.base.den : ℤ) * (bit (y u) : ℤ) +
        G.extraVal (winPat G.base.W (fun q => y (q + u))) +
        (L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum : ℝ) ≤ (G.base.c : ℝ) := by
      exact_mod_cast h
    have hb : (if y u then (1 : ℝ) else 0) = (bit (y u) : ℝ) := by
      cases y u <;> simp [bit]
    rw [hb]
    rw [show ((bit (y u) : ℝ) + (G.extraVal (winPat G.base.W (fun q => y (q + u))) : ℝ) /
        G.base.den) + ((L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum : ℝ) / G.base.den =
        ((G.base.den : ℝ) * (bit (y u) : ℝ) +
          (G.extraVal (winPat G.base.W (fun q => y (q + u))) : ℝ) +
          ((L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum : ℝ)) / G.base.den by
      field_simp]
    rw [div_le_div_iff_of_pos_right hden]
    push_cast at h'
    simp only [List.map_map, Function.comp_def] at h' ⊢
    push_cast
    linarith
  have := abstract_sound (univ : Finset (Fin L.length)) (fun k => L[k.1].d) Gk M hM p hperG
    (fun u => (if y u then (1 : ℝ) else 0) +
      (G.extraVal (winPat G.base.W (fun q => y (q + u))) : ℝ) / G.base.den)
    ((G.base.c : ℝ) / G.base.den) hloc v n
  convert this using 2
  unfold Cert.K
  rw [← Fin.sum_univ_fun_getElem L]

/-! ## Translation invariance of Life -/

theorem life_shift (x : Config) (s : ℤ × ℤ) (hx : ∀ w, x (w + s) = x w) (w : ℤ × ℤ) :
    life x (w + s) = life x w := by
  rw [life_apply, life_apply, liveNeighbors_eq, liveNeighbors_eq, hx w]
  congr 2
  refine List.map_congr_left (fun d _ => ?_)
  rw [show w + s + d = (w + d) + s by abel, hx]

theorem iterate_life_shift (x : Config) (s : ℤ × ℤ) (hx : ∀ w, x (w + s) = x w) :
    ∀ t w, (life^[t] x) (w + s) = (life^[t] x) w := by
  intro t
  induction t with
  | zero => exact hx
  | succ t ih =>
    intro w
    rw [Function.iterate_succ_apply']
    exact life_shift _ s ih w

theorem lift_shift (x : Config) (p : ℕ) (s : ℤ × ℤ) (hx : ∀ w, x (w + s) = x w) (u : Pt) :
    lift x p (shiftS s u) = lift x p u := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨s1, s2⟩ := s
  simp only [lift, shiftS, Prod.mk_add_mk, add_zero]
  have := iterate_life_shift x (s1, s2) hx ((c % (p : ℤ)).toNat) (a, b)
  simpa [Prod.mk_add_mk] using this

/-! ## Oscillators periodic under a translation -/

/-- **Oscillators with a period vector.**  If `x` is an oscillator of period `p` that is invariant
under the translation by `G.s`, and `G` is a checked generalized certificate with `life`
constraints and no extra terms, then the phase-averaged density of `x` is at most `c/den`
(up to `ε`). -/
theorem GCert.oscillator_density_le_periodic (G : GCert) (hV : G.base.validS G.s = true)
    (hS : G.Sound) (hextra : G.extra = [])
    (hlife : G.base.cons.all (fun K => K.kind == .life) = true)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (hsx : ∀ w, x (w + G.s) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ (G.base.c : ℝ) / G.base.den + ε := by
  have hden : (0 : ℝ) < G.base.den := by
    have := hV
    simp only [Cert.validS, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1.1.1
  have hsub : ∀ K ∈ G.base.cons, K.vis.Sublist offsetList := by
    intro K hK
    have := hV
    simp only [Cert.validS, Bool.and_eq_true, List.all_eq_true] at this
    have h := this.1.2 K hK
    simp only [LCon.validS, Bool.and_eq_true] at h
    exact List.isSublist_iff_sublist.mp h.2
  have hcons : ∀ u, ∀ K ∈ G.base.cons, K.holdsPt (fun q => lift x p (q + u)) = true := by
    intro u K hK
    have hk : K.kind = .life := by simpa using List.all_eq_true.mp hlife K hK
    exact holdsPt_life (lift x p) (fun i j t => lift_step x p hp hx i j t) K hk (hsub K hK) u
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (G.base.K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hb := G.spaceTime_bound hV hS (lift x p) p (lift_periodic x p)
    (lift_shift x p G.s hsx) hcons v n
  simp only [GCert.extraVal, hextra, List.map_nil, List.sum_nil, Int.cast_zero, zero_div,
    add_zero] at hb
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

/-! ## Density versus activity -/

/-- The number of cells of `S` at which `x` and `x'` differ. -/
def flips (x x' : Config) (S : Finset (ℤ × ℤ)) : ℕ := (S.filter (fun w => x w ≠ x' w)).card

/-- The fraction of cell-steps in `box v n` at which a cell changes state, over one period. -/
noncomputable def phaseAvgActivity (x : Config) (p : ℕ) (v : ℤ × ℤ) (n : ℕ) : ℝ :=
  (∑ t ∈ range p, (flips (life^[t] x) (life^[t + 1] x) (box v n) : ℝ)) / ((p : ℝ) * (n : ℝ) ^ 2)

/-- The activity table `-K [b₀ ≠ b₁]` on two cells. -/
def flipTree (K : ℕ) : VTree :=
  .node (.node (.leaf 0) (.leaf (-(K : ℤ)))) (.node (.leaf (-(K : ℤ))) (.leaf 0))

theorem flipTree_eval (K : ℕ) (b0 b1 : Bool) :
    (flipTree K).eval [b0, b1] = if b0 ≠ b1 then -(K : ℤ) else 0 := by
  cases b0 <;> cases b1 <;> simp [flipTree, VTree.eval]

theorem card_filter_box (P : ℤ × ℤ → Prop) [DecidablePred P] (v : ℤ × ℤ) (n : ℕ) :
    (((box v n).filter P).card : ℝ) =
      ∑ i ∈ range n, ∑ j ∈ range n, (if P (v.1 + i, v.2 + j) then (1 : ℝ) else 0) := by
  unfold _root_.box
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product, sum_Ico_int]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_Ico_int]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

/-- Over one period, flips measured against the previous generation equal flips measured against
the next one. -/
theorem flips_cyclic (x : Config) (p : ℕ) (hp : 0 < p) (hx : life^[p] x = x) (w : ℤ × ℤ) :
    ∑ t ∈ range p, (if lift x p (w.1, w.2, (t : ℤ) - 1) ≠ lift x p (w.1, w.2, (t : ℤ))
        then (1 : ℝ) else 0) =
      ∑ t ∈ range p, (if (life^[t] x) w ≠ (life^[t + 1] x) w then (1 : ℝ) else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hlast : lift x (m + 1) (w.1, w.2, ((0 : ℕ) : ℤ) - 1) = (life^[m] x) w := by
    simp only [lift]
    have h1 : (((0 : ℕ) : ℤ) - 1) % ((m + 1 : ℕ) : ℤ) = m := by
      have e : (((0 : ℕ) : ℤ) - 1) = (m : ℤ) + (-1) * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by push_cast; omega)
    rw [h1]
    simp
  have hfirst : lift x (m + 1) (w.1, w.2, ((0 : ℕ) : ℤ)) = x w := by
    rw [lift_layer x (m + 1) _ _ 0 (by omega)]
    rfl
  have hm : (life^[m + 1] x) w = x w := by rw [hx]
  congr 1
  · refine Finset.sum_congr rfl (fun t ht => ?_)
    have ht' := Finset.mem_range.mp ht
    have e : ((t + 1 : ℕ) : ℤ) - 1 = ((t : ℕ) : ℤ) := by push_cast; ring
    rw [e, lift_layer x (m + 1) _ _ t (by omega), lift_layer x (m + 1) _ _ (t + 1) (by omega)]
  · rw [hlast, hfirst, hm]

/-- **Density versus activity.**  Let `G` be a checked generalized certificate with `life`
constraints, no period vector, and one extra factor `-K [P(0 - e₃) ≠ P(0)]`.  Then every
oscillator satisfies `density ≤ c/den + (K/den) * activity` (up to `ε`), where the activity is the
fraction of cell-steps at which a cell changes state. -/
theorem GCert.oscillator_density_le_activity (G : GCert) (hV : G.base.validS G.s = true)
    (hS : G.Sound) (hs : G.s = (0, 0)) (K ib io : ℕ)
    (hext : G.extra = [⟨[ib, io], flipTree K⟩])
    (hib : G.base.W[ib]? = some (0, 0, -1)) (hio : G.base.W[io]? = some 0)
    (hlife : G.base.cons.all (fun K => K.kind == .life) = true)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤
        (G.base.c : ℝ) / G.base.den + (K : ℝ) / G.base.den * phaseAvgActivity x p v n + ε := by
  have hden : (0 : ℝ) < G.base.den := by
    have := hV
    simp only [Cert.validS, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1.1.1
  have hsub : ∀ K ∈ G.base.cons, K.vis.Sublist offsetList := by
    intro K hK
    have := hV
    simp only [Cert.validS, Bool.and_eq_true, List.all_eq_true] at this
    have h := this.1.2 K hK
    simp only [LCon.validS, Bool.and_eq_true] at h
    exact List.isSublist_iff_sublist.mp h.2
  have hcons : ∀ u, ∀ K ∈ G.base.cons, K.holdsPt (fun q => lift x p (q + u)) = true := by
    intro u K hK
    have hk : K.kind = .life := by simpa using List.all_eq_true.mp hlife K hK
    exact holdsPt_life (lift x p) (fun i j t => lift_step x p hp hx i j t) K hk (hsub K hK) u
  have hsp : ∀ u, lift x p (shiftS G.s u) = lift x p u := by
    intro u; rw [hs]; obtain ⟨a, b, c⟩ := u; simp [shiftS, Prod.mk_add_mk]
  -- the extra term at a translate
  have hextra : ∀ u : Pt, (G.extraVal (winPat G.base.W (fun q => lift x p (q + u))) : ℝ) =
      -(K : ℝ) * (if lift x p (u + (0, 0, -1)) ≠ lift x p u then 1 else 0) := by
    intro u
    simp only [GCert.extraVal, hext, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Factor.val]
    have h1 : winPat G.base.W (fun q => lift x p (q + u)) ib = lift x p (u + (0, 0, -1)) := by
      rw [winPat, getD_map_of_getElem? hib, add_comm]
    have h2 : winPat G.base.W (fun q => lift x p (q + u)) io = lift x p u := by
      rw [winPat, getD_map_of_getElem? hio, zero_add]
    simp only [List.map_cons, List.map_nil, h1, h2, flipTree_eval]
    split_ifs <;> simp
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (G.base.K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hb := G.spaceTime_bound hV hS (lift x p) p (lift_periodic x p) hsp hcons v n
  simp only [Finset.sum_add_distrib, hextra] at hb
  have hlive : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
      (if lift x p (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) =
        ∑ t ∈ range p, (liveCount (life^[t] x) (box v n) : ℝ) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [liveCount_box]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [lift_layer x p _ _ t (mem_range.mp ht)]
  have hflip : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
      (if lift x p ((v.1 + i, v.2 + j, (t : ℤ)) + (0, 0, -1)) ≠ lift x p (v.1 + i, v.2 + j, (t : ℤ))
        then (1 : ℝ) else 0) =
        ∑ t ∈ range p, (flips (life^[t] x) (life^[t + 1] x) (box v n) : ℝ) := by
    have e : ∀ (i j : ℕ) (t : ℕ), ((v.1 + i, v.2 + j, (t : ℤ)) + (0, 0, -1) : Pt) =
        (v.1 + i, v.2 + j, (t : ℤ) - 1) := by
      intro i j t; simp only [Prod.mk_add_mk, add_zero]; ring_nf
    simp only [e]
    calc _ = ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range p,
          (if lift x p (v.1 + i, v.2 + j, (t : ℤ) - 1) ≠ lift x p (v.1 + i, v.2 + j, (t : ℤ))
            then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range p,
          (if (life^[t] x) (v.1 + i, v.2 + j) ≠ (life^[t + 1] x) (v.1 + i, v.2 + j)
            then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
            (fun j _ => flips_cyclic x p hp hx (v.1 + i, v.2 + j)))
      _ = ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
          (if (life^[t] x) (v.1 + i, v.2 + j) ≠ (life^[t + 1] x) (v.1 + i, v.2 + j)
            then (1 : ℝ) else 0) := by
          rw [show (∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range p,
              (if (life^[t] x) (v.1 + i, v.2 + j) ≠ (life^[t + 1] x) (v.1 + i, v.2 + j)
                then (1 : ℝ) else 0)) = ∑ i ∈ range n, ∑ t ∈ range p, ∑ j ∈ range n,
              (if (life^[t] x) (v.1 + i, v.2 + j) ≠ (life^[t + 1] x) (v.1 + i, v.2 + j)
                then (1 : ℝ) else 0) from Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
          exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun t _ => by
          rw [flips, card_filter_box])
  rw [hlive] at hb
  have hb2 : ∑ t ∈ range p, (liveCount (life^[t] x) (box v n) : ℝ) ≤
      (G.base.c : ℝ) / G.base.den * p * n ^ 2 + G.base.K * n * p +
        (K : ℝ) / G.base.den * ∑ t ∈ range p, (flips (life^[t] x) (life^[t + 1] x) (box v n) : ℝ) := by
    have hneg : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
        -(K : ℝ) * (if lift x p ((v.1 + i, v.2 + j, (t : ℤ)) + (0, 0, -1)) ≠
          lift x p (v.1 + i, v.2 + j, (t : ℤ)) then 1 else 0) / G.base.den =
        -((K : ℝ) / G.base.den) *
          ∑ t ∈ range p, (flips (life^[t] x) (life^[t + 1] x) (box v n) : ℝ) := by
      rw [← hflip, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hneg] at hb
    linarith
  have hK : G.base.K / n ≤ ε := by
    rw [div_le_iff₀ hn']
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 := (div_lt_iff₀ hε).mp hN
    nlinarith [G.base.K_nonneg]
  have hd : phaseAvgDensity x p v n ≤ (G.base.c : ℝ) / G.base.den +
      (K : ℝ) / G.base.den * phaseAvgActivity x p v n + G.base.K / n := by
    unfold phaseAvgDensity phaseAvgActivity
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hb2
      _ = ((G.base.c : ℝ) / G.base.den + (K : ℝ) / G.base.den *
            ((∑ t ∈ range p, (flips (life^[t] x) (life^[t + 1] x) (box v n) : ℝ)) /
              ((p : ℝ) * (n : ℝ) ^ 2)) + G.base.K / n) * (p * n ^ 2) := by field_simp; ring
  linarith
