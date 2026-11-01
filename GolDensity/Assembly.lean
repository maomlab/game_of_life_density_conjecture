import GolDensity.Checker

/-!
# From a checked certificate to density bounds (Milestone M2, part 3)

* `Cert.spaceTime_bound`: generic — for any time-periodic space-time configuration all of whose
  translates satisfy the constraints of a checked certificate.
* `Cert.oscillator_bound`: Life oscillators (space-time lift, `life` constraints).
* `Cert.static_bound`: static configurations with a degree bound (`deg m` constraints).
-/

open Finset

/-- The certificate's boundary constant: `∑ 2 (max |h|/den) (|d₁| + |d₂|)`. -/
noncomputable def Cert.K (C : Cert) : ℝ :=
  (C.terms.map (fun T => 2 * ((T.tbl.bound : ℝ) / C.den) * (|(T.d.1 : ℝ)| + |(T.d.2.1 : ℝ)|))).sum

theorem Cert.K_nonneg (C : Cert) : 0 ≤ C.K := by
  unfold Cert.K
  apply List.sum_nonneg
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨T, _, rfl⟩ := ha
  have : (0 : ℝ) ≤ C.den := Nat.cast_nonneg _
  positivity

theorem Cert.den_pos {C : Cert} (hV : C.valid = true) : 0 < C.den := by
  simp only [Cert.valid, Bool.and_eq_true, decide_eq_true_eq] at hV
  exact hV.1.1.1

/-- **Generic soundness.** Let `y` be a `p`-periodic space-time configuration such that every
translate of `y` satisfies the constraints of a checked certificate `C`. Then the number of live
points of `y` in `box v n × [0, p)` is at most `(c/den) p n² + K n p`. -/
theorem Cert.spaceTime_bound (C : Cert) (hV : C.valid = true) (hS : C.Sound) (y : Pt → Bool)
    (p : ℕ)
    (hper : ∀ u, y (u + (0, 0, (p : ℤ))) = y u)
    (hcons : ∀ u, ∀ K ∈ C.cons, K.holdsPt (fun q => y (q + u)) = true)
    (v : ℤ × ℤ) (n : ℕ) :
    ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
        (if y (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0)
      ≤ (C.c : ℝ) / C.den * p * n ^ 2 + C.K * n * p := by
  have hden : (0 : ℝ) < C.den := by exact_mod_cast Cert.den_pos hV
  set L := C.terms
  let G : Fin L.length → Pt → ℝ := fun k u =>
    (L[k.1].tbl.eval (L[k.1].pts.map (fun q => y (q + u))) : ℝ) / C.den
  let M : Fin L.length → ℝ := fun k => (L[k.1].tbl.bound : ℝ) / C.den
  have hM : ∀ k ∈ (univ : Finset (Fin L.length)), ∀ u, |G k u| ≤ M k := by
    intro k _ u
    simp only [G, M, abs_div, abs_of_pos hden]
    gcongr
    exact_mod_cast VTree.abs_eval_le _ _
  have hperG : ∀ k ∈ (univ : Finset (Fin L.length)), ∀ i j t,
      G k (i, j, t + p) = G k (i, j, t) := by
    intro k _ i j t
    simp only [G]
    congr 3
    refine List.map_congr_left (fun q _ => ?_)
    rw [← hper (q + (i, j, t))]
    congr 1
    obtain ⟨a, b, c⟩ := q
    simp only [Prod.mk_add_mk]
    ring_nf
  have hloc : ∀ u, (if y u then (1 : ℝ) else 0) +
      ∑ k ∈ (univ : Finset (Fin L.length)), (G k (u + L[k.1].d) - G k u) ≤ (C.c : ℝ) / C.den := by
    intro u
    have h := hS (fun q => y (q + u)) (hcons u)
    simp only [zero_add] at h
    have hsum : ∑ k ∈ (univ : Finset (Fin L.length)), (G k (u + L[k.1].d) - G k u) =
        ((L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum : ℝ) / C.den := by
      rw [← Fin.sum_univ_fun_getElem L, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hf : (fun q => y (q + (u + L[k.1].d))) = (fun q => (fun q => y (q + u)) (q + L[k.1].d)) := by
        funext q; congr 1; abel
      simp only [G, Term.deltaPt, Int.cast_sub, sub_div, hf]
    rw [hsum, le_div_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
    have h' : ((C.den : ℤ) * (bit (y u) : ℤ) + (L.map (fun T => T.deltaPt (fun q => y (q + u)))).sum
        : ℝ) ≤ (C.c : ℝ) := by exact_mod_cast h
    have hb : (if y u then (1 : ℝ) else 0) = (bit (y u) : ℝ) := by
      cases y u <;> simp [bit]
    rw [hb]
    push_cast at h'
    simp only [List.map_map, Function.comp_def] at h'
    linarith
  have := abstract_sound (univ : Finset (Fin L.length)) (fun k => L[k.1].d) G M hM p hperG
    (fun u => if y u then (1 : ℝ) else 0) ((C.c : ℝ) / C.den) hloc v n
  convert this using 2
  unfold Cert.K
  rw [← Fin.sum_univ_fun_getElem L]

/-! ## Oscillators -/

/-- Space-time lift of a configuration, with time taken modulo `p`. -/
def lift (x : Config) (p : ℕ) : Pt → Bool :=
  fun u => (life^[(u.2.2 % (p : ℤ)).toNat] x) (u.1, u.2.1)

theorem lift_periodic (x : Config) (p : ℕ) (u : Pt) :
    lift x p (u + (0, 0, (p : ℤ))) = lift x p u := by
  obtain ⟨a, b, c⟩ := u
  simp [lift, Prod.mk_add_mk]

theorem lift_layer (x : Config) (p : ℕ) (i j : ℤ) (t : ℕ) (ht : t < p) :
    lift x p (i, j, t) = (life^[t] x) (i, j) := by
  simp only [lift]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)]
  simp

theorem lift_step (x : Config) (p : ℕ) (hp : 0 < p) (hx : life^[p] x = x) (i j t : ℤ) :
    lift x p (i, j, t + 1) = life (fun w => lift x p (w.1, w.2, t)) (i, j) := by
  simp only [lift]
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h0 := Int.emod_nonneg t hp'.ne'
  have h1 := Int.emod_lt_of_pos t hp'
  have e : (t + 1) % (p : ℤ) = (t % p + 1) % p := (Int.emod_add_emod t p 1).symm
  rw [e]
  by_cases hlt : t % (p : ℤ) + 1 < p
  · rw [Int.emod_eq_of_lt (by omega) hlt]
    have : (t % (p : ℤ) + 1).toNat = (t % (p : ℤ)).toNat + 1 := by omega
    rw [this, Function.iterate_succ_apply']
  · have hp1 : t % (p : ℤ) + 1 = p := by omega
    rw [hp1, Int.emod_self]
    have : (t % (p : ℤ)).toNat + 1 = p := by omega
    rw [show ((0 : ℤ)).toNat = 0 from rfl, Function.iterate_zero, id]
    conv_lhs => rw [← hx, ← this, Function.iterate_succ_apply']

/-- Splitting the full neighbour count into the visible part and a hidden part. -/
theorem count_split (f : ℤ × ℤ → ℕ) (hf : ∀ o, f o ≤ 1) (vis : List (ℤ × ℤ))
    (h : vis.Sublist offsetList) :
    ∃ e, e ≤ 8 - vis.length ∧ (offsetList.map f).sum = (vis.map f).sum + e := by
  obtain ⟨l, hl⟩ := h.exists_perm_append
  refine ⟨(l.map f).sum, ?_, ?_⟩
  · have hlen := hl.length_eq
    simp only [List.length_append] at hlen
    have h8 : offsetList.length = 8 := rfl
    have : (l.map f).sum ≤ l.length := by
      have := List.sum_le_length_nsmul (l.map f) 1 (by
        intro a ha; simp only [List.mem_map] at ha; obtain ⟨o, _, rfl⟩ := ha; exact hf o)
      simpa using this
    omega
  · rw [(hl.map f).sum_eq, List.map_append, List.sum_append]

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

/-- In a Life orbit, every `life` constraint with a valid visible set holds at every
translate. -/
theorem holdsPt_life (y : Pt → Bool)
    (hy : ∀ i j t, y (i, j, t + 1) = life (fun w => y (w.1, w.2, t)) (i, j))
    (K : LCon) (hk : K.kind = .life) (hsub : K.vis.Sublist offsetList) (u : Pt) :
    K.holdsPt (fun q => y (q + u)) = true := by
  obtain ⟨kind, ⟨a1, a2, a3⟩, vis, ib, inext, ivis⟩ := K
  obtain ⟨u1, u2, u3⟩ := u
  simp only at hk hsub ⊢
  set z : Pt → Bool := fun q => y (q + (u1, u2, u3)) with hz
  set L : Config := fun w => y (w.1, w.2, a3 + u3) with hL
  set v : ℤ × ℤ := (a1 + u1, a2 + u2) with hv
  have key : ∀ o : ℤ × ℤ, z (nbr (a1, a2, a3) o) = L (v + o) := by
    intro o
    obtain ⟨o1, o2⟩ := o
    simp only [hz, hL, hv, nbr, Prod.mk_add_mk, add_zero]
    congr 1
    ext <;> simp <;> ring
  have hup : z (up (a1, a2, a3)) = life L v := by
    simp only [hz, hL, hv]
    rw [← hy]
    congr 1
    simp only [up, Prod.mk_add_mk, add_zero]
    ext <;> simp <;> ring
  have hcur : z (a1, a2, a3) = L v := rfl
  have hsum : (offsetList.map (fun d => bit (L (v + d)))).sum =
      (offsetList.map (fun o => bit (z (nbr (a1, a2, a3) o)))).sum := by
    congr 1
    exact List.map_congr_left (fun o _ => by rw [key o])
  unfold LCon.holdsPt
  rw [hk]
  simp only [ruleOK, LCon.target]
  rw [hup, life_apply, liveNeighbors_eq, ← hcur, hsum]
  obtain ⟨e, he, hsplit⟩ := count_split (fun o => bit (z (nbr (a1, a2, a3) o)))
    (fun o => bit_le_one _) vis hsub
  rw [hsplit, List.any_eq_true]
  exact ⟨e, List.mem_range.mpr (by omega), by simp⟩

theorem sublist_of_valid {C : Cert} (hV : C.valid = true) {K : LCon} (hK : K ∈ C.cons) :
    K.vis.Sublist offsetList := by
  simp only [Cert.valid, Bool.and_eq_true, List.all_eq_true] at hV
  have := hV.1.2 K hK
  simp only [LCon.valid, Bool.and_eq_true] at this
  exact List.isSublist_iff_sublist.mp this.2

/-- **Oscillator bound from a checked certificate with `life` constraints.** -/
theorem Cert.oscillator_bound (C : Cert) (hV : C.valid = true) (hS : C.Sound)
    (hlife : C.cons.all (fun K => K.kind == .life) = true)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (v : ℤ × ℤ) (n : ℕ) (hn : 0 < n) :
    phaseAvgDensity x p v n ≤ (C.c : ℝ) / C.den + C.K / n := by
  have hden : (0 : ℝ) < C.den := by exact_mod_cast Cert.den_pos hV
  have hcons : ∀ u, ∀ K ∈ C.cons, K.holdsPt (fun q => lift x p (q + u)) = true := by
    intro u K hK
    have hk : K.kind = .life := by simpa using List.all_eq_true.mp hlife K hK
    exact holdsPt_life (lift x p) (fun i j t => lift_step x p hp hx i j t) K hk
      (sublist_of_valid hV hK) u
  have hb := Cert.spaceTime_bound C hV hS (lift x p) p (lift_periodic x p) hcons v n
  have hlhs : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
      (if lift x p (v.1 + i, v.2 + j, (t : ℤ)) then (1 : ℝ) else 0) =
        ∑ t ∈ range p, (liveCount (life^[t] x) (box v n) : ℝ) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [liveCount_box]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [lift_layer x p _ _ t (mem_range.mp ht)]
  rw [hlhs] at hb
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold phaseAvgDensity
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := hb
    _ = ((C.c : ℝ) / C.den + C.K / n) * (p * n ^ 2) := by field_simp

/-- `ε`-form of the oscillator bound. -/
theorem Cert.oscillator_density_le (C : Cert) (hV : C.valid = true) (hS : C.Sound)
    (hlife : C.cons.all (fun K => K.kind == .life) = true)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ (C.c : ℝ) / C.den + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C.K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  refine le_trans (C.oscillator_bound hV hS hlife p hp x hx v n hn0) ?_
  have : C.K / n ≤ ε := by
    rw [div_le_iff₀ hn']
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 := (div_lt_iff₀ hε).mp hN
    nlinarith [C.K_nonneg]
  linarith

/-! ## Static configurations with a degree bound -/

theorem holdsPt_deg (x : Config) (m : ℕ) (hx : ∀ v, x v = true → liveNeighbors x v ≤ m)
    (K : LCon) (hk : K.kind = .deg m) (hsub : K.vis.Sublist offsetList) (u : Pt) :
    K.holdsPt (fun q => x ((q + u).1, (q + u).2.1)) = true := by
  obtain ⟨kind, ⟨a1, a2, a3⟩, vis, ib, inext, ivis⟩ := K
  obtain ⟨u1, u2, u3⟩ := u
  simp only at hk hsub ⊢
  set z : Pt → Bool := fun q => x ((q + (u1, u2, u3)).1, (q + (u1, u2, u3)).2.1) with hz
  set v : ℤ × ℤ := (a1 + u1, a2 + u2) with hv
  have key : ∀ o : ℤ × ℤ, z (nbr (a1, a2, a3) o) = x (v + o) := by
    intro o
    obtain ⟨o1, o2⟩ := o
    simp only [hz, hv, nbr, Prod.mk_add_mk, add_zero]
    congr 1
    ext <;> simp <;> ring
  have hsum : (offsetList.map (fun d => bit (x (v + d)))).sum =
      (offsetList.map (fun o => bit (z (nbr (a1, a2, a3) o)))).sum := by
    congr 1
    exact List.map_congr_left (fun o _ => by rw [key o])
  unfold LCon.holdsPt
  rw [hk]
  simp only [ruleOK, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  by_cases hb : z (a1, a2, a3) = true
  · right
    have h1 := hx v hb
    rw [liveNeighbors_eq, hsum] at h1
    obtain ⟨e, _, hsplit⟩ := count_split (fun o => bit (z (nbr (a1, a2, a3) o)))
      (fun o => bit_le_one _) vis hsub
    omega
  · left; simpa using hb

/-- **Density bound for static configurations with a degree bound.** -/
theorem Cert.static_bound (C : Cert) (hV : C.valid = true) (hS : C.Sound) (m : ℕ)
    (hdeg : C.cons.all (fun K => K.kind == .deg m) = true)
    (x : Config) (hx : ∀ v, x v = true → liveNeighbors x v ≤ m) (v : ℤ × ℤ) (n : ℕ)
    (hn : 0 < n) :
    (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ (C.c : ℝ) / C.den + C.K / n := by
  have hden : (0 : ℝ) < C.den := by exact_mod_cast Cert.den_pos hV
  set y : Pt → Bool := fun u => x (u.1, u.2.1) with hy
  have hcons : ∀ u, ∀ K ∈ C.cons, K.holdsPt (fun q => y (q + u)) = true := by
    intro u K hK
    have hk : K.kind = .deg m := by simpa using List.all_eq_true.mp hdeg K hK
    exact holdsPt_deg x m hx K hk (sublist_of_valid hV hK) u
  have hper : ∀ u, y (u + (0, 0, ((1 : ℕ) : ℤ))) = y u := by
    intro u; obtain ⟨a, b, c⟩ := u; simp [hy, Prod.mk_add_mk]
  have hb := Cert.spaceTime_bound C hV hS y 1 hper hcons v n
  simp only [range_one, sum_singleton, hy, Nat.cast_one, mul_one] at hb
  rw [← liveCount_box] at hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := hb
    _ = ((C.c : ℝ) / C.den + C.K / n) * n ^ 2 := by field_simp

/-- `ε`-form of the static bound. -/
theorem Cert.static_density_le (C : Cert) (hV : C.valid = true) (hS : C.Sound) (m : ℕ)
    (hdeg : C.cons.all (fun K => K.kind == .deg m) = true)
    (x : Config) (hx : ∀ v, x v = true → liveNeighbors x v ≤ m) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ (C.c : ℝ) / C.den + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C.K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  refine le_trans (C.static_bound hV hS m hdeg x hx v n hn0) ?_
  have : C.K / n ≤ ε := by
    rw [div_le_iff₀ hn']
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 := (div_lt_iff₀ hε).mp hN
    nlinarith [C.K_nonneg]
  linarith
