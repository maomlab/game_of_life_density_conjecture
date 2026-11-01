import GolDensity.Assembly

/-!
# Single-phase bounds for period-2 oscillators (towards M5)

Elkies asked whether *each phase* of a period-2 oscillator has density at most `1/2`.
For period 2 the previous generation equals the next one, so the B3/S23 rule also determines
the previous generation from the current one (`CKind.lifeBack`).  A certificate whose terms are
purely spatial (`d = (d₁, d₂, 0)`) then bounds the density of a single phase.
-/

open Finset

/-- In a Life orbit of period 2, every `lifeBack` constraint holds at every translate. -/
theorem holdsPt_lifeBack (y : Pt → Bool)
    (hy : ∀ i j t, y (i, j, t + 1) = life (fun w => y (w.1, w.2, t)) (i, j))
    (hper2 : ∀ i j t, y (i, j, t + 2) = y (i, j, t))
    (K : LCon) (hk : K.kind = .lifeBack) (hsub : K.vis.Sublist offsetList) (u : Pt) :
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
  have hdown : z (down (a1, a2, a3)) = life L v := by
    simp only [hz, hL, hv]
    rw [← hy]
    have h2 := hper2 (a1 + u1) (a2 + u2) (a3 + u3 - 1)
    calc y ((a1, a2, a3) + (0, 0, -1) + (u1, u2, u3)) = y (a1 + u1, a2 + u2, a3 + u3 - 1) := by
          congr 1; simp only [Prod.mk_add_mk]; ext <;> simp <;> ring
      _ = y (a1 + u1, a2 + u2, a3 + u3 - 1 + 2) := h2.symm
      _ = y (a1 + u1, a2 + u2, a3 + u3 + 1) := by congr 2; ring
  have hcur : z (a1, a2, a3) = L v := rfl
  have hsum : (offsetList.map (fun d => bit (L (v + d)))).sum =
      (offsetList.map (fun o => bit (z (nbr (a1, a2, a3) o)))).sum := by
    congr 1
    exact List.map_congr_left (fun o _ => by rw [key o])
  unfold LCon.holdsPt
  rw [hk]
  simp only [ruleOK, LCon.target]
  rw [hdown, life_apply, liveNeighbors_eq, ← hcur, hsum]
  obtain ⟨e, he, hsplit⟩ := count_split (fun o => bit (z (nbr (a1, a2, a3) o)))
    (fun o => bit_le_one _) vis hsub
  rw [hsplit, List.any_eq_true]
  exact ⟨e, List.mem_range.mpr (by omega), by simp⟩

/-- **Single-phase bound for period-2 oscillators from a checked certificate** with `life` /
`lifeBack` constraints and purely spatial terms. -/
theorem Cert.phase_bound_p2 (C : Cert) (hV : C.valid = true) (hS : C.Sound)
    (hkind : C.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true)
    (hspatial : C.terms.all (fun T => T.d.2.2 == 0) = true)
    (x : Config) (hx : life (life x) = x) (v : ℤ × ℤ) (n : ℕ) (hn : 0 < n) :
    (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ (C.c : ℝ) / C.den + C.K / n := by
  have hden : (0 : ℝ) < C.den := by exact_mod_cast Cert.den_pos hV
  have hx2 : life^[2] x = x := by simpa using hx
  set y := lift x 2 with hydef
  have hy : ∀ i j t, y (i, j, t + 1) = life (fun w => y (w.1, w.2, t)) (i, j) :=
    fun i j t => lift_step x 2 (by norm_num) hx2 i j t
  have hper2 : ∀ i j t, y (i, j, t + 2) = y (i, j, t) := by
    intro i j t
    have := lift_periodic x 2 (i, j, t)
    simpa [Prod.mk_add_mk] using this
  have hcons : ∀ u, ∀ K ∈ C.cons, K.holdsPt (fun q => y (q + u)) = true := by
    intro u K hK
    have hk := List.all_eq_true.mp hkind K hK
    simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with hk | hk
    · exact holdsPt_life y hy K hk (sublist_of_valid hV hK) u
    · exact holdsPt_lifeBack y hy hper2 K hk (sublist_of_valid hV hK) u
  -- freeze time at 0
  set L := C.terms
  let flat : Pt → Pt := fun u => (u.1, u.2.1, 0)
  let G : Fin L.length → Pt → ℝ := fun k u =>
    (L[k.1].tbl.eval (L[k.1].pts.map (fun q => y (q + flat u))) : ℝ) / C.den
  let M : Fin L.length → ℝ := fun k => (L[k.1].tbl.bound : ℝ) / C.den
  have hM : ∀ k ∈ (univ : Finset (Fin L.length)), ∀ u, |G k u| ≤ M k := by
    intro k _ u
    simp only [G, M, abs_div, abs_of_pos hden]
    gcongr
    exact_mod_cast VTree.abs_eval_le _ _
  have hperG : ∀ k ∈ (univ : Finset (Fin L.length)), ∀ i j t,
      G k (i, j, t + ((1 : ℕ) : ℤ)) = G k (i, j, t) := fun _ _ _ _ _ => rfl
  have hloc : ∀ u, (if y (flat u) then (1 : ℝ) else 0) +
      ∑ k ∈ (univ : Finset (Fin L.length)), (G k (u + L[k.1].d) - G k u) ≤
        (C.c : ℝ) / C.den := by
    intro u
    have h := hS (fun q => y (q + flat u)) (hcons (flat u))
    simp only [zero_add] at h
    have hsum : ∑ k ∈ (univ : Finset (Fin L.length)), (G k (u + L[k.1].d) - G k u) =
        ((L.map (fun T => T.deltaPt (fun q => y (q + flat u)))).sum : ℝ) / C.den := by
      rw [← Fin.sum_univ_fun_getElem L, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hd0 : L[k.1].d.2.2 = 0 := by
        have := List.all_eq_true.mp hspatial L[k.1] (List.getElem_mem _)
        simpa using this
      have hf : (fun q => y (q + flat (u + L[k.1].d))) =
          (fun q => (fun q => y (q + flat u)) (q + L[k.1].d)) := by
        funext q
        congr 1
        rcases hdk : L[k.1].d with ⟨d1, d2, d3⟩
        rw [hdk] at hd0
        simp only at hd0
        subst hd0
        simp only [flat, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
        ext <;> simp <;> ring
      simp only [G, Term.deltaPt, Int.cast_sub, sub_div, hf]
    rw [hsum, le_div_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
    have h' : ((C.den : ℤ) * (bit (y (flat u)) : ℤ) +
        (L.map (fun T => T.deltaPt (fun q => y (q + flat u)))).sum : ℝ) ≤ (C.c : ℝ) := by
      exact_mod_cast h
    have hb : (if y (flat u) then (1 : ℝ) else 0) = (bit (y (flat u)) : ℝ) := by
      cases y (flat u) <;> simp [bit]
    rw [hb]
    push_cast at h'
    simp only [List.map_map, Function.comp_def] at h'
    linarith
  have hb := abstract_sound (univ : Finset (Fin L.length)) (fun k => L[k.1].d) G M hM 1 hperG
    (fun u => if y (flat u) then (1 : ℝ) else 0) ((C.c : ℝ) / C.den) hloc v n
  simp only [range_one, sum_singleton, Nat.cast_one, mul_one] at hb
  have hlayer : ∀ i j : ℤ, y (i, j, 0) = x (i, j) := by
    intro i j; simpa using lift_layer x 2 i j 0 (by norm_num)
  have hK : (∑ k ∈ (univ : Finset (Fin L.length)),
      2 * M k * (|((L[k.1].d).1 : ℝ)| + |((L[k.1].d).2.1 : ℝ)|)) = C.K := by
    unfold Cert.K
    rw [← Fin.sum_univ_fun_getElem L]
  rw [hK] at hb
  simp only [flat, hlayer] at hb
  rw [← liveCount_box] at hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := hb
    _ = ((C.c : ℝ) / C.den + C.K / n) * n ^ 2 := by field_simp

/-- `ε`-form of the single-phase bound. -/
theorem Cert.phase_density_le_p2 (C : Cert) (hV : C.valid = true) (hS : C.Sound)
    (hkind : C.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true)
    (hspatial : C.terms.all (fun T => T.d.2.2 == 0) = true)
    (x : Config) (hx : life (life x) = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ (C.c : ℝ) / C.den + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C.K / ε)
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  refine le_trans (C.phase_bound_p2 hV hS hkind hspatial x hx v n hn0) ?_
  have : C.K / n ≤ ε := by
    rw [div_le_iff₀ hn']
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 := (div_lt_iff₀ hε).mp hN
    nlinarith [C.K_nonneg]
  linarith
