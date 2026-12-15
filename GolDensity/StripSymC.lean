import GolDensity.StripSym
import GolDensity.StripCheck3C

/-!
# The orbit checker for coupled certificates (ROADMAP item 11, 2026-12-15)

`GolDensity/StripSym` checks one product vertex per orbit of the symmetries `{1, S, V, SV}` (generation
swap, vertical flip) for an uncoupled certificate (`TabCert2`).  Here the same for a coupled certificate
(`TabCert2C`): the window edge `(a, b, d)` carries the constant `xC a b d = eta - D chi(b) - cpl a b d`
(`GolDensity/StripCheck3C`), so it is computed per edge, and the coupling must be invariant under the
letter maps `swC`, `flC` (`cplSymOK`, a check on all `64³` letter triples).  The orbit lemmas of
`StripSym` that read the vertex test (`min_spec`, `uniq`, `h2_eq`) are restated here from the two facts
they use (the keys increase, each listed vertex has the least key of its orbit), so that they apply to the
coupled vertex test `vertOKSC`.  `edges_of_symC` gives `EdgesW (T.certSC S)`, and `density_sym` the
density bound for it (as `TabCert2C.density`).
-/

open Finset

namespace StripRegular

namespace TabCert2

variable {T : TabCert2} {S : SymData}

theorem keys_strict_of (hord : ∀ i, i + 1 < T.nv → T.key i < T.key (i + 1)) :
    ∀ i j, i < j → j < T.nv → T.key i < T.key j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact lt_trans (ih h (by omega)) (hord j hj)
    · subst h; exact hord i hj

theorem min_spec_of (hst : UpTo (T.stateOKS S) S.K) (hmin : ∀ i < T.nv, T.minOK S i = true) {i : ℕ}
    {u : VData} (hu : T.MatchesW i u) (hg : S.Good u) {t : ℕ} (ht : t < 4) :
    T.key i ≤ vkey (S.act t u).1 (S.act t u).2.1 (S.act t u).2.2.1 (S.act t u).2.2.2.1 (S.act t u).2.2.2.2 := by
  have hm := maps_of_state hst
  have h := hmin i hu.1
  simp only [minOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨m1, m2⟩, m3⟩ := h
  obtain ⟨hf, ha, hb, hk, hkk⟩ := decodeW hu
  obtain ⟨f, a, b, k, kk⟩ := u
  obtain ⟨ha', hb', hk', hkk'⟩ := hg
  dsimp only at hf ha hb hk hkk ha' hb' hk' hkk'
  have hsh : Nat.shiftRight (T.key i) 60 = if f then 1 else 0 := by
    rw [hu.2.1]; exact vkey_shift f ha' hb' hu.2.2.2.2.1 hu.2.2.2.2.2
  rw [hsh, ha, hb, hk, hkk, vkeyB_eq] at m1 m2 m3
  interval_cases t
  · exact le_of_eq hu.2.1
  · exact m1
  · exact m2
  · simp only [SymData.act3, SymData.actS, SymData.actV]
    rw [(hm _ hkk').2.2.2.2.1, (hm _ hk').2.2.2.2.1]
    exact m3

theorem uniq_of (hst : UpTo (T.stateOKS S) S.K) (hord : ∀ i, i + 1 < T.nv → T.key i < T.key (i + 1))
    (hmin : ∀ i < T.nv, T.minOK S i = true) {w : VData} (hw : S.Good w)
    {i1 i2 t1 t2 : ℕ} (ht1 : t1 < 4) (ht2 : t2 < 4) (h1 : T.MatchesW i1 (S.act t1 w))
    (h2 : T.MatchesW i2 (S.act t2 w)) : i1 = i2 := by
  have hm := maps_of_state hst
  have le : ∀ {i1 i2 t1 t2}, t1 < 4 → t2 < 4 → T.MatchesW i1 (S.act t1 w) → T.MatchesW i2 (S.act t2 w) →
      T.key i1 ≤ T.key i2 := by
    intro i1 i2 t1 t2 ht1 ht2 h1 h2
    have := min_spec_of hst hmin h1 (SymData.good_act hm hw ht1) (xor_lt t2 ht2 t1 ht1)
    rw [SymData.act_act hm hw (xor_lt t2 ht2 t1 ht1) ht1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    rw [h2.2.1]
    exact this
  have e := le_antisymm (le ht1 ht2 h1 h2) (le ht2 ht1 h2 h1)
  rcases lt_trichotomy i1 i2 with h | h | h
  · exact absurd e (ne_of_lt (keys_strict_of hord i1 i2 h h2.1))
  · exact h
  · exact absurd e.symm (ne_of_lt (keys_strict_of hord i2 i1 h h1.1))

end TabCert2

namespace TabCert2C

variable (T : TabCert2C) (S : SymData)

/-- The coupling of the windows with first letter `a` is invariant under `swC` and `flC`. -/
def cplSymRow (a : ℕ) : Bool :=
  (List.range 64).all fun b => (List.range 64).all fun d =>
    T.cpl (swC a) (swC b) (swC d) == T.cpl a b d && T.cpl (flC a) (flC b) (flC d) == T.cpl a b d

/-- The coupling is invariant under the letter symmetries. -/
def cplSymOK : Bool := (List.range 64).all T.cplSymRow

/-- The coupled test at a listed vertex `i` (as `TabCert2.vertOKS`, the edge constant `xC` per edge). -/
def vertOKSC (i : ℕ) : Bool :=
  (decide (T.nv ≤ i + 1) || decide (T.key i < T.key (i + 1))) &&
  (Nat.blt (T.kk1 i) S.K && Nat.blt (T.kk2 i) S.K && T.toTabCert2.minOK S i) &&
  (incr ((T.succ i).map Prod.fst) &&
    Nat.beq (lmask ((T.succ i).map Prod.fst)) (Nat.land (Nat.land (S.vm (T.ka i) (T.kb i)) (S.tm (T.kk1 i)))
      (S.bm (T.kk2 i)))) &&
  (T.succ i).all (fun dc => T.toTabCert2.stepS S (T.kb i) (T.kk1 i) (T.kk2 i) (S.hN i)
      (Int.toNat (-(T.xC (T.ka i) (T.kb i) dc.1))) (Int.toNat (T.xC (T.ka i) (T.kb i) dc.1)) dc) &&
  (!T.kf i || decide (-T.C ≤ T.hv i + T.psi (T.kk2 i) - T.psi (T.kk1 i)))

open Classical in
/-- The real certificate: `R2` is the union of the orbits of the listed vertices. -/
noncomputable def certSC : CertW (Fin 64) (Fin 16) (Option ℕ) :=
  { T.cert with
    R2 := fun f a b s ss => ∃ k kk t i, s = some k ∧ ss = some kk ∧ k < S.K ∧ kk < S.K ∧ t < 4 ∧
      T.toTabCert2.MatchesW i (S.act t (f, a, b, k, kk))
    h2 := fun f a b s ss => match s, ss with
      | some k, some kk => if h : ∃ i, ∃ t < 4, T.toTabCert2.MatchesW i (S.act t (f, a, b, k, kk)) then
          (T.hv (Nat.find h) : ℝ) / T.D else 0
      | _, _ => 0 }

variable {T S}

theorem cpl_act (hcs : T.cplSymOK = true) {a b d : ℕ} (ha : a < 64) (hb : b < 64) (hd : d < 64) {t : ℕ}
    (ht : t < 4) : T.cpl (SymData.actL t a) (SymData.actL t b) (SymData.actL t d) = T.cpl a b d := by
  have hS : ∀ {a b d}, a < 64 → b < 64 → d < 64 → T.cpl (swC a) (swC b) (swC d) = T.cpl a b d ∧
      T.cpl (flC a) (flC b) (flC d) = T.cpl a b d := by
    intro a b d ha hb hd
    have h := List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hcs) a
      (List.mem_range.mpr ha))) b (List.mem_range.mpr hb)) d (List.mem_range.mpr hd)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h
  interval_cases t
  · rfl
  · exact (hS ha hb hd).1
  · exact (hS ha hb hd).2
  · show T.cpl (swC (flC a)) (swC (flC b)) (swC (flC d)) = _
    rw [(hS (flC_lt a ha) (flC_lt b hb) (flC_lt d hd)).1, (hS ha hb hd).2]

theorem ord_of (hv : TabCert2.UpTo (T.vertOKSC S) T.nv) : ∀ i, i + 1 < T.nv → T.key i < T.key (i + 1) := by
  intro i hi
  have h := hv i (by omega)
  simp only [vertOKSC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.1.1.1.1 with h' | h'
  · omega
  · exact h'

theorem min_of (hv : TabCert2.UpTo (T.vertOKSC S) T.nv) : ∀ i < T.nv, T.toTabCert2.minOK S i = true := by
  intro i hi
  have h := hv i hi
  simp only [vertOKSC, Bool.and_eq_true] at h
  exact h.1.1.1.2.2

open Classical in
theorem h2_eqC (hst : TabCert2.UpTo (T.toTabCert2.stateOKS S) S.K) (hv : TabCert2.UpTo (T.vertOKSC S) T.nv)
    {f : Bool} {a b : Fin 64} {k kk : ℕ} (hk : k < S.K) (hkk : kk < S.K) {t i : ℕ} (ht : t < 4)
    (hi : T.toTabCert2.MatchesW i (S.act t (f, a, b, k, kk))) :
    (T.certSC S).h2 f a b (some k) (some kk) = (T.hv i : ℝ) / T.D := by
  have hw : S.Good (f, (a : ℕ), (b : ℕ), k, kk) := ⟨a.isLt, b.isLt, hk, hkk⟩
  have hex : ∃ i, ∃ t < 4, T.toTabCert2.MatchesW i (S.act t (f, (a : ℕ), (b : ℕ), k, kk)) := ⟨i, t, ht, hi⟩
  show (if h : ∃ i, ∃ t < 4, T.toTabCert2.MatchesW i (S.act t (f, (a : ℕ), (b : ℕ), k, kk)) then
    (T.hv (Nat.find h) : ℝ) / T.D else 0) = _
  split_ifs
  obtain ⟨t', ht', hm'⟩ := Nat.find_spec hex
  have e := TabCert2.uniq_of hst (ord_of hv) (min_of hv) hw ht' ht hm' hi
  congr 3
  convert e

open Classical in
/-- **Soundness of the coupled orbit checker.** -/
theorem edges_of_symC {Bh : ℤ} (hD : 0 < T.D) (hK : S.K ≤ 2 ^ 24) (hs : T.checkStart = true)
    (hf : T.toTabCert2.checkFirstS S = true) (hh : ∀ i, T.hv i = (S.hN i : ℤ) - Bh)
    (hp : ∀ k g, T.phi k g = (S.pN k g : ℤ) - S.Bp) (hvl : T.toTabCert2.vlistOK S.vm = true)
    (hws : T.toTabCert2.winSymOK = true) (hcs : T.cplSymOK = true)
    (hst : TabCert2.UpTo (T.toTabCert2.stateOKS S) S.K) (hv : TabCert2.UpTo (T.vertOKSC S) T.nv) :
    EdgesW (T.certSC S) := by
  have hm := TabCert2.maps_of_state hst
  have klt : ∀ {k g n}, k < S.K → g < 16 → T.step k g = some n → n < S.K :=
    fun hk hg hn => ((TabCert2.trans_spec hst hk hg).2.2.2.2 _ hn).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d0 ha hb
    simp only [certSC, cert, Option.bind_some] at ha hb ⊢
    obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hb
    have hs' := (List.all_eq_true.mp hs) d0 (List.mem_range.mpr d0.isLt)
    rw [TabCert.topN_eq, TabCert.botN_eq, hk', hkk] at hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
    rw [hk', hkk]
    refine ⟨⟨k, kk, rfl, rfl, hs'.1⟩, ?_⟩
    have := TabCert.div_le_div_D hD hs'.2
    push_cast at this ⊢
    rw [sub_div] at this
    exact this
  · intro d0 d1 r s ss hR hval ha hb
    obtain ⟨k, kk, rfl, rfl, hmem⟩ := hR
    simp only [certSC, cert, Option.bind_some] at ha hb hval ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨n, hn1, hn2⟩ := List.getElem_of_mem hmem
    have hf' := (List.all_eq_true.mp hf) n (List.mem_range.mpr hn1)
    rw [List.getElem?_eq_getElem hn1, hn2] at hf'
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hf'
    obtain ⟨⟨⟨hkK, hkkK⟩, hlist⟩, hall⟩ := hf'
    have hd1 : (d1 : ℕ) ∈ T.firsts d0 k kk :=
      T.mem_firsts d1.isLt hval (by rw [TabCert.topN_eq, hk2]; rfl) (by rw [TabCert.botN_eq, hkk2]; rfl)
    rw [← hlist] at hd1
    obtain ⟨⟨d1', c⟩, hdc, hd1'⟩ := List.mem_map.mp hd1
    simp only at hd1'
    subst hd1'
    have hok := (List.all_eq_true.mp hall) (d1, c) hdc
    have hk2' : T.step k (TabCert.topN d1) = some k2 := by rw [TabCert.topN_eq]; exact hk2
    have hkk2' : T.step kk (TabCert.botN d1) = some kk2 := by rw [TabCert.botN_eq]; exact hkk2
    unfold TabCert2.stepF at hok
    rw [hk2', hkk2'] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨hj, hkey⟩, hineq⟩ := hok
    have hk2K := klt hkK (topN_lt _) hk2'
    have hkk2K := klt hkkK (botN_lt _) hkk2'
    have hw' : S.Good (false, (d0 : ℕ), (d1 : ℕ), k2, kk2) := ⟨d0.isLt, d1.isLt, hk2K, hkk2K⟩
    have ht := Nat.mod_lt c (by norm_num : 4 > 0)
    have hkey' := TabCert2.tkey_spec hst hkK hkkK hk2' hkk2' false d0 ht
    simp only [Bool.false_eq_true, ↓reduceIte] at hkey'
    rw [hkey'] at hkey
    have hmj := TabCert2.matchesW_of hK (SymData.good_act hm hw' ht) hj hkey
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, c % 4, c / 4, rfl, rfl, hk2K, hkk2K, ht, hmj⟩, ?_⟩
    show (T.certSC S).h2 false d0 d1 (some k2) (some kk2) ≤ _
    rw [h2_eqC hst hv hk2K hkk2K ht hmj]
    have := TabCert.div_le_div_D hD hineq
    rw [TabCert.topN_eq, TabCert.botN_eq] at this
    push_cast at this ⊢
    rw [sub_div, add_div] at this
    exact this
  · intro f a b d s ss hR hval ha hb
    obtain ⟨k, kk, t, i, rfl, rfl, hk, hkk, ht, hmi⟩ := hR
    simp only [certSC, cert, Option.bind_some] at ha hb hval ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    have hk2' : T.step k (TabCert.topN d) = some k2 := by rw [TabCert.topN_eq]; exact hk2
    have hkk2' : T.step kk (TabCert.botN d) = some kk2 := by rw [TabCert.botN_eq]; exact hkk2
    have hk2K := klt hk (topN_lt _) hk2'
    have hkk2K := klt hkk (botN_lt _) hkk2'
    have hw : S.Good (f, (a : ℕ), (b : ℕ), k, kk) := ⟨a.isLt, b.isLt, hk, hkk⟩
    have hw' : S.Good (true, (b : ℕ), (d : ℕ), k2, kk2) := ⟨b.isLt, d.isLt, hk2K, hkk2K⟩
    obtain ⟨⟨he1, he2⟩, hwt⟩ := TabCert2.edge_act hst hp hw d.isLt ⟨hk2', hkk2'⟩ true ht
    obtain ⟨hf_, ha_, hb_, hk_, hkk_⟩ := TabCert2.decodeW hmi
    obtain ⟨hla, hlb, -⟩ := SymData.act_letters (S := S) t (f, (a : ℕ), (b : ℕ), k, kk)
    have hvi := hv i hmi.1
    simp only [vertOKSC, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hvi
    obtain ⟨⟨⟨⟨_, ⟨⟨hkK, hkkK⟩, _⟩⟩, ⟨hinc, hmask⟩⟩, hall⟩, _⟩ := hvi
    have hl := TabCert2.conts_of_mask' (a := T.ka i) (b := T.kb i) hvl (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (TabCert2.masks_of_state hst hkK).1 (TabCert2.masks_of_state hst hkkK).2
      hinc hmask
    have hd' := TabCert2.actL_lt d.isLt ht
    have hval' : T.valid (T.ka i) (T.kb i) (SymData.actL t d) = true := by
      rw [ha_, hb_, hla, hlb]; exact TabCert2.valid_act hws a.isLt b.isLt hval ht
    have hmem : SymData.actL t d ∈ T.conts (T.ka i) (T.kb i) (T.kk1 i) (T.kk2 i) :=
      T.mem_conts hval' (by rw [hk_, he1]; rfl) (by rw [hkk_, he2]; rfl)
    rw [← hl] at hmem
    obtain ⟨⟨d', c⟩, hdc, hd'eq⟩ := List.mem_map.mp hmem
    simp only at hd'eq
    subst hd'eq
    have hok := (List.all_eq_true.mp hall) (_, c) hdc
    unfold TabCert2.stepS at hok
    simp only at hok
    rw [topR_eq _ hd', botR_eq _ hd', hk_, hkk_, he1, he2] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, Nat.add_eq] at hok
    obtain ⟨⟨hj, hkey⟩, hineq⟩ := hok
    have e1 : Nat.div c 4 = c / 4 := rfl
    have e2 : Nat.mod c 4 = c % 4 := rfl
    rw [e1] at hj hineq hkey
    rw [e2] at hkey
    have htc := Nat.mod_lt c (by norm_num : 4 > 0)
    have hkey' := TabCert2.tkey_spec hst (hk_ ▸ hkK) (hkk_ ▸ hkkK) he1 he2 true
      (S.act t (f, (a : ℕ), (b : ℕ), k, kk)).2.2.1 htc
    simp only [↓reduceIte] at hkey'
    rw [hb_] at hkey
    rw [hkey', hlb, ← TabCert2.act_tuple, SymData.act_act hm hw' htc ht] at hkey
    have hg := SymData.good_act hm hw' (TabCert2.xor_lt _ htc _ ht)
    have hmj := TabCert2.matchesW_of hK hg hj hkey
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, (c % 4) ^^^ t, c / 4, rfl, rfl, hk2K, hkk2K, TabCert2.xor_lt _ htc _ ht, hmj⟩, ?_⟩
    show (T.certSC S).h2 true b d (some k2) (some kk2) ≤ (T.certSC S).h2 f a b (some k) (some kk) + _ - _ + _ - _
    rw [h2_eqC hst hv hk2K hkk2K (TabCert2.xor_lt _ htc _ ht) hmj, h2_eqC hst hv hk hkk ht hmi]
    have hI := TabCert2.int_of_nat hh hp hineq
    have hw2 : T.wt (S.act t (f, (a : ℕ), (b : ℕ), k, kk)) (SymData.actL t d) =
        T.wt (f, (a : ℕ), (b : ℕ), k, kk) d := hwt
    simp only [TabCert2.wt] at hw2
    simp only [xC] at hI
    rw [ha_, hb_, hla, hlb, TabCert2.chiN_act b.isLt ht, cpl_act hcs a.isLt b.isLt d.isLt ht] at hI
    have hI' : T.hv (c / 4) ≤ T.hv i + (T.phi kk (TabCert.botN d) - T.phi k (TabCert.topN d)) +
        (T.eta - T.D * TabCert.chiN b - T.cpl a b d) := by
      rw [← hw2]; linarith
    have := TabCert.div_le_div_D hD hI'
    rw [TabCert.topN_eq, TabCert.botN_eq, TabCert.chiN_eq] at this
    push_cast at this ⊢
    have e : ((T.hv i : ℝ) + (T.phi kk (bot64 d) - T.phi k (top64 d)) + (T.eta - T.D * chi64 b - T.cpl a b d)) /
        T.D = (T.hv i : ℝ) / T.D + T.phi kk (bot64 d) / T.D - T.phi k (top64 d) / T.D + T.eta / T.D -
          (chi64 b + T.cpl a b d / T.D) := by
      have : (T.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
      ring
    rw [e] at this
    exact this
  · intro a b s ss hR
    obtain ⟨k, kk, t, i, rfl, rfl, hk, hkk, ht, hmi⟩ := hR
    have hw : S.Good (true, (a : ℕ), (b : ℕ), k, kk) := ⟨a.isLt, b.isLt, hk, hkk⟩
    obtain ⟨hf_, -, -, hk_, hkk_⟩ := TabCert2.decodeW hmi
    obtain ⟨-, -, hfl⟩ := SymData.act_letters (S := S) t (true, (a : ℕ), (b : ℕ), k, kk)
    have hvi := hv i hmi.1
    simp only [vertOKSC, Bool.and_eq_true] at hvi
    have ht' := hvi.2
    rw [hf_, hfl, hk_, hkk_] at ht'
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at ht'
    have hp' := TabCert2.psi_act hst hw ht
    show -((T.C : ℝ) / T.D) ≤ (T.certSC S).h2 true a b (some k) (some kk) + (T.psi kk : ℝ) / T.D -
      (T.psi k : ℝ) / T.D
    rw [h2_eqC hst hv hk hkk ht hmi]
    have : -T.C ≤ T.hv i + (T.psi kk - T.psi k) := by linarith
    have := TabCert.div_le_div_D hD this
    push_cast at this ⊢
    rw [add_div, sub_div, neg_div] at this
    linarith

/-- The word bound of `EdgesW` for the orbit certificate, in the fields of `T.cert` (the two share every
field but `R2` and `h2`). -/
theorem word_boundSC (hE : EdgesW (T.certSC S)) (col : ℕ → Fin 64) (w : ℕ)
    (hv : ∀ j, 1 ≤ j → j ≤ w + 1 → T.cert.valid (col (j - 1)) (col j) (col (j + 1)))
    (hal : ∀ n, n ≤ w + 3 → T.cert.alive (run T.cert.step T.cert.s0 (T.cert.top ∘ col) n) ∧
      T.cert.alive (run T.cert.step T.cert.s0 (T.cert.bot ∘ col) n)) :
    ∑ j ∈ Finset.Ico 1 (w + 2), (T.cert.chi (col (j - 1)) (col j) (col (j + 1)) - T.cert.η) ≤
      pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.bot ∘ col) (w + 3) -
        pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.top ∘ col) (w + 3) + T.cert.C :=
  word_boundW (T.certSC S) col hE w hv hal

/-- **The coupled strip inequality** (orbit certificate) for a configuration whose windows lie in the window set. -/
theorem row_boundSC (hE : EdgesW (T.certSC S)) (hS : Sound T.vlist T.step) (G : Bool → ℕ × ℕ × ℕ → ℤ)
    (hcpl : T.cplOK G = true) (y : Config) (hy : WinOK T.vlist y) (w : ℕ) (a i : ℤ) :
    ∑ j ∈ Ico a (a + ((w + 1 : ℕ) : ℤ)),
        ((StripBound.excess y (j, i) : ℝ) + cplAt (fun b q => (G b q : ℝ) / T.D) y (j, i)) ≤
      T.potW y w a (i + 1) - T.potW y w a i + (T.cert.C + T.cert.η * (w + 1)) := by
  set col : ℕ → Fin 64 := fun n => colCode y (a - 1 + n) i with hcol
  have e1 : ∀ j : ℕ, 1 ≤ j → a - 1 + ((j - 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) - 1 := by
    intro j hj; push_cast [Nat.cast_sub hj]; ring
  have e2 : ∀ j : ℕ, a - 1 + ((j + 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) + 1 := by intro j; push_cast; ring
  have hv : ∀ j, 1 ≤ j → j ≤ w + 1 → T.cert.valid (col (j - 1)) (col j) (col (j + 1)) := by
    intro j hj _
    show T.valid _ _ _ = true
    simp only [hcol, e1 j hj, e2 j]
    exact hy (a - 1 + (j : ℤ)) i
  have hal : ∀ n, n ≤ w + 3 → T.cert.alive (run T.cert.step T.cert.s0 (T.cert.top ∘ col) n) ∧
      T.cert.alive (run T.cert.step T.cert.s0 (T.cert.bot ∘ col) n) := by
    intro n _
    have et : (T.cert.top ∘ col) = fun m : ℕ => pairCode y (a - 1 + (m : ℤ)) i := by
      funext m; simp [cert, hcol, top64_colCode]
    have eb : (T.cert.bot ∘ col) = fun m : ℕ => pairCode y (a - 1 + (m : ℤ)) (i + 1) := by
      funext m; simp [cert, hcol, bot64_colCode]
    rw [et, eb]
    show (run T.cert.step T.cert.s0 _ n).isSome ∧ (run T.cert.step T.cert.s0 _ n).isSome
    rw [T.run_eq, T.run_eq]
    exact ⟨hS y hy a i n, hS y hy a (i + 1) n⟩
  have hb := word_boundSC hE col w hv hal
  have hchi : ∀ j ∈ Ico 1 (w + 2), T.cert.chi (col (j - 1)) (col j) (col (j + 1)) - T.cert.η =
      ((StripBound.excess y (a - 1 + (j : ℤ), i) : ℝ) +
        cplAt (fun b q => (G b q : ℝ) / T.D) y (a - 1 + (j : ℤ), i)) - T.cert.η := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    rw [T.cplAt_of_window G hcpl y hy]
    simp only [cert, hcol, e1 j hj1, e2 j, chi64_colCode]
  rw [sum_congr rfl hchi, sum_sub_distrib,
    sum_reindex (fun j => (StripBound.excess y (j, i) : ℝ) + cplAt (fun b q => (G b q : ℝ) / T.D) y (j, i)) a w]
    at hb
  have hp1 : pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.bot ∘ col) (w + 3) = T.potW y w a (i + 1) := by
    unfold potW; congr 1; funext n; simp [cert, hcol, bot64_colCode]
  have hp2 : pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.top ∘ col) (w + 3) = T.potW y w a i := by
    unfold potW; congr 1; funext n; simp [cert, hcol, top64_colCode]
  rw [hp1, hp2] at hb
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul] at hb
  push_cast at hb ⊢
  have : ((w + 2 - 1 : ℕ) : ℝ) = (w : ℝ) + 1 := by push_cast [Nat.add_sub_cancel]; ring
  linarith [this]

/-- **The density bound of an orbit-checked coupled certificate** (as `TabCert2C.density`).  If the window lists are closed under
the eight symmetries, the coupling table is `G_R ∘ R - G_R + G_F ∘ F - G_F` on every window and the
skeleton is sound, then every configuration with windows in the lists has phase-averaged density
eventually at most `1/2 + η/2 + ε` (`η = eta / D`, of either sign). -/
theorem density_sym (hD : 0 < T.D) (hE : EdgesW (T.certSC S)) (hS : Sound T.vlist T.step)
    (G : Bool → ℕ × ℕ × ℕ → ℤ) (hcpl : T.cplOK G = true) (hcl : closedGen T.vlist = true)
    (cmax : ℤ) (hcm : T.cplMaxOK cmax = true) (B : ℝ) (hφ : ∀ k g, |(T.phi k g : ℝ)| ≤ B)
    (hψ : ∀ k, |(T.psi k : ℝ)| ≤ B) (x : Config) (hx : WinOK T.vlist x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + (T.eta : ℝ) / (2 * T.D) + ε := by
  intro ε hε
  have hD' : (0 : ℝ) < T.D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ T.D := by exact_mod_cast hD
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hφ 0 0)
  have hdiv : ∀ z : ℤ, |(z : ℝ)| ≤ B → |(z : ℝ) / T.D| ≤ B := by
    intro z hz
    rw [abs_div, abs_of_pos hD']
    calc |(z : ℝ)| / T.D ≤ |(z : ℝ)| := div_le_self (abs_nonneg _) hD1
      _ ≤ B := hz
  have hBφ : ∀ (s : Option ℕ) (a : Fin 16), |T.cert.φ s a| ≤ B := by
    intro s a
    cases s with
    | none => show |(0 : ℝ)| ≤ B; simpa using hB0
    | some k => exact hdiv _ (hφ k a)
  have hBψ : ∀ s : Option ℕ, |T.cert.ψ s| ≤ B := by
    intro s
    cases s with
    | none => show |(0 : ℝ)| ≤ B; simpa using hB0
    | some k => exact hdiv _ (hψ k)
  set Cr : ℝ := T.cert.C with hCr
  set ηr : ℝ := T.cert.η with hηr
  obtain ⟨w, hw⟩ := exists_nat_gt (|Cr| / ε)
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  set Gr : Bool → ℕ × ℕ × ℕ → ℝ := fun b q => (G b q : ℝ) / T.D with hGr
  set Bc : ℝ := 1 + (max cmax 0 : ℤ) / T.D with hBc
  have hBc0 : 0 ≤ Bc := by
    have : (0 : ℝ) ≤ ((max cmax 0 : ℤ) : ℝ) / T.D := div_nonneg (by exact_mod_cast le_max_right _ _) hD'.le
    linarith
  have hf : ∀ s u, (StripBound.excess (x ∘ lmap s) u : ℝ) + cplAt Gr (x ∘ lmap s) u ≤ Bc := by
    intro s u
    have hy := winOK_lmap_gen hcl hx s
    have h1 : (StripBound.excess (x ∘ lmap s) u : ℝ) ≤ 1 := by
      exact_mod_cast StripBound.excess_le_one _ _
    rw [T.cplAt_of_window G hcpl _ hy u]
    have h2 := T.cpl_le cmax hcm _ hy u
    have h3 : ((T.cpl (colCode (x ∘ lmap s) (u.1 - 1) u.2) (colCode (x ∘ lmap s) u.1 u.2)
        (colCode (x ∘ lmap s) (u.1 + 1) u.2) : ℤ) : ℝ) ≤ ((max cmax 0 : ℤ) : ℝ) := by
      exact_mod_cast h2.trans (le_max_left _ _)
    have h4 := div_le_div_of_nonneg_right h3 hD'.le
    linarith
  obtain ⟨N, hN⟩ := period2_density_of_coupled_strips x Gr (w + 1) (by omega) (Cr + ηr * (w + 1))
    ((w + 3 + 1) * B) Bc hBc0 hf (fun s => T.potW (x ∘ lmap s) w)
    (fun s a i => by
      have := abs_pot_le T.cert.step T.cert.s0 T.cert.φ T.cert.ψ
        (fun n => pairCode (x ∘ lmap s) (a - 1 + n) i) (w + 3) B hBφ hBψ
      unfold potW; push_cast at this ⊢; linarith)
    (fun s a i => row_boundSC hE hS G hcpl (x ∘ lmap s) (winOK_lmap_gen hcl hx s) w a i)
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn v => (hN n hn v).trans ?_⟩
  have hηe : ηr = (T.eta : ℝ) / T.D := rfl
  have hsplit : (Cr + ηr * ((w : ℝ) + 1)) / (2 * ((w + 1 : ℕ) : ℝ)) = Cr / (2 * ((w : ℝ) + 1)) + ηr / 2 := by
    push_cast; field_simp
  have hCsmall : Cr / (2 * ((w : ℝ) + 1)) ≤ ε / 2 := by
    have h1 : |Cr| < ε * ((w : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp hw; nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self Cr]
  have : (T.eta : ℝ) / (2 * T.D) = ηr / 2 := by rw [hηe]; field_simp
  push_cast at hsplit ⊢
  rw [hsplit, this]
  linarith

end TabCert2C

end StripRegular
