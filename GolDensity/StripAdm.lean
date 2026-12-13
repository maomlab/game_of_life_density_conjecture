import GolDensity.StripCount

/-!
# Admissible windows of period-2 configurations (ROADMAP B.13, `vls 0` of the core chain)

`admOK a b c` is the admissibility of a pair window with column codes `a, b, c` (columns `j - 1, j,
j + 1`, the code layout of `colCode`), cell by cell as `gol_density.pairwin.admissible_table`: for
every cell of the window and both directions of time, with `cnt` live neighbours inside the window
and `hid` neighbours outside it, some `e ≤ hid` makes the Life rule give the cell's state in the other
generation.  (`search` checks that `admList` is the window table of `pairwin`: 44 919 windows.)

`winIn_admList`: every window of a period-2 configuration is admissible.  With it,
`period2_density_half_of_core_chain_p2` needs nothing of the configuration but period 2: core rounds
from the admissible windows, certified by rank functions on locally sound skeletons, and a final
certificate with `η = 0` bound every period-2 configuration's density by `1/2`.
-/

namespace StripRegular

/-- The phase `t ∈ {0, 1}` of `x`. -/
def phase (x : Config) (t : ℕ) : Config := if t = 0 then x else life x

/-- Bit of the window with column codes `a, b, c` at column offset `u`, row offset `v` (both in
`{-1, 0, 1}`), phase `t`. -/
def wbit (a b c : ℕ) (u v : ℤ) (t : ℕ) : ℕ :=
  bitk (if u = -1 then a else if u = 0 then b else c) ((v + 1).toNat + 3 * t)

/-- Whether a cell offset lies in the window. -/
def inWin (p : ℤ × ℤ) : Bool := decide (-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)

/-- Admissibility of the cell `(u, v)` of the window in the direction of time from phase `t`. -/
def cellAdm (a b c : ℕ) (u v : ℤ) (t : ℕ) : Bool :=
  let vis := offsetList.filter fun d => inWin (u + d.1, v + d.2)
  let cnt := (vis.map fun d => wbit a b c (u + d.1) (v + d.2) t).sum
  (List.range (8 - vis.length + 1)).any fun e =>
    lifeRule (wbit a b c u v t == 1) (cnt + e) == (wbit a b c u v (1 - t) == 1)

/-- Admissibility of a window (`pairwin.admissible_table`). -/
def admOK (a b c : ℕ) : Bool :=
  [(-1 : ℤ), 0, 1].all fun u => [(-1 : ℤ), 0, 1].all fun v => [0, 1].all fun t => cellAdm a b c u v t

/-- The admissible windows, as a window list. -/
def admList (a b : ℕ) : List ℕ := (List.range 64).filter fun c => admOK a b c

theorem bitk_code (p0 p1 p2 p3 p4 p5 : Bool) (k : ℕ) (hk : k < 6) :
    bitk (b2n p0 + 2 * b2n p1 + 4 * b2n p2 + 8 * b2n p3 + 16 * b2n p4 + 32 * b2n p5) k =
      b2n ([p0, p1, p2, p3, p4, p5].getD k false) := by
  interval_cases k <;> cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;>
    decide

/-- The window bits of a configuration. -/
theorem wbit_colCode (x : Config) (j i u v : ℤ) (t : ℕ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1)
    (ht : t < 2) :
    wbit (colCode x (j - 1) i) (colCode x j i) (colCode x (j + 1) i) u v t =
      bit (phase x t (j + u, i + v)) := by
  have hcol : ∀ j' : ℤ, (colCode x j' i : ℕ) =
      b2n (x (j', i - 1)) + 2 * b2n (x (j', i)) + 4 * b2n (x (j', i + 1)) +
        8 * b2n (life x (j', i - 1)) + 16 * b2n (life x (j', i)) + 32 * b2n (life x (j', i + 1)) :=
    fun _ => rfl
  have hb : ∀ b : Bool, b2n b = bit b := fun _ => rfl
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  unfold wbit
  have hk : (v + 1).toNat + 3 * t < 6 := by omega
  have hv' : ∀ (j' : ℤ) (ju : j + u = j'), bitk (colCode x j' i) ((v + 1).toNat + 3 * t) =
      bit (phase x t (j + u, i + v)) := by
    intro j' ju
    rw [hcol, bitk_code _ _ _ _ _ _ _ hk, hb, ju]
    rcases (show v = -1 ∨ v = 0 ∨ v = 1 by omega) with rfl | rfl | rfl <;>
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;>
      simp [phase, sub_eq_add_neg]
  rcases (show u = -1 ∨ u = 0 ∨ u = 1 by omega) with rfl | rfl | rfl
  · rw [if_pos rfl]; exact hv' _ (by ring)
  · rw [if_neg (by norm_num), if_pos rfl]; exact hv' _ (by ring)
  · rw [if_neg (by norm_num), if_neg (by norm_num)]; exact hv' _ rfl

/-- A list sum split by a predicate. -/
theorem sum_filter_split {α : Type*} (L : List α) (P : α → Bool) (f : α → ℕ) :
    (L.map f).sum = ((L.filter P).map f).sum + ((L.filter fun a => !P a).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : P a = true
    · simp [h, ih]; ring
    · simp [h, ih]; ring

theorem sum_bit_le {α : Type*} (L : List α) (f : α → Bool) : (L.map fun a => bit (f a)).sum ≤ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : bit (f a) ≤ 1 := by unfold bit; split <;> omega
    omega

theorem offsetList_length : offsetList.length = 8 := rfl

/-- **Every cell of a window of a period-2 configuration is admissible.** -/
theorem cellAdm_of_period2 (x : Config) (hx : life (life x) = x) (j i u v : ℤ) (t : ℕ)
    (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) (ht : t < 2) :
    cellAdm (colCode x (j - 1) i) (colCode x j i) (colCode x (j + 1) i) u v t = true := by
  set y := phase x t
  set p : ℤ × ℤ := (j + u, i + v)
  have hother : life y p = phase x (1 - t) p := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp [y, phase]
    · simp [y, phase, hx]
  set P : ℤ × ℤ → Bool := fun d => inWin (u + d.1, v + d.2)
  have hsplit := sum_filter_split offsetList P (fun d => bit (y (p + d)))
  rw [← liveNeighbors_eq] at hsplit
  have hvis : ((offsetList.filter P).map fun d => bit (y (p + d))) =
      (offsetList.filter P).map fun d => wbit (colCode x (j - 1) i) (colCode x j i) (colCode x (j + 1) i)
        (u + d.1) (v + d.2) t := by
    refine List.map_congr_left fun ⟨d1, d2⟩ hd => ?_
    have hP := (List.mem_filter.mp hd).2
    simp only [P, inWin, decide_eq_true_eq] at hP
    rw [wbit_colCode x j i _ _ t ⟨hP.1, hP.2.1⟩ ⟨hP.2.2.1, hP.2.2.2⟩ ht]
    simp only [y, p, Prod.mk_add_mk, add_assoc]
  have hhid := sum_bit_le (offsetList.filter fun d => !P d) fun d => y (p + d)
  have hlen : (offsetList.filter P).length + (offsetList.filter fun d => !P d).length = 8 := by
    rw [← offsetList_length]
    have := List.length_eq_length_filter_add (l := offsetList) P
    omega
  have hcur := wbit_colCode x j i u v t hu hv ht
  have hnxt := wbit_colCode x j i u v (1 - t) hu hv (by omega)
  have hP : (offsetList.filter fun d => inWin (u + d.1, v + d.2)) = offsetList.filter P := rfl
  have hbeq : ∀ b : Bool, (bit b == 1) = b := fun b => by cases b <;> rfl
  unfold cellAdm
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  rw [hP]
  refine ⟨((offsetList.filter fun d => !P d).map fun d => bit (y (p + d))).sum, by omega, ?_⟩
  rw [hcur, hnxt, ← hvis, ← hsplit, hbeq, hbeq]
  show lifeRule (y p) (liveNeighbors y p) = phase x (1 - t) p
  rw [← hother]
  rfl

/-- **Every window of a period-2 configuration is admissible.** -/
theorem winIn_admList (x : Config) (hx : life (life x) = x) (j i : ℤ) : WinIn admList x j i := by
  unfold WinIn admList
  rw [List.contains_iff_mem, List.mem_filter, List.mem_range]
  refine ⟨(colCode x (j + 1) i).isLt, ?_⟩
  have e : j + 1 - 1 = j := by ring
  have hj : j = j - 1 + 1 := by ring
  unfold admOK
  simp only [List.all_eq_true, List.mem_cons, List.mem_nil_iff, or_false]
  intro u hu v hv t ht
  have h := cellAdm_of_period2 x hx j i u v t (by omega) (by omega) (by omega)
  exact h

open TabCert2 in
/-- **The period-2 density theorem from a core chain.**  If the core rounds `vls 0 ⊇ … ⊇ vls T`,
starting from (a superset of) the admissible windows, carry rank functions on locally sound skeletons,
and a numbered certificate with `η = 0` and a locally sound skeleton certifies `vls T`, then every
period-2 configuration has phase-averaged density eventually at most `1/2 + ε` for every `ε > 0`. -/
theorem period2_density_half_of_core_chain_p2 (vls : ℕ → ℕ → ℕ → List ℕ)
    (h0 : ∀ a b c, (admList a b).contains c = true → (vls 0 a b).contains c = true)
    (steps : ℕ → ℕ → ℕ → Option ℕ)
    (Invs : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (rs : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (Rs ds : ℕ → ℕ) (T : ℕ)
    (hR : ∀ t < T, RankOK (steps t) (vls t) (vls (t + 1)) (Invs t) (rs t) (Rs t))
    (hS : ∀ t < T, LSound2 (vls t) (steps t) (ds t))
    (Tc : TabCert2) (hvl : Tc.vlist = vls T) (hD : 0 < Tc.D) (hE : Edges Tc.cert) {d : ℕ}
    (hSc : LSound2 Tc.vlist Tc.step d) (B : ℝ) (hφ : ∀ k g, |(Tc.phi k g : ℝ)| ≤ B)
    (hψ : ∀ k, |(Tc.psi k : ℝ)| ≤ B) (hC : 0 ≤ Tc.C) (hη : Tc.eta = 0)
    (x : Config) (hx : life (life x) = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε :=
  period2_density_half_of_core_chain vls steps Invs rs Rs ds T hR hS Tc hvl hD hE hSc B hφ hψ hC hη x
    fun j i => h0 _ _ _ (winIn_admList x hx j i)

end StripRegular
