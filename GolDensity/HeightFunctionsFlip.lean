import GolDensity.HeightFunctions

/-!
# Flippable cycles (`prop:flip` of `paper/height_functions_period2`)

Reversing the edges of a directed cycle changes no in-degree.  More generally, call a set of edges
`z = (zH, zV)` *balanced* for an orientation `(oH, oV)` if at every cell as many edges of `z` point
in as point out.  Reversing a balanced set preserves every in-degree (`flip_indeg`), so it maps HB
orientations to HB orientations (`HBOrientation.flip`).  For a family `Z i` (`i : ι`, finite) of
pairwise disjoint balanced sets, every union `⋃_{i ∈ S} Z i` is balanced (`balanced_union`), and
distinct subsets `S` of the nonempty ones give distinct orientations (`flipFamily_injective`).
So one orientation with `k` edge-disjoint directed cycles yields `2^k` orientations with the same
in-degrees; on the covers of a torus this is the residual-entropy bound of `prop:flip`.

Conventions as in `HalfBoundaryOrientation`: `oH v` says that the edge from `v` to `v + (0, 1)`
points away from `v`, `oV v` the same for the edge to `v + (1, 0)`.
-/

namespace HalfBoundary

/-- Reverse the edges of `z`. -/
def flipO (o z : ℤ × ℤ → Bool) : ℤ × ℤ → Bool := fun v => xor (o v) (z v)

/-- Edges of `z` pointing into `v` under the orientation. -/
def zIn (oH oV zH zV : ℤ × ℤ → Bool) (v : ℤ × ℤ) : ℤ :=
  bi (zH v) * (1 - bi (oH v)) + bi (zV v) * (1 - bi (oV v)) +
    bi (zH (v - (0, 1))) * bi (oH (v - (0, 1))) + bi (zV (v - (1, 0))) * bi (oV (v - (1, 0)))

/-- Edges of `z` pointing out of `v` under the orientation. -/
def zOut (oH oV zH zV : ℤ × ℤ → Bool) (v : ℤ × ℤ) : ℤ :=
  bi (zH v) * bi (oH v) + bi (zV v) * bi (oV v) +
    bi (zH (v - (0, 1))) * (1 - bi (oH (v - (0, 1)))) +
      bi (zV (v - (1, 0))) * (1 - bi (oV (v - (1, 0))))

/-- `z` is balanced for the orientation: at every cell as many of its edges point in as out. -/
def Balanced (oH oV zH zV : ℤ × ℤ → Bool) : Prop :=
  ∀ v, zIn oH oV zH zV v = zOut oH oV zH zV v

/-- Reversing `z` changes the in-degree at `v` by (out-edges of `z`) − (in-edges of `z`). -/
theorem flip_indeg_eq (oH oV zH zV : ℤ × ℤ → Bool) (v : ℤ × ℤ) :
    (indeg (flipO oH zH) (flipO oV zV) v : ℤ) =
      indeg oH oV v + zOut oH oV zH zV v - zIn oH oV zH zV v := by
  rw [indeg_eq, indeg_eq]
  unfold zIn zOut flipO
  cases oH v <;> cases oV v <;> cases oH (v - (0, 1)) <;> cases oV (v - (1, 0)) <;>
    cases zH v <;> cases zV v <;> cases zH (v - (0, 1)) <;> cases zV (v - (1, 0)) <;>
    simp [bi]

/-- Reversing a balanced set preserves every in-degree. -/
theorem flip_indeg {oH oV zH zV : ℤ × ℤ → Bool} (hz : Balanced oH oV zH zV) (v : ℤ × ℤ) :
    indeg (flipO oH zH) (flipO oV zV) v = indeg oH oV v := by
  have h := flip_indeg_eq oH oV zH zV v
  rw [hz v] at h
  exact_mod_cast (by linarith : (indeg (flipO oH zH) (flipO oV zV) v : ℤ) = indeg oH oV v)

/-- Reversing a balanced set of an HB orientation gives an HB orientation. -/
def HBOrientation.flip {x : Config} (O : HBOrientation x) (zH zV : ℤ × ℤ → Bool)
    (hz : Balanced O.oH O.oV zH zV) : HBOrientation x where
  oH := flipO O.oH zH
  oV := flipO O.oV zV
  le_cap v := by rw [flip_indeg hz v]; exact O.le_cap v

/-! ## Families of disjoint balanced sets -/

section Family

variable {ι : Type*} [DecidableEq ι]

/-- The union of the sets `Z i`, `i ∈ S`. -/
def unionZ (Z : ι → ℤ × ℤ → Bool) (S : Finset ι) : ℤ × ℤ → Bool :=
  fun e => decide (∃ i ∈ S, Z i e = true)

/-- For pairwise disjoint sets, the indicator of the union is the sum of the indicators. -/
theorem bi_unionZ {Z : ι → ℤ × ℤ → Bool}
    (hdisj : ∀ i j e, i ≠ j → Z i e = true → Z j e = false) (S : Finset ι) (e : ℤ × ℤ) :
    bi (unionZ Z S e) = ∑ i ∈ S, bi (Z i e) := by
  induction S using Finset.induction_on with
  | empty => simp [unionZ, bi]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    unfold unionZ
    by_cases hza : Z a e = true
    · have hS : ¬ ∃ i ∈ S, Z i e = true := by
        rintro ⟨i, hi, hzi⟩
        have := hdisj a i e (fun h => ha (h ▸ hi)) hza
        rw [hzi] at this; exact Bool.noConfusion this
      simp [hza, hS, bi]
    · have hza' : Z a e = false := by simpa using hza
      simp [hza', bi]

variable (oH oV : ℤ × ℤ → Bool) (ZH ZV : ι → ℤ × ℤ → Bool)

theorem zIn_union (hH : ∀ i j e, i ≠ j → ZH i e = true → ZH j e = false)
    (hV : ∀ i j e, i ≠ j → ZV i e = true → ZV j e = false) (S : Finset ι) (v : ℤ × ℤ) :
    zIn oH oV (unionZ ZH S) (unionZ ZV S) v = ∑ i ∈ S, zIn oH oV (ZH i) (ZV i) v := by
  unfold zIn
  simp only [bi_unionZ hH, bi_unionZ hV, Finset.sum_mul, ← Finset.sum_add_distrib]

theorem zOut_union (hH : ∀ i j e, i ≠ j → ZH i e = true → ZH j e = false)
    (hV : ∀ i j e, i ≠ j → ZV i e = true → ZV j e = false) (S : Finset ι) (v : ℤ × ℤ) :
    zOut oH oV (unionZ ZH S) (unionZ ZV S) v = ∑ i ∈ S, zOut oH oV (ZH i) (ZV i) v := by
  unfold zOut
  simp only [bi_unionZ hH, bi_unionZ hV, Finset.sum_mul, ← Finset.sum_add_distrib]

/-- A union of pairwise disjoint balanced sets is balanced. -/
theorem balanced_union (hH : ∀ i j e, i ≠ j → ZH i e = true → ZH j e = false)
    (hV : ∀ i j e, i ≠ j → ZV i e = true → ZV j e = false)
    (hb : ∀ i, Balanced oH oV (ZH i) (ZV i)) (S : Finset ι) :
    Balanced oH oV (unionZ ZH S) (unionZ ZV S) := by
  intro v
  rw [zIn_union oH oV ZH ZV hH hV, zOut_union oH oV ZH ZV hH hV]
  exact Finset.sum_congr rfl (fun i _ => hb i v)

/-- The orientation obtained by reversing the sets `Z i`, `i ∈ S`. -/
def flipFamily (S : Finset ι) : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) :=
  (flipO oH (unionZ ZH S), flipO oV (unionZ ZV S))

/-- Every member of the family has the in-degrees of the original orientation. -/
theorem flipFamily_indeg (hH : ∀ i j e, i ≠ j → ZH i e = true → ZH j e = false)
    (hV : ∀ i j e, i ≠ j → ZV i e = true → ZV j e = false)
    (hb : ∀ i, Balanced oH oV (ZH i) (ZV i)) (S : Finset ι) (v : ℤ × ℤ) :
    indeg (flipFamily oH oV ZH ZV S).1 (flipFamily oH oV ZH ZV S).2 v = indeg oH oV v :=
  flip_indeg (balanced_union oH oV ZH ZV hH hV hb S) v

/-- Distinct subsets give distinct orientations, provided every set of the family is nonempty. -/
theorem flipFamily_injective (hH : ∀ i j e, i ≠ j → ZH i e = true → ZH j e = false)
    (hV : ∀ i j e, i ≠ j → ZV i e = true → ZV j e = false)
    (hne : ∀ i, ∃ e, ZH i e = true ∨ ZV i e = true) :
    Function.Injective (flipFamily oH oV ZH ZV) := by
  intro S T hST
  by_contra hne'
  -- some index lies in exactly one of S, T
  have : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
    by_contra h
    push Not at h
    exact hne' (Finset.ext fun i => ⟨fun hi => (h i).1 hi, fun hi => (h i).2 hi⟩)
  obtain ⟨i, hi⟩ := this
  obtain ⟨e, he⟩ := hne i
  have key : ∀ (Z : ι → ℤ × ℤ → Bool),
      (∀ i j e, i ≠ j → Z i e = true → Z j e = false) → Z i e = true →
      unionZ Z S e ≠ unionZ Z T e := by
    intro Z hd hz
    have mem : ∀ U : Finset ι, unionZ Z U e = decide (i ∈ U) := by
      intro U
      unfold unionZ
      by_cases hiU : i ∈ U
      · simp only [hiU, decide_true, decide_eq_true_eq]; exact ⟨i, hiU, hz⟩
      · simp only [hiU, decide_false, decide_eq_false_iff_not]
        rintro ⟨j, hj, hzj⟩
        have := hd i j e (fun h => hiU (h ▸ hj)) hz
        rw [hzj] at this; exact Bool.noConfusion this
    rw [mem S, mem T]
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have xor_inj : ∀ (o a b : ℤ × ℤ → Bool), flipO o a e = flipO o b e → a e = b e := by
    intro o a b h
    unfold flipO at h
    cases ho : o e <;> cases ha : a e <;> cases hb : b e <;> simp_all
  rcases he with he | he
  · exact key ZH hH he (xor_inj oH _ _ (congrFun (congrArg Prod.fst hST) e))
  · exact key ZV hV he (xor_inj oV _ _ (congrFun (congrArg Prod.snd hST) e))

/-- **Flippable cycles** (`prop:flip`, local part).  An HB orientation with a finite family of
pairwise disjoint, nonempty, balanced edge sets (for instance edge-disjoint directed cycles) has, for
every subset of the family, an HB orientation obtained by reversing that subset, with the same
in-degree at every cell, and distinct subsets give distinct orientations. -/
theorem flippable_family {x : Config} (O : HBOrientation x)
    (hH : ∀ i j e, i ≠ j → ZH i e = true → ZH j e = false)
    (hV : ∀ i j e, i ≠ j → ZV i e = true → ZV j e = false)
    (hb : ∀ i, Balanced O.oH O.oV (ZH i) (ZV i))
    (hne : ∀ i, ∃ e, ZH i e = true ∨ ZV i e = true) :
    ∃ F : Finset ι → HBOrientation x,
      (∀ S v, indeg (F S).oH (F S).oV v = indeg O.oH O.oV v) ∧
      Function.Injective (fun S => ((F S).oH, (F S).oV)) := by
  refine ⟨fun S => O.flip (unionZ ZH S) (unionZ ZV S)
      (balanced_union O.oH O.oV ZH ZV hH hV hb S), fun S v => ?_, ?_⟩
  · exact flipFamily_indeg O.oH O.oV ZH ZV hH hV hb S v
  · exact flipFamily_injective O.oH O.oV ZH ZV hH hV hne

end Family

end HalfBoundary
