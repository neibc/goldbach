module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A coupling for one reflected pair

Remove the distinguished pair of labels and keep both marginal
distributions. This is the finite probability calculation only. There
are no prime-distribution or infinite selection assumptions here.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def switchSign (P B i : ι) : ℝ := (if i = P then 1 else 0) - (if i = B then 1 else 0)

def avoidCell (P B : ι) (u v : ι → ℝ) (i j : ι) : ℝ :=
  u i * v j - u P * v P * switchSign P B i * switchSign P B j

theorem switch_sum {S : Finset ι} {P B : ι} (hp : P ∈ S) (hb : B ∈ S) (f : ι → ℝ) :
    ∑ i ∈ S, switchSign P B i * f i = f P - f B := by
  simp [switchSign,sub_mul,sum_sub_distrib,hp,hb]

theorem avoidCell_zero {P B : ι} (hne : P ≠ B) (u v : ι → ℝ) :
    avoidCell P B u v P P = 0 := by
  simp [avoidCell,switchSign,hne]

theorem avoidCell_nonneg {P B : ι} (hne : P ≠ B) {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (h : u P * v P ≤ u B * v B)
    (i j : ι) : 0 ≤ avoidCell P B u v i j := by
  by_cases hi : i = P
  · subst i
    by_cases hj : j = P
    · subst j
      rw [avoidCell_zero hne]
    by_cases hk : j = B
    · subst j
      simpa [avoidCell,switchSign,hne,hne.symm] using
        add_nonneg (mul_nonneg (hu P) (hv B)) (mul_nonneg (hu P) (hv P))
    simpa [avoidCell,switchSign,hj,hk] using mul_nonneg (hu P) (hv j)
  by_cases hbi : i = B
  · subst i
    by_cases hj : j = P
    · subst j
      simpa [avoidCell,switchSign,hne,hne.symm] using
        add_nonneg (mul_nonneg (hu B) (hv P)) (mul_nonneg (hu P) (hv P))
    by_cases hk : j = B
    · subst j
      simpa [avoidCell,switchSign,hne.symm] using sub_nonneg.mpr h
    simpa [avoidCell,switchSign,hj,hk] using mul_nonneg (hu B) (hv j)
  simpa [avoidCell,switchSign,hi,hbi] using mul_nonneg (hu i) (hv j)


theorem avoidCell_marginals {S : Finset ι} {P B : ι} (hp : P ∈ S) (hb : B ∈ S)
    {u v : ι → ℝ} (hu : ∑ i ∈ S, u i = 1) (hv : ∑ j ∈ S, v j = 1) :
    (∀ i, ∑ j ∈ S, avoidCell P B u v i j = u i) ∧
    (∀ j, ∑ i ∈ S, avoidCell P B u v i j = v j) := by
  have hs : ∑ i ∈ S, switchSign P B i = 0 := by
    simpa using switch_sum hp hb (fun _ => 1)
  constructor
  · intro i
    unfold avoidCell
    rw [sum_sub_distrib,← mul_sum,← mul_sum,hv,hs,mul_zero,mul_one,sub_zero]
  · intro j
    unfold avoidCell
    rw [sum_sub_distrib,← sum_mul,← sum_mul,← mul_sum,hu,hs,one_mul,mul_zero,
      zero_mul,sub_zero]


/-- The defect from independence factors through the differences
between the two labels in each test. -/
theorem avoidCell_test {S : Finset ι} {P B : ι} (hp : P ∈ S) (hb : B ∈ S)
    (u v f g : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, avoidCell P B u v i j * f i * g j) =
    (∑ i ∈ S, u i * f i) * (∑ j ∈ S, v j * g j) -
      u P * v P * (f P - f B) * (g P - g B) := by
  rw [← switch_sum hp hb f,← switch_sum hp hb g,
    mul_assoc (u P * v P), sum_mul_sum, sum_mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold avoidCell
  ring

/-- A test treating the distinguished label and the reserve label
equally on either side has exactly the independent expectation. -/
theorem avoidCell_preserves {S : Finset ι} {P B : ι} (hp : P ∈ S) (hb : B ∈ S)
    (u v f g : ι → ℝ) (h : f P = f B ∨ g P = g B) :
    (∑ i ∈ S, ∑ j ∈ S, avoidCell P B u v i j * f i * g j) =
      (∑ i ∈ S, u i * f i) * (∑ j ∈ S, v j * g j) := by
  rw [avoidCell_test hp hb]
  rcases h with h | h <;> simp [h]

end
end Goldbach
