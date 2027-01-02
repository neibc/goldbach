module

public import Goldbach.JointBounded

/-!
# A lower estimate from two pairs of linear sieve bounds

The product of the two lower bounds need not work. Combining three products yields a lower bound and a direct estimate for the total contribution of a table of remainder terms.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

theorem sieve_two_products {x y u v a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ u) (hv : y ≤ v) (ha : a ≤ x) (hb : b ≤ y) :
    a*v + u*b - u*v ≤ x*y := by
  have h₁ := mul_le_mul_of_nonneg_right ha (hy.trans hv)
  have h₂ := mul_le_mul_of_nonneg_left hb (hx.trans hu)
  have h₃ := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  linarith only [h₁,h₂,h₃]

theorem sieve_two_positive {A B a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (h₁ : u ≤ A) (h₂ : v ≤ B) (h : 1 < a/A + b/B) :
    0 < a*v + u*b - u*v := by
  have hs : 1 < a/u + b/v :=
    h.trans_le (add_le_add (div_le_div_of_nonneg_left ha.le hu h₁)
      (div_le_div_of_nonneg_left hb.le hv h₂))
  rw [div_add_div _ _ hu.ne' hv.ne',lt_div_iff₀ (mul_pos hu hv)] at hs
  linarith only [hs]

theorem sieve_product_error {ι κ : Type} (D : Finset ι) (E : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (r : ι → κ → ℝ) {C : ℝ}
    (ha : ∀ i ∈ D, |a i| ≤ C) (hb : ∀ j ∈ E, |b j| ≤ C) :
    |∑ i ∈ D, ∑ j ∈ E, a i * b j * r i j| ≤
      C*C * ∑ i ∈ D, ∑ j ∈ E, |r i j| := by
  simp only [mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i hi
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro j hj
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (ha i hi) (hb j hj) (abs_nonneg _) ((abs_nonneg _).trans (ha i hi)))
    (abs_nonneg _)

end
end Goldbach
