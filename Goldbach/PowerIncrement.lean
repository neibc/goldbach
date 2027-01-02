module

public import Goldbach.VerticalKernel

/-!
# Unit increments of complex powers

Interpolate the derivative and size estimates to retain an integrable power of the height.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
namespace Goldbach
noncomputable section

theorem cpow_unit_deriv {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : 0 < s.re)
    (hs' : s.re ≤ 1) :
    ‖((x+1:ℝ):ℂ)^s - (x:ℂ)^s‖ ≤ (1+|s.im|) * x^(s.re-1) := by
  have hx₀ : 0 < x := by linarith
  have hn : ‖s‖ ≤ 1+|s.im| := by
    apply (norm_le_abs_re_add_abs_im s).trans
    rw [abs_of_pos hs]
    exact add_le_add_left hs' _
  have hder (t : ℝ) (ht : t ∈ Icc x (x+1)) :
      HasDerivWithinAt (fun y : ℝ => (y:ℂ)^s) (s * (t:ℂ)^(s-1)) (Icc x (x+1)) t :=
    (hasDerivAt_ofReal_cpow_const (hx₀.trans_le ht.1).ne'
      (pos_re_ne_zero le_rfl hs).1).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc x (x+1)) :
      ‖s * (t:ℂ)^(s-1)‖ ≤ (1+|s.im|) * x^(s.re-1) := by
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hx₀.trans_le ht.1),sub_re,one_re]
    exact mul_le_mul hn (Real.rpow_le_rpow_of_nonpos hx₀ ht.1 (by linarith))
      (Real.rpow_nonneg (hx₀.trans_le ht.1).le _) (by positivity)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (convex_Icc x (x+1)) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  simpa using h

theorem cpow_unit_size {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : 0 < s.re) (hs' : s.re ≤ 1) :
    ‖((x+1:ℝ):ℂ)^s - (x:ℂ)^s‖ ≤ 3 * x^s.re := by
  have hx₀ : 0 < x := by linarith
  have h₁ := Real.rpow_le_rpow (by linarith : 0 ≤ x+1) (by linarith : x+1 ≤ 2*x) hs.le
  have h₂ : (2:ℝ)^s.re ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs'
  rw [Real.mul_rpow (by norm_num) hx₀.le] at h₁
  apply (norm_sub_le _ _).trans
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith),norm_cpow_eq_rpow_re_of_pos hx₀]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hx₀.le s.re)]

theorem interpolate_power {x T z b a : ℝ} (hx : 0 < x) (hT : 0 < T) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h₁ : z ≤ T * x^(b-1)) (h₂ : z ≤ 3 * x^b) :
    z ≤ 3 * x^(b-1+a) * T^(1-a) := by
  have h₃ : z ≤ 3 * (T*x^(b-1)) := h₁.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h := mul_le_mul (Real.rpow_le_rpow hz h₃ (sub_nonneg.mpr ha'))
    (Real.rpow_le_rpow hz h₂ ha) (by positivity) (by positivity)
  rw [← Real.rpow_add_of_nonneg hz (by linarith) ha,sub_add_cancel,Real.rpow_one] at h
  apply h.trans_eq
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow hT.le (by positivity),
    Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hx.le,← Real.rpow_mul hx.le]
  calc
    _ = (3^(1-a) * 3^a) * (x^((b-1)*(1-a)) * x^(b*a)) * T^(1-a) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<3),sub_add_cancel,Real.rpow_one,
        ← Real.rpow_add hx,show (b-1)*(1-a)+b*a = b-1+a by ring]

theorem cpow_unit_bound {x a : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : 0 < s.re) (hs' : s.re ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ‖((x+1:ℝ):ℂ)^s - (x:ℂ)^s‖ ≤ 3 * x^(s.re-1+a) * (1+|s.im|)^(1-a) :=
  interpolate_power (by linarith) (by positivity) (norm_nonneg _) ha ha'
    (cpow_unit_deriv hx hs hs') (cpow_unit_size hx hs hs')

end
end Goldbach
