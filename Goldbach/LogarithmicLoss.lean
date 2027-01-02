module

public import Goldbach.PsiRecovery

/-!
# Following the constants to a moving line

The inversion proof with a variable shift gives the power one half at a cost of four logarithms.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

open MeasureTheory

theorem vertical_weight_integral {δ : ℝ} (hd : 0 < δ) :
    (∫ t : ℝ, (1+|t|)^(-(1+δ))) = 2/δ := by
  let f (t : ℝ) := t^(-(1+δ))
  have he : (fun t : ℝ => (Set.Ioi 1).indicator f (1+t)) =
      (Set.Ioi 0).indicator (fun t : ℝ => (1+t)^(-(1+δ))) := by
    funext t
    simp [Set.indicator,f]
  rw [integral_comp_abs (f := fun t : ℝ => (1+t)^(-(1+δ))),
    ← integral_indicator measurableSet_Ioi,← he,integral_add_left_eq_self,
    integral_indicator measurableSet_Ioi]
  unfold f
  rw [integral_Ioi_rpow_of_lt (by linarith : -(1+δ) < -1) zero_lt_one,Real.one_rpow,
    show -(1+δ)+1 = -δ by ring,neg_div_neg_eq]
  ring

theorem moving_line_majorant (hrh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℝ, 2 ≤ L →
      ∀ s : ℂ, 1/2 + 1/L ≤ s.re → s.re ≤ 2 →
      ‖regularKernel s‖ ≤ (A * L^3) * (1+|s.im|)^(-(2-1/L)) := by
  obtain ⟨A,ha,h⟩ := regularZeta_log_uniform hrh
  have hl := log_pos ha
  refine ⟨108*(log A + 2),by positivity,?_⟩
  intro L hL s hs hs'
  have hp : 0 < L := by linarith
  have hd : 0 < 1/L := by positivity
  have hb := lt_add_of_pos_right (1/2:ℝ) hd
  have hc : 0 < 12 / (1/2 + 1/L - 1/2)^2 := by rw [add_sub_cancel_left]; positivity
  apply (kernel_from_log hb hd ha hc (h _ hb) s hs hs').trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [add_sub_cancel_left, one_div, inv_pow, div_inv_eq_mul,div_inv_eq_mul]
  have hlog := le_mul_of_one_le_right hl.le (by linarith : 1 ≤ L)
  linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg L)]


theorem moving_interval (hrh : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 2 ≤ L → ∀ x : ℝ, 1 < x →
      |∫ u in Set.Ioc x (x+1), psiErrorRatio u| ≤ K * L^4 * x^((1/2+3/L)-1) := by
  obtain ⟨A,ha,h⟩ := moving_line_majorant hrh
  refine ⟨‖1/(2*π)‖ * (6*A),by positivity,?_⟩
  intro L hL x hx
  have hp : 0 < L := by linarith
  have hd : 0 < 1/L := by positivity
  have hd' : 2*(1/L) ≤ 1 := by rw [← mul_div_assoc]; exact (div_le_iff₀ hp).mpr (by linarith)
  have h₁ := increment_from_kernel hrh hd hd' (lt_add_of_pos_right (1/2:ℝ) hd)
    (by linarith) (h L hL) x hx
  rw [psiPrimitive,mellinPrimitive_sub psiErrorRatio_meas (fun _ => psiErrorRatio_bound)
    hx.le (by linarith),Complex.norm_real,Real.norm_eq_abs,vertical_weight_integral hd] at h₁
  apply h₁.trans_eq
  rw [show 1/2+1/L-1+2*(1/L) = 1/2+3/L-1 by ring,one_div L,div_inv_eq_mul]
  ring

theorem moving_rpow {x : ℝ} (hx : 1 < x) :
    x^((1:ℝ)/2+3/log x) = √x * exp 3 := by
  have hp := zero_lt_one.trans hx
  rw [Real.rpow_add hp,← sqrt_eq_rpow,Real.rpow_def_of_pos hp,
    mul_div_cancel₀ _ (log_pos hx).ne']

theorem psi_log_four_of_RH (hrh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, |Chebyshev.psi x-x| ≤ K*√x*(log x)^4 := by
  obtain ⟨K,hK,h⟩ := moving_interval hrh
  refine ⟨(2*K+2)*exp 3,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3,tendsto_log_atTop.eventually
    (eventually_ge_atTop 2)] with x hx hl
  have hx₁ : 1 < x := by linarith
  have hl₀ : 0 < log x := log_pos hx₁
  have h₀ := psi_error_of_intervals (by positivity : 0 ≤ 1/2+3/log x) (by positivity)
    (h (log x) hl) hx
  rw [moving_rpow hx₁] at h₀
  apply h₀.trans
  have hpow := one_le_pow₀ (show 1 ≤ log x by linarith) (n := 4)
  linarith only [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ √x * exp 3)]

end
end Goldbach
