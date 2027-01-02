module

public import Goldbach.MellinPrimitive

/-!
# Identifying the regularized kernel

On the initial half-plane the integrated Chebyshev error has transform −(log f)′(s)/s².
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped ArithmeticFunction
namespace Goldbach
noncomputable section

def psiErrorRatio (t : ℝ) := (Chebyshev.psi t - t + 1) / t

def psiPrimitive := mellinPrimitive psiErrorRatio

theorem psiErrorRatio_meas : Measurable psiErrorRatio :=
  ((Chebyshev.psi_mono.measurable.sub measurable_id).add measurable_const).div measurable_id

theorem psiErrorRatio_bound {x : ℝ} (hx : 1 < x) :
    ‖psiErrorRatio x‖ ≤ Real.log 4 + 5 := by
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 4)
  rw [psiErrorRatio,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor
  · nlinarith [Chebyshev.psi_nonneg x]
  · linarith [Chebyshev.psi_le_const_mul_self hp.le]

theorem psiKernel_integrable {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(-s-1) * (Chebyshev.psi x:ℂ)) (Ioi 1) := by
  have hi := (linear_rightMellin hs).1
  have hm := Chebyshev.psi_mono.measurable
  apply (hi.norm.mul_const (Real.log 4+4)).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ := (zero_lt_one.trans (mem_Ioi.mp ht)).le
  rw [norm_mul,norm_real,Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
    norm_mul,norm_real,Real.norm_of_nonneg ht₀,mul_assoc,mul_comm t]
  exact mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self ht₀) (norm_nonneg _)

theorem psi_rightMellin {s : ℂ} (hs : 1 < s.re) :
    rightMellin (fun x => (Chebyshev.psi x:ℂ)) s =
      (-deriv riemannZeta s / riemannZeta s) / s := by
  have hn := (pos_re_ne_zero zero_le_one hs).1
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    LSeries_eq_mul_integral_of_nonneg (fun n => Λ n) zero_le_one hs
      mangoldt_sum_bound (fun _ => ArithmeticFunction.vonMangoldt_nonneg),
    mul_div_cancel_left₀ _ hn,rightMellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [psi_sum,ofReal_sum,neg_add,sub_eq_add_neg,mul_comm]

theorem constant_rightMellin {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(-s-1)) (Ioi 1) ∧
      (∫ x in Ioi (1:ℝ), (x:ℂ)^(-s-1)) = 1/s := by
  have hp : (-s-1).re < -1 := by simp; linarith
  refine ⟨integrableOn_Ioi_cpow_of_lt hp zero_lt_one,?_⟩
  rw [integral_Ioi_cpow_of_lt hp zero_lt_one,ofReal_one,one_cpow,sub_add_cancel,neg_div_neg_eq]

theorem psiErrorRatio_transform {s : ℂ} (hs : 1 < s.re) :
    rightMellin (fun x => x * (psiErrorRatio x:ℂ)) s = -logDeriv regularZeta s / s := by
  obtain ⟨hi,he⟩ := linear_rightMellin hs
  obtain ⟨hi',he'⟩ := constant_rightMellin hs
  have hv := shiftedLog_zeta hs 0 1
  simp only [shiftedLog,ofReal_zero,ofReal_one,sub_zero,sub_add_cancel] at hv
  have hsub : IntegrableOn (fun x : ℝ => (x:ℂ)^(-s-1) * (Chebyshev.psi x:ℂ) -
      (x:ℂ)^(-s-1) * x) (Ioi 1) := Integrable.sub (psiKernel_integrable hs) hi
  rw [hv,← psi_rightMellin hs,← he,← he',rightMellin,rightMellin,rightMellin,
    ← integral_sub (psiKernel_integrable hs) hi,← integral_add hsub hi']
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht₀ := ofReal_ne_zero.mpr (zero_lt_one.trans (mem_Ioi.mp ht)).ne'
  simp only [psiErrorRatio,ofReal_div,ofReal_add,ofReal_sub,ofReal_one,mul_div_cancel₀ _ ht₀]
  ring

theorem psiPrimitive_convergent {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent psiPrimitive (-s) :=
  mellinPrimitive_convergent (by positivity : 0 < Real.log 4+5)
    psiErrorRatio_meas (fun _ => psiErrorRatio_bound) hs

theorem psiPrimitive_eq {s : ℂ} (hs : 1 < s.re) :
    mellin psiPrimitive (-s) = regularKernel s := by
  rw [psiPrimitive,mellinPrimitive_eq (by positivity : 0 < Real.log 4+5)
    psiErrorRatio_meas (fun _ => psiErrorRatio_bound) hs,psiErrorRatio_transform hs,
    regularKernel,div_div,sq]

end
end Goldbach
