module

public import Goldbach.PositiveMellin
public import Goldbach.ZetaShift
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A positive Mellin representation from a lower bound on ψ

Identify the Mellin integral on the real ray x > 1 by partial
summation of the von Mangoldt series.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory Asymptotics
open scoped ArithmeticFunction
namespace Goldbach
noncomputable section

theorem psi_sum (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n := by
  have he : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext k
    simp only [Finset.mem_Ioc,Finset.mem_Icc]
    omega
  rw [Chebyshev.psi,he]

theorem mangoldt_sum_bound :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
  apply Asymptotics.IsBigO.of_bound (Real.log 4 + 4)
  apply Eventually.of_forall
  intro n
  have he := psi_sum (n:ℝ)
  rw [Nat.floor_natCast] at he
  rw [← he,Real.rpow_one,Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)

theorem psi_mellin {x : ℝ} (hx : 1 < x) :
    (-deriv riemannZeta (x:ℂ) / riemannZeta x) / x =
      ((∫ t in Ioi (1 : ℝ), Chebyshev.psi t * t^(-x-1) : ℝ) : ℂ) := by
  have h : 1 < (x:ℂ).re := hx
  have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h,
    LSeries_eq_mul_integral_of_nonneg (fun n => Λ n) zero_le_one h
      mangoldt_sum_bound (fun _ => ArithmeticFunction.vonMangoldt_nonneg),
    mul_div_cancel_left₀ _ hn,← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have ht₀ := zero_le_one.trans (mem_Ioi.mp ht).le
  dsimp only
  rw [ofReal_mul,psi_sum,ofReal_sum,ofReal_cpow ht₀,ofReal_sub,ofReal_neg,ofReal_one,
    neg_add_rev,sub_eq_add_neg,add_comm (-1 : ℂ)]


theorem rpow_mellin {x b : ℝ} (hx : b < x) :
    IntegrableOn (fun t : ℝ => t^b * t^(-x-1)) (Ioi 1) ∧
    (∫ t in Ioi (1 : ℝ), t^b * t^(-x-1)) = 1/(x-b) := by
  have he : EqOn (fun t : ℝ => t^(b+(-x-1)))
      (fun t : ℝ => t^b * t^(-x-1)) (Ioi 1) := fun t ht =>
    Real.rpow_add (zero_lt_one.trans (mem_Ioi.mp ht)) _ _
  have hl : b+(-x-1) < -1 := by linarith
  refine ⟨(integrableOn_Ioi_rpow_of_lt hl zero_lt_one).congr_fun he measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,integral_Ioi_rpow_of_lt hl zero_lt_one,
    Real.one_rpow,show b+(-x-1)+1 = -(x-b) by ring, neg_div_neg_eq]

theorem psi_weight_integrable {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t => Chebyshev.psi t * t^(-x-1)) (Ioi 1) := by
  have hr := (rpow_mellin hx).1
  simp only [Real.rpow_one] at hr
  apply Integrable.mono_nonneg (hr.const_mul (Real.log 4 + 4))
  · exact (Chebyshev.psi_mono.measurable.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ := zero_le_one.trans (mem_Ioi.mp ht).le
    exact mul_nonneg (Chebyshev.psi_nonneg _) (Real.rpow_nonneg ht₀ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ := zero_le_one.trans (mem_Ioi.mp ht).le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self ht₀) (Real.rpow_nonneg ht₀ _)

theorem shiftedLog_positive {b K : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hk : ∀ t : ℝ, 1 < t → t - Chebyshev.psi t ≤ K * t^b) :
    positiveMellin (shiftedLog regularZeta b K) := by
  refine ⟨fun s hs => shiftedLog_analytic regularZeta_diff hb K s
    (hb'.trans_lt hs) (regularZeta_ne_zero hs),
    fun t => Chebyshev.psi t - t + K * t^b,fun t ht => ?_,?_⟩
  · linarith [hk t ht]
  intro x hx
  have h₁ := psi_weight_integrable hx
  obtain ⟨h₂,e₂⟩ := rpow_mellin hx
  simp only [Real.rpow_one] at h₂ e₂
  obtain ⟨h₃,e₃⟩ := rpow_mellin (hb'.trans_lt hx)
  simp only [add_mul,sub_mul,mul_assoc]
  refine ⟨(h₁.sub h₂).add (h₃.const_mul K),?_⟩
  have hsub : IntegrableOn (fun t => Chebyshev.psi t * t^(-x-1) - t * t^(-x-1))
      (Ioi 1) := h₁.sub h₂
  rw [integral_add hsub (h₃.const_mul K),integral_sub h₁ h₂,integral_const_mul,
    e₂,e₃,shiftedLog_zeta (s := (x:ℂ)) hx,psi_mellin hx]
  push_cast
  ring

end
end Goldbach
