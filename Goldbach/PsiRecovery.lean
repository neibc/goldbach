module

public import Goldbach.PsiIncrement

/-!
# Recovering pointwise bounds from unit intervals

Monotonicity handles jumps at both endpoints. We can take the same cutoff 3 for every exponent.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
namespace Goldbach
noncomputable section

theorem psiErrorRatio_integrable {x : ℝ} (hx : 1 < x) :
    IntegrableOn psiErrorRatio (Ioc x (x+1)) :=
  (bounded_integrableOn_Ioc psiErrorRatio_meas (fun _ => psiErrorRatio_bound) (x+1)).mono_set
    (Ioc_subset_Ioc_left hx.le)

theorem unit_const_value (x c : ℝ) : (∫ _u in Ioc x (x+1), c) = c := by
  rw [setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left zero_le_one,one_smul]

theorem psiErrorRatio_upper {x : ℝ} (hx : 1 < x) :
    Chebyshev.psi x - x ≤ |∫ u in Ioc x (x+1), psiErrorRatio u| * (x+1) := by
  by_cases h : Chebyshev.psi x - x ≤ 0
  · exact h.trans (by positivity)
  have hp : 0 < x+1 := by linarith
  rw [← div_le_iff₀ hp]
  apply le_trans _ (le_abs_self _)
  rw [← unit_const_value x ((Chebyshev.psi x-x)/(x+1))]
  refine setIntegral_mono_on (integrableOn_const
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (psiErrorRatio_integrable hx) measurableSet_Ioc ?_
  intro u hu
  have hu₀ := zero_lt_one.trans (hx.trans hu.1)
  apply (div_le_div_of_nonneg_left (le_of_not_ge h) hu₀ hu.2).trans
  exact div_le_div_of_nonneg_right (by linarith [Chebyshev.psi_mono hu.1.le,hu.2]) hu₀.le

theorem psiErrorRatio_lower {x : ℝ} (hx : 1 < x) :
    x+1 - Chebyshev.psi (x+1) ≤ |∫ u in Ioc x (x+1), psiErrorRatio u| * (x+1) + 2 := by
  let d := x+1 - Chebyshev.psi (x+1) - 2
  have he : x+1 - Chebyshev.psi (x+1) = d+2 := by unfold d; ring
  rw [he,add_le_add_iff_right]
  by_cases h : d ≤ 0
  · exact h.trans (by positivity)
  have hp : 0 < x+1 := by linarith
  rw [← div_le_iff₀ hp]
  apply le_trans _ (neg_le_abs _)
  rw [le_neg,← unit_const_value x (-(d/(x+1)))]
  refine setIntegral_mono_on (psiErrorRatio_integrable hx)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    measurableSet_Ioc ?_
  intro u hu
  have hu₀ := zero_lt_one.trans (hx.trans hu.1)
  apply le_trans _ (neg_le_neg (div_le_div_of_nonneg_left (le_of_not_ge h) hu₀ hu.2))
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith [Chebyshev.psi_mono hu.2,hu.1]) hu₀.le

theorem scale_unit_bound {x a K z : ℝ} (hx : 1 < x) (hK : 0 ≤ K)
    (hz : z ≤ K * x^(a-1)) : z * (x+1) ≤ 2*K*x^a := by
  have hp := zero_lt_one.trans hx
  calc
    _ ≤ K * x^(a-1) * (x+1) := mul_le_mul_of_nonneg_right hz (by positivity)
    _ ≤ K * x^(a-1) * (2*x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [Real.rpow_sub_one hp.ne']; field_simp

theorem psi_error_of_intervals {a K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (h : ∀ x : ℝ, 1 < x → |∫ u in Ioc x (x+1), psiErrorRatio u| ≤ K * x^(a-1))
    {x : ℝ} (hx : 3 ≤ x) :
    |Chebyshev.psi x - x| ≤ (2*K+2) * x^a := by
  have hx₁ : 1 < x := by linarith
  have hx₂ : 1 < x-1 := by linarith
  have hu := (psiErrorRatio_upper hx₁).trans (scale_unit_bound hx₁ hK (h x hx₁))
  have hl := (psiErrorRatio_lower hx₂).trans
    (add_le_add_left (scale_unit_bound hx₂ hK (h (x-1) hx₂)) 2)
  rw [sub_add_cancel] at hl
  have hs := Real.one_le_rpow hx₁.le ha
  have hm := Real.rpow_le_rpow (by linarith : 0 ≤ x-1) (by linarith : x-1 ≤ x) ha
  rw [abs_le]
  constructor
  · linarith only [hs,hl,mul_le_mul_of_nonneg_left hm hK]
  · linarith only [hs,hu]

theorem psi_error_of_RH (hrh : RiemannHypothesis) {a : ℝ} (ha : 1/2 < a) (ha' : a < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ K * x^a := by
  obtain ⟨K,hK,h⟩ := psiErrorRatio_interval hrh ha ha'
  exact ⟨2*K+2,by positivity,fun _ hx => psi_error_of_intervals (by linarith) hK h hx⟩

end
end Goldbach
