module

public import Goldbach.LandauDisc
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Alternating derivatives from a one-sided estimate

For real x > 1 represent F(x) as an integral of a nonnegative
weight times t^(-x-1) on t > 1. A positive translation difference
preserves this property. Iterating and taking limits gives the signs
of all Taylor coefficients without differentiation under the integral.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped ComplexOrder
namespace Goldbach
noncomputable section

def positiveMellin (F : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, 1 < z.re → AnalyticAt ℂ F z) ∧
    ∃ w : ℝ → ℝ, (∀ t : ℝ, 1 < t → 0 ≤ w t) ∧ ∀ x : ℝ, 1 < x →
      IntegrableOn (fun t => w t * t ^ (-x-1)) (Ioi 1) ∧
      F x = ((∫ t in Ioi (1 : ℝ), w t * t ^ (-x-1) : ℝ) : ℂ)

theorem positiveMellin_step {F : ℂ → ℂ} (hf : positiveMellin F) {h : ℝ} (hh : 0 < h) :
    positiveMellin (fun z => F z - F (z+h)) := by
  obtain ⟨hol,w,hw,hw'⟩ := hf
  constructor
  · intro z hz
    have hshift : 1 < (z+h).re := by rw [add_re,ofReal_re]; linarith
    exact (hol z hz).sub ((hol (z+h) hshift).comp (f := fun z : ℂ => z+h) (analyticAt_id.add analyticAt_const))
  refine ⟨fun t => w t * (1 - t^(-h)),?_,?_⟩
  · exact fun t ht => mul_nonneg (hw t ht)
      (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith)))
  intro x hx
  obtain ⟨h₁,he₁⟩ := hw' x hx
  obtain ⟨h₂,he₂⟩ := hw' (x+h) (by linarith)
  have he : EqOn (fun t : ℝ => w t * t^(-x-1) - w t * t^(-(x+h)-1))
      (fun t : ℝ => w t * (1-t^(-h)) * t^(-x-1)) (Ioi 1) := by
    intro t ht
    have ht₀ := zero_lt_one.trans (mem_Ioi.mp ht)
    dsimp only
    rw [show -(x+h)-1 = -h+(-x-1) by ring,Real.rpow_add ht₀]
    ring
  refine ⟨(h₁.sub h₂).congr_fun he measurableSet_Ioi,?_⟩
  dsimp only
  rw [← ofReal_add,he₁,he₂,← setIntegral_congr_fun measurableSet_Ioi he,
    integral_sub h₁ h₂,ofReal_sub]

theorem analytic_iter_deriv {F : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticAt ℂ F c) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n F) c := by
  induction n with
  | zero => rwa [iteratedDeriv_zero]
  | succ n h => rw [iteratedDeriv_succ]; exact h.deriv

theorem right_real_puncture :
    Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact ofReal_ne_zero.mpr (mem_Ioi.mp hh).ne'

theorem positiveMellin_alternating {F : ℂ → ℂ} (hf : positiveMellin F)
    (x : ℝ) (hx : 1 < x) (n : ℕ) :
    0 ≤ (-1)^n * iteratedDeriv n F (x : ℂ) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨_,w,hw,hw'⟩ := hf
    rw [pow_zero,one_mul,iteratedDeriv_zero,(hw' x hx).2,zero_le_real]
    apply setIntegral_nonneg measurableSet_Ioi
    exact fun t ht => mul_nonneg (hw t ht)
      (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp ht).le) _)
  | succ n ih =>
    have h₀ := hf.1 (x:ℂ) (by simpa using hx)
    have hd := (analytic_iter_deriv h₀ n).differentiableAt.hasDerivAt
    have hl := ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp right_real_puncture).const_mul
      ((-1 : ℂ)^(n+1))
    rw [iteratedDeriv_succ]
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' := mem_Ioi.mp hh
    have hres := ih (positiveMellin_step hf hh')
    have h₁ := hf.1 ((x:ℂ)+h) (by rw [add_re,ofReal_re,ofReal_re]; linarith)
    have h₂ : AnalyticAt ℂ (fun z => F (z+h)) (x : ℂ) :=
      h₁.comp (f := fun z : ℂ => z+h) (analyticAt_id.add analyticAt_const)
    rw [iteratedDeriv_fun_sub h₀.contDiffAt h₂.contDiffAt,iteratedDeriv_comp_add_const] at hres
    have hh₀ : 0 ≤ (h : ℂ)⁻¹ := by rw [← ofReal_inv,zero_le_real]; positivity
    apply (mul_nonneg hh₀ hres).trans_eq
    simp only [Function.comp_apply,smul_eq_mul,pow_succ]
    ring

end
end Goldbach
