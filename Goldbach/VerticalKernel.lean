module

public import Goldbach.ZeroStrip
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Decay of the regularized kernel

The extra integration in the arithmetic variable yields a second denominator.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
namespace Goldbach
noncomputable section

def linePt (σ t : ℝ) : ℂ := σ + t * I

@[simp]
theorem linePt_re (σ t : ℝ) : (linePt σ t).re = σ := by simp [linePt]
@[simp]
theorem linePt_im (σ t : ℝ) : (linePt σ t).im = t := by simp [linePt]

theorem continuous_linePt (σ : ℝ) : Continuous (linePt σ) := by unfold linePt; fun_prop

def regularKernel (s : ℂ) : ℂ := -logDeriv regularZeta s / s^2

theorem regularKernel_diff (hrh : RiemannHypothesis) {s : ℂ} (hs : 1/2 < s.re) :
    DifferentiableAt ℂ regularKernel s := by
  have h := regularZeta_diff.analyticAt s
  have hl : DifferentiableAt ℂ (logDeriv regularZeta) s :=
    h.deriv.differentiableAt.div h.differentiableAt (regularZeta_region hrh hs)
  exact hl.neg.div (differentiableAt_id.pow 2)
    (pow_ne_zero 2 (pos_re_ne_zero (by norm_num) hs).1)

theorem log_square_majorant {A δ T : ℝ} (ha : 1 < A) (hd : 0 < δ) (ht : 1 ≤ T) :
    Real.log (A*T^2) ≤ (Real.log A + 2/δ) * T^δ := by
  have h : 0 < T := by linarith
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have h₁ := le_mul_of_one_le_right (Real.log_pos ha).le
    (Real.one_le_rpow ht hd.le)
  have h₂ := Real.log_le_rpow_div h.le hd
  push_cast
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₁,h₂]

theorem kernel_from_log {b δ A C : ℝ} (hb : 1/2 < b) (hd : 0 < δ) (ha : 1 < A) (hc : 0 < C)
    (h : ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 →
      ‖logDeriv regularZeta s‖ ≤ C * Real.log (A * (1+|s.im|)^2)) :
    ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 →
      ‖regularKernel s‖ ≤ 9 * (C * (Real.log A + 2/δ)) * (1+|s.im|) ^ (-(2-δ)) := by
  let D := C * (Real.log A + 2/δ)
  have hD : 0 < D := by have := Real.log_pos ha; unfold D; positivity
  intro s hs hs'
  let T := 1+|s.im|
  have ht : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have ht' : 0 < T := by linarith
  have hn : 0 < ‖s‖ := by linarith [re_le_norm s]
  have ht₃ : T ≤ 3*‖s‖ := by
    unfold T
    linarith [re_le_norm s,abs_im_le_norm s]
  have hsq : T^2 ≤ 9 * ‖s‖^2 := by nlinarith [pow_le_pow_left₀ ht'.le ht₃ 2]
  rw [regularKernel,norm_div,norm_neg,norm_pow,neg_sub,Real.rpow_sub ht',Real.rpow_two]
  calc
    _ ≤ D * T^δ / ‖s‖^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold D
      rw [mul_assoc]
      exact (h s hs hs').trans (mul_le_mul_of_nonneg_left
        (log_square_majorant ha hd ht) hc.le)
    _ ≤ _ := by
      change _ ≤ 9*D*(T^δ/T^2)
      field_simp
      linarith

theorem regularKernel_bound (hrh : RiemannHypothesis) {b δ : ℝ}
    (hb : 1/2 < b) (hd : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 →
      ‖regularKernel s‖ ≤ M * (1+|s.im|) ^ (-(2-δ)) := by
  obtain ⟨A,ha,C,hc,h⟩ := regularZeta_log_bound hrh hb
  have hl := Real.log_pos ha
  exact ⟨9 * (C * (Real.log A + 2/δ)),by positivity,kernel_from_log hb hd ha hc h⟩

end
end Goldbach
