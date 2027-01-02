module

public import Goldbach.PsiPrimitive
public import Goldbach.VerticalShift
public import Mathlib.Analysis.MellinInversion

/-!
# A vertical representation of the integrated Chebyshev error

The inversion variable in Mathlib has real part −2. Reflection restores the usual sign convention.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
namespace Goldbach
noncomputable section

theorem psiPrimitive_line (t : ℝ) :
    mellin psiPrimitive (linePt (-2) t) = regularKernel (-(linePt (-2) t)) := by
  simpa only [neg_neg] using psiPrimitive_eq
    (s := -(linePt (-2) t)) (by simp)

theorem psiPrimitive_verticalIntegrable (hrh : RiemannHypothesis) :
    VerticalIntegrable (mellin psiPrimitive) (-2) := by
  have h : (fun t : ℝ => mellin psiPrimitive (linePt (-2) t)) =
      fun t : ℝ => regularKernel (-linePt (-2) t) := funext psiPrimitive_line
  change Integrable (fun t : ℝ => mellin psiPrimitive (linePt (-2) t))
  rw [h]
  obtain ⟨M,_,hu⟩ := regularKernel_bound hrh (by norm_num : (1:ℝ)/2 < 2)
    (by norm_num : (0:ℝ) < 1/2)
  apply line_integrable_of_decay (F := fun s => regularKernel (-s))
    (M := M) (by norm_num : (1:ℝ) < 2-1/2)
  · intro s hs
    exact (regularKernel_diff hrh (s := -s) (by rw [neg_re,hs]; norm_num)).comp s
      differentiableAt_id.neg
  · intro s hs
    have he : (-s).re = 2 := by rw [neg_re,hs,neg_neg]
    simpa only [neg_im,abs_neg] using hu (-s) he.ge he.le

theorem psiPrimitive_inv_eq (x : ℝ) : mellinInv (-2) (mellin psiPrimitive) x =
    (1 / (2 * Real.pi)) • (∫ t : ℝ, kernelIntegrand x (linePt 2 t)) := by
  unfold mellinInv
  apply congrArg (fun z : ℂ => (1/(2*Real.pi)) • z)
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have he : -linePt (-2) (-t) = linePt 2 t := by
    simp [linePt,add_comm]
  change (x:ℂ)^(-linePt (-2) (-t)) • mellin psiPrimitive (linePt (-2) (-t)) =
    kernelIntegrand x (linePt 2 t)
  rw [psiPrimitive_line,he,smul_eq_mul,kernelIntegrand]

theorem psiPrimitive_inversion (hrh : RiemannHypothesis) {b x : ℝ}
    (hb : 1/2 < b) (hb' : b ≤ 2) (hx : 1 < x) :
    psiPrimitive x =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, kernelIntegrand x (linePt b t)) := by
  have hc : ContinuousAt psiPrimitive x :=
    mellinPrimitive_continuousAt psiErrorRatio_meas (fun _ => psiErrorRatio_bound) hx
  have hi : MellinConvergent psiPrimitive ((-2:ℝ):ℂ) := by
    rw [ofReal_neg]
    exact psiPrimitive_convergent (by simp)
  rw [kernelIntegrand_shift hrh hb hb' hx.le,← mellinInv_mellin_eq (-2) psiPrimitive
    (zero_lt_one.trans hx) hi (psiPrimitive_verticalIntegrable hrh) hc,psiPrimitive_inv_eq]

end
end Goldbach
