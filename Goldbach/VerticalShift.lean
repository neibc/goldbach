module

public import Goldbach.VerticalKernel

/-!
# Moving a vertical integral inside a strip

A rectangular contour argument with a common integrable majorant for the two lines.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
namespace Goldbach
noncomputable section

theorem vertical_weight_integrable {a : ℝ} (ha : 1 < a) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-a)) := by
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := a) (by simpa))

theorem line_integrable_of_decay {F : ℂ → ℂ} {σ a M : ℝ}
    (ha : 1 < a)
    (hd : ∀ s : ℂ, s.re = σ → DifferentiableAt ℂ F s)
    (hu : ∀ s : ℂ, s.re = σ → ‖F s‖ ≤ M * (1+|s.im|) ^ (-a)) :
    Integrable (fun t : ℝ => F (linePt σ t)) := by
  have hc : Continuous (fun t : ℝ => F (linePt σ t)) := continuous_iff_continuousAt.mpr
    fun t => (hd _ (linePt_re σ t)).continuousAt.comp (continuous_linePt σ).continuousAt
  refine ((vertical_weight_integrable ha).const_mul M).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa only [linePt_im] using hu _ (linePt_re σ t)

theorem horizontal_decay {F : ℂ → ℂ} {b c a M : ℝ} (hbc : b ≤ c) (ha : 0 < a)
    (hu : ∀ s : ℂ, b ≤ s.re → s.re ≤ c → ‖F s‖ ≤ M * (1+|s.im|) ^ (-a))
    {g : ℝ → ℝ} (hg : Tendsto (fun t => |g t|) atTop atTop) :
    Tendsto (fun t => ∫ x in b..c, F (linePt x (g t))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t => 1 + |g t|) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left zero_le_one) hg
  have h := (((tendsto_rpow_neg_atTop ha).comp ht).const_mul M).mul_const |c-b|
  rw [mul_zero,zero_mul] at h
  apply squeeze_zero_norm _ h
  intro t
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hbc] at hx
  simpa only [linePt_im,Function.comp_apply] using
    hu (linePt x (g t)) (by simpa using hx.1.le) (by simpa using hx.2)

theorem vertical_shift {F : ℂ → ℂ} {b c a M : ℝ} (hbc : b ≤ c) (ha : 1 < a)
    (hd : ∀ s : ℂ, b ≤ s.re → s.re ≤ c → DifferentiableAt ℂ F s)
    (hu : ∀ s : ℂ, b ≤ s.re → s.re ≤ c → ‖F s‖ ≤ M * (1+|s.im|) ^ (-a)) :
    (∫ t : ℝ, F (linePt b t)) = ∫ t : ℝ, F (linePt c t) := by
  have hi (σ : ℝ) (hl : b ≤ σ) (hr : σ ≤ c) :=
    intervalIntegral_tendsto_integral
      (line_integrable_of_decay (σ := σ) (F := F) ha
        (fun s hs => hd s (hl.trans_eq hs.symm) (hs.trans_le hr))
        (fun s hs => hu s (hl.trans_eq hs.symm) (hs.trans_le hr)))
      tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have ht : Tendsto (fun t : ℝ => |t|) atTop atTop :=
    tendsto_atTop_mono (fun t => le_abs_self t) tendsto_id
  have h₁ := horizontal_decay hbc (by linarith : 0 < a) hu (g := fun t => -t)
    (by simpa only [abs_neg] using ht)
  have h₂ := horizontal_decay hbc (by linarith : 0 < a) hu (g := fun t => t) ht
  have h := ((h₁.sub h₂).add ((hi c hbc le_rfl).const_smul I)).sub
    ((hi b le_rfl hbc).const_smul I)
  have he : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop
      (𝓝 (0 - 0 + I • (∫ t : ℝ, F (linePt c t)) - I • (∫ t : ℝ, F (linePt b t)))) := by
    refine h.congr' (Eventually.of_forall fun T => ?_)
    have hd' : DifferentiableOn ℂ F
        (uIcc (linePt b (-T)).re (linePt c T).re ×ℂ
          uIcc (linePt b (-T)).im (linePt c T).im) := by
      intro s hs
      have hx := hs.1
      rw [linePt_re,linePt_re,uIcc_of_le hbc] at hx
      exact (hd s hx.1 hx.2).differentiableWithinAt
    simpa only [linePt_re,linePt_im] using!
      integral_boundary_rect_eq_zero_of_differentiableOn F (linePt b (-T)) (linePt c T) hd'
  have hz := tendsto_nhds_unique he (tendsto_const_nhds (x := (0:ℂ)))
  rw [sub_self,zero_add,sub_eq_zero,smul_eq_mul,smul_eq_mul] at hz
  exact (mul_left_cancel₀ I_ne_zero hz).symm


def kernelIntegrand (x : ℝ) (s : ℂ) := (x:ℂ)^s * regularKernel s

theorem kernelIntegrand_diff (hrh : RiemannHypothesis) {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs : 1/2 < s.re) : DifferentiableAt ℂ (kernelIntegrand x) s :=
  (differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))).mul
    (regularKernel_diff hrh hs)

theorem kernelIntegrand_decay (hrh : RiemannHypothesis) {b x : ℝ}
    (hb : 1/2 < b) (hx : 1 ≤ x) :
    ∃ M : ℝ, ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 →
      ‖kernelIntegrand x s‖ ≤ M * (1+|s.im|) ^ (-(2-1/2:ℝ)) := by
  obtain ⟨M,_,hu⟩ := regularKernel_bound hrh hb (by norm_num : (0:ℝ) < 1/2)
  refine ⟨x^2*M, fun s hs hs' => ?_⟩
  rw [kernelIntegrand,norm_mul,norm_cpow_eq_rpow_re_of_pos (by linarith),mul_assoc]
  apply mul_le_mul _ (hu s hs hs') (norm_nonneg _) (sq_nonneg _)
  simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hx hs'

theorem kernelIntegrand_line (hrh : RiemannHypothesis) {b x : ℝ}
    (hb : 1/2 < b) (hb' : b ≤ 2) (hx : 1 ≤ x) :
    Integrable (fun t : ℝ => kernelIntegrand x (linePt b t)) := by
  obtain ⟨M,hu⟩ := kernelIntegrand_decay hrh hb hx
  refine line_integrable_of_decay (M := M) (by norm_num : (1:ℝ) < 2-1/2) ?_ ?_
  · intro s hs
    exact kernelIntegrand_diff hrh (by linarith) (hb.trans_eq hs.symm)
  · exact fun s hs => hu s hs.symm.le (hs.trans_le hb')

theorem kernelIntegrand_shift (hrh : RiemannHypothesis) {b x : ℝ}
    (hb : 1/2 < b) (hb' : b ≤ 2) (hx : 1 ≤ x) :
    (∫ t : ℝ, kernelIntegrand x (linePt b t)) =
      ∫ t : ℝ, kernelIntegrand x (linePt 2 t) := by
  obtain ⟨M,hu⟩ := kernelIntegrand_decay hrh hb hx
  exact vertical_shift hb' (by norm_num) (fun _ hs _ =>
    kernelIntegrand_diff hrh (by linarith) (hb.trans_le hs)) hu

end
end Goldbach
