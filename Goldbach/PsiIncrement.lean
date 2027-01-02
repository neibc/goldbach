module

public import Goldbach.PowerIncrement
public import Goldbach.PsiInversion

/-!
# Bounds for increments after Mellin inversion

A loss of 2δ in the exponent of x gives an absolutely integrable height weight.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
namespace Goldbach
noncomputable section

theorem kernelIncrement_majorant {M δ b x : ℝ} (hd : 0 < δ) (hd' : 2*δ ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hx : 1 ≤ x)
    (hu : ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 → ‖regularKernel s‖ ≤ M * (1+|s.im|)^(-(2-δ)))
    (t : ℝ) :
    ‖kernelIntegrand (x+1) (linePt b t) - kernelIntegrand x (linePt b t)‖ ≤
      (3*M*x^(b-1+2*δ)) * (1+|t|)^(-(1+δ)) := by
  let s := linePt b t
  have hk : ‖regularKernel s‖ ≤ M*(1+|t|)^(-(2-δ)) := by
    simpa only [s,linePt_im] using hu s (linePt_re b t).ge (by simp [s]; linarith)
  have hpow := cpow_unit_bound hx (s := s) (by simpa [s] using hb)
    (by simpa [s] using hb') (by linarith : 0 ≤ 2*δ) hd'
  rw [kernelIntegrand,kernelIntegrand,← sub_mul,norm_mul]
  apply (mul_le_mul hpow hk (norm_nonneg _) (by positivity)).trans_eq
  simp only [s,linePt_re,linePt_im]
  rw [show -(1+δ) = 1-2*δ+ (-(2-δ)) by ring,
    Real.rpow_add (by positivity : 0 < 1+|t|)]
  ring

theorem increment_from_kernel (hrh : RiemannHypothesis) {δ b M : ℝ}
    (hd : 0 < δ) (hd' : 2*δ ≤ 1) (hb : 1/2 < b) (hb' : b ≤ 1)
    (hu : ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 → ‖regularKernel s‖ ≤ M * (1+|s.im|)^(-(2-δ))) :
    ∀ x : ℝ, 1 < x → ‖psiPrimitive (x+1) - psiPrimitive x‖ ≤
      ‖1/(2*Real.pi)‖ * (3*M*(∫ t : ℝ, (1+|t|)^(-(1+δ)))) * x^(b-1+2*δ) := by
  intro x hx
  have hb₂ : b ≤ 2 := by linarith
  have hx' : 1 < x+1 := by linarith
  rw [psiPrimitive_inversion hrh hb hb₂ hx',psiPrimitive_inversion hrh hb hb₂ hx,
    ← smul_sub,norm_smul,← integral_sub (kernelIntegrand_line hrh hb hb₂ hx'.le)
      (kernelIntegrand_line hrh hb hb₂ hx.le)]
  have hi := (vertical_weight_integrable (by linarith : 1 < 1+δ)).const_mul
    (3*M*x^(b-1+2*δ))
  have h₀ := norm_integral_le_of_norm_le (f :=
    fun t => kernelIntegrand (x+1) (linePt b t) - kernelIntegrand x (linePt b t))
    hi (Eventually.of_forall (kernelIncrement_majorant hd hd' (by linarith) hb' hx.le hu))
  rw [integral_const_mul] at h₀
  apply (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)).trans_eq
  ring

theorem psiPrimitive_increment (hrh : RiemannHypothesis) {δ b : ℝ}
    (hd : 0 < δ) (hd' : 2*δ ≤ 1) (hb : 1/2 < b) (hb' : b ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 < x →
      ‖psiPrimitive (x+1) - psiPrimitive x‖ ≤ K * x^(b-1+2*δ) := by
  obtain ⟨M,hM,hu⟩ := regularKernel_bound hrh hb hd
  let J := ∫ t : ℝ, (1+|t|)^(-(1+δ))
  have hj : 0 ≤ J := integral_nonneg (fun _ => by positivity)
  refine ⟨‖1/(2*Real.pi)‖ * (3*M*J),by positivity,increment_from_kernel hrh hd hd' hb hb' hu⟩

theorem psiErrorRatio_interval (hrh : RiemannHypothesis) {a : ℝ}
    (ha : 1/2 < a) (ha' : a < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 < x →
      |∫ u in Ioc x (x+1), psiErrorRatio u| ≤ K * x^(a-1) := by
  let b := (a+1/2)/2
  let δ := (a-b)/2
  have hb : 1/2 < b := by unfold b; linarith
  have hba : b < a := by unfold b; linarith
  have he : b-1+2*δ = a-1 := by unfold δ; ring
  obtain ⟨K,hK,h⟩ := psiPrimitive_increment hrh (show 0 < δ by linarith)
    (by linarith) hb (by linarith)
  refine ⟨K,hK,fun x hx => ?_⟩
  have h' := h x hx
  rwa [psiPrimitive,mellinPrimitive_sub psiErrorRatio_meas (fun _ => psiErrorRatio_bound)
    hx.le (by linarith),norm_real,Real.norm_eq_abs,he] at h'

end
end Goldbach
