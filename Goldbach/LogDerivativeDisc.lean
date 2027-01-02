module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Liouville

/-!
# Estimating a logarithmic derivative on a smaller disc

Integrate the logarithmic derivative, normalizing the primitive
at the center. Apply Borel--Carathéodory, then Cauchy's estimate.
-/

@[expose] public section

open Complex Metric Set
namespace Goldbach
noncomputable section

theorem logarithm_on_disc {f : ℂ → ℂ} {R : ℝ} (hr : 0 < R)
    (ha : DifferentiableOn ℂ f (ball 0 R)) (hn : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ ∀ z ∈ ball (0:ℂ) R,
      HasDerivAt g (logDeriv f z) z ∧ exp (g z) * f 0 = f z := by
  have hd : DifferentiableOn ℂ (logDeriv f) (ball 0 R) := by
    intro z hz
    have H := ha.analyticAt (isOpen_ball.mem_nhds hz)
    exact (H.deriv.div H (hn z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨g,hg,hdg⟩ := hd.isExactOn_ball.with_val_at 0 0
  let h (z : ℂ) := exp (-g z) * f z
  have hh (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : HasDerivAt h 0 z := by
    have hf := (ha.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h₁ := (hdg z hz).neg.cexp.mul hf
    convert h₁ using 1
    rw [logDeriv_apply]
    have h₂ := hn z hz
    field_simp
    ring
  have hh' : DifferentiableOn ℂ h (ball 0 R) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  refine ⟨g,hg,fun z hz => ⟨hdg z hz,?_⟩⟩
  have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) R).isPreconnected
    hh' (fun {w} hw => (hh w hw).deriv) (mem_ball_self hr) hz
  simp only [h,hg,neg_zero,exp_zero,one_mul] at hc
  rw [hc,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]


theorem logDeriv_disc_bound {f : ℂ → ℂ} {R M δ : ℝ} {z : ℂ}
    (hm : 0 < M) (hδ : 0 < δ) (hz : ‖z‖ + 2*δ ≤ R)
    (ha : DifferentiableOn ℂ f (ball 0 R)) (hn : ∀ w ∈ ball (0:ℂ) R, f w ≠ 0)
    (hu : ∀ w ∈ ball (0:ℂ) R, ‖f w‖ ≤ Real.exp M * ‖f 0‖) :
    ‖logDeriv f z‖ ≤ 2*M*R / δ / δ := by
  have hr : 0 < R := by linarith [norm_nonneg z]
  have hz' : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨g,hg,hf⟩ := logarithm_on_disc hr ha hn
  have hd : DifferentiableOn ℂ g (ball 0 R) := fun w hw =>
    (hf w hw).1.differentiableAt.differentiableWithinAt
  have hm' : MapsTo g (ball 0 R) {w | w.re ≤ M} := by
    intro w hw
    change (g w).re ≤ M
    have h := hu w hw
    rw [← (hf w hw).2,norm_mul,Complex.norm_exp] at h
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right h
      (norm_pos_iff.mpr (hn 0 (mem_ball_self hr))))
  have hs (w : ℂ) (hw : w ∈ closedBall z δ) : ‖w‖ + δ ≤ R := by
    have h := norm_le_norm_sub_add w z
    rw [← dist_eq] at h
    linarith [mem_closedBall.mp hw]
  have hi : closedBall z δ ⊆ ball (0:ℂ) R :=
    fun w hw => mem_ball_zero_iff.mpr (by linarith [hs w hw])
  rw [← (hf z hz').1.deriv]
  apply norm_deriv_le_of_forall_mem_sphere_norm_le hδ (hd.diffContOnCl_ball hi)
  intro w hw
  have hw' := sphere_subset_closedBall hw
  have h := hs w hw'
  apply (borelCaratheodory_zero hm hd hm' hr (hi hw') hg).trans
  gcongr <;> linarith

end
end Goldbach
