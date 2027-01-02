module

public import Goldbach.LogResidue
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# A regularization of the zeta function

Filling the removable singularity of (s-1)ζ(s) avoids an apparent
pole of the Mellin transform at s = 1.
-/

@[expose] public section

open Complex Filter Set Topology
namespace Goldbach
noncomputable section

def regularZeta : ℂ → ℂ := Function.update (fun s => (s-1) * riemannZeta s) 1 1

theorem regularZeta_one : regularZeta 1 = 1 := Function.update_self ..

theorem regularZeta_eq {s : ℂ} (h : s ≠ 1) :
    regularZeta s = (s-1) * riemannZeta s := Function.update_of_ne h ..

theorem regularZeta_away {s : ℂ} (h : s ≠ 1) :
    regularZeta =ᶠ[𝓝 s] (fun z => z-1) * riemannZeta := by
  filter_upwards [eventually_ne_nhds h] with z hz using regularZeta_eq hz

theorem regularZeta_diff : Differentiable ℂ regularZeta := by
  have ha (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ regularZeta s :=
    (((hasDerivAt_id' s).sub_const 1).differentiableAt.mul
      (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq (regularZeta_away hs)
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact ha s hs
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with t ht using ha t ht
  simpa only [regularZeta,continuousAt_update_same] using riemannZeta_residue_one

theorem regularZeta_ne_zero {s : ℂ} (hs : 1 < s.re) : regularZeta s ≠ 0 := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [regularZeta_eq hn]
  exact mul_ne_zero (sub_ne_zero.mpr hn) (riemannZeta_ne_zero_of_one_lt_re hs)

theorem regularZeta_logDeriv {s : ℂ} (hs : 1 < s.re) :
    logDeriv regularZeta s = 1/(s-1) + logDeriv riemannZeta s := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [(logDeriv_congr_nhds (regularZeta_away hn)).eq_of_nhds,
    logDeriv_mul (f := fun z => z-1) (g := riemannZeta) s (sub_ne_zero.mpr hn)
      (riemannZeta_ne_zero_of_one_lt_re hs) ((hasDerivAt_id' s).sub_const 1).differentiableAt
      (differentiableAt_riemannZeta hn),logDeriv_affine]

theorem shiftedLog_zeta {s : ℂ} (hs : 1 < s.re) (b K : ℝ) :
    shiftedLog regularZeta b K s =
      (-deriv riemannZeta s / riemannZeta s) / s - 1/(s-1) + K/(s-b) := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  have h₀ : s ≠ 0 := by rintro rfl; norm_num at hs
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  rw [shiftedLog,regularZeta_logDeriv hs,logDeriv_apply]
  congr 1
  field_simp
  ring

end
end Goldbach
