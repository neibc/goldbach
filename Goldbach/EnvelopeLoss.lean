module

public import Goldbach.LogarithmicLoss
public import Goldbach.LatticeCost

/-!
# From the Chebyshev bound to the dyadic envelope

For the square grid it suffices to control ψ between x² and 4x² and use the prime number theorem on the remaining tail.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem log_four_scale {x z : ℝ} (hx : 2 ≤ x) (hz : x^2 ≤ z) (hu : z ≤ 4*x^2) :
    √z*(log z)^4 ≤ 512*x*(log x)^4 := by
  have hx₀ : 0 < x := by linarith
  have hz₁ : 1 ≤ z := by nlinarith
  have hs : √z ≤ 2*x := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have he : z ≤ x^4 := by
    apply hu.trans
    rw [show x^4 = x^2*x^2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hl := log_le_log (zero_lt_one.trans_le hz₁) he
  rw [log_pow] at hl
  push_cast at hl
  apply (mul_le_mul hs (pow_le_pow_left₀ (log_nonneg hz₁) hl 4)
    (by positivity) (by positivity)).trans_eq
  ring

theorem dyadic_increment_error (hrh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, x^2 ≤ u → u ≤ 2*x^2 →
      |powerCost 2 u-u| ≤ K*x*(log x)^4 := by
  obtain ⟨K,hk,h⟩ := psi_log_four_of_RH hrh
  obtain ⟨M,hM⟩ := h.exists_forall_of_atTop
  have hp := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  refine ⟨1024*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,hp.eventually (eventually_ge_atTop M)] with x hx hm
  have hb (z : ℝ) (hz : x^2 ≤ z) (hu : z ≤ 4*x^2) :
      |Chebyshev.psi z-z| ≤ K*(512*x*(log x)^4) := by
    have hv := hM z (hm.trans hz)
    rw [mul_assoc] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (log_four_scale hx hz hu) hk.le)
  intro u hu hu'
  have h₁ := abs_le.mp (hb u hu (by linarith [sq_nonneg x]))
  have h₂ := abs_le.mp (hb (2*u) (by linarith [sq_nonneg x]) (by linarith))
  unfold powerCost
  rw [abs_le]
  constructor <;> linarith

theorem envelope_log_four (hrh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, |minPowerCost 2 (x^2)-x^2| ≤ K*x*(log x)^4 := by
  obtain ⟨K,hk,h⟩ := dyadic_increment_error hrh
  have hc : (1:ℝ) < 2 := by norm_num
  obtain ⟨M,hM⟩ := ((powerCost_limit (zero_lt_one.trans hc)).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 2-1))).exists_forall_of_atTop
  have hp := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  refine ⟨K,hk,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,hp.eventually (eventually_ge_atTop M)]
    with x hx ht hmx
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,neg_add_eq_sub]
    refine le_csInf ⟨powerCost 2 (x^2),Set.mem_image_of_mem _
      (show x^2 ∈ Set.Ici (x^2) by simp)⟩ ?_
    rintro _ ⟨u,hu,rfl⟩
    change x^2 ≤ u at hu
    rcases le_or_gt u (2*x^2) with h₁|h₁
    · linarith only [hu,(abs_le.mp (ht u hu h₁)).1]
    have hu₀ := (by positivity : 0 < x^2).trans_le hu
    have h₂ := (lt_div_iff₀ hu₀).mp (hM u (hmx.trans hu))
    linarith only [h₁,h₂,show 0 ≤ K*x*(log x)^4 by positivity]
  have h₁ := minPowerCost_le hc (sq_nonneg x) (le_refl _)
  linarith only [h₁,(abs_le.mp (ht (x^2) le_rfl (by linarith [sq_nonneg x]))).2]

end
end Goldbach
