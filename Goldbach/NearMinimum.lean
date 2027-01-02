module

public import Goldbach.CriticalScale

/-!
# Localizing all near-minimizers of the prime cost

A comparison with the value at the initial point avoids any condition on the size of X.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem cost_budget {C K a γ : ℝ} (hC : 1 < C) (ha : 0 < a) (hk : C - 1 < a*K) :
    ∀ᶠ t : ℝ in atTop, minPrimeCost C (t^2) + γ*t + a ≤ a * K * t^2 := by
  obtain ⟨b,hb,hb'⟩ := exists_between hk
  have hg := sub_pos.mpr hb'
  have hθ := (theta_slice_limit (zero_lt_one.trans hC)).eventually (gt_mem_nhds hb)
  have hp := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  filter_upwards [hp.eventually hθ,eventually_gt_atTop 1,
    eventually_ge_atTop ((γ+a)/(a*K-b))] with t ht ht₁ ht₂
  have ht₀ := zero_lt_one.trans ht₁
  have hc := (div_lt_iff₀ (by positivity : 0 < t^2)).mp
    (show intervalPrimeCost C (t^2) / t^2 < b from ht)
  have hμ := minPrimeCost_le hC (sq_nonneg t) (le_refl _)
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp ht₂) ht₀.le
  linarith only [hc,hμ,h₁,le_mul_of_one_le_right ha.le ht₁.le]

theorem near_cost_window {C K : ℝ} (hC : 1 < C) (hK : 1 < K) (γ : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, t^2 ≤ u →
      intervalPrimeCost C u ≤ minPrimeCost C (t^2) + γ*t → u+1 ≤ K*t^2 := by
  have hd := sub_pos.mpr hC
  have hk := zero_lt_one.trans hK
  obtain ⟨a,ha,ha'⟩ := exists_between (div_lt_self hd hK)
  have h₀ := (div_pos hd hk).trans ha
  have h₁ := (div_lt_iff₀ hk).mp ha
  obtain ⟨M,hM⟩ := ((theta_slice_limit (zero_lt_one.trans hC)).eventually
    (lt_mem_nhds ha')).exists_forall_of_atTop
  have hp := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  filter_upwards [cost_budget (γ := γ) hC h₀ h₁,hp.eventually (eventually_ge_atTop M),
    eventually_gt_atTop 0] with t hb hMt ht
  intro u hu hc
  have hu₀ := (by positivity : 0 < t^2).trans_le hu
  have hl : a*u < intervalPrimeCost C u := (lt_div_iff₀ hu₀).mp (hM u (hMt.trans hu))
  exact le_of_mul_le_mul_left (by linarith only [hb,hc,hl]) h₀

end
end Goldbach
