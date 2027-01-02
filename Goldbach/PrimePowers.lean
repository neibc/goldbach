module

public import Goldbach.CriticalScale

/-!
# The shift from primes to prime powers

At square-root scale, the Chebyshev functions differ by the
contribution of prime squares. We transfer this shift to the
infimum over all multiplier scales.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem psi_rpow_small {b : ℝ} (hb : b < 1/2) :
    Tendsto (fun x : ℝ => Chebyshev.psi (x^b) / √x) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < 1/2-b by linarith)).const_mul (log 4 + 4)
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun _ => div_nonneg
    (Chebyshev.psi_nonneg _) (sqrt_nonneg _)) ?_ h
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [show -(1/2-b) = b-1/2 by ring, rpow_sub hx, ← sqrt_eq_rpow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Chebyshev.psi_le_const_mul_self (by positivity))
    (sqrt_nonneg _)

theorem psi_theta_sqrt :
    Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / √x) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Chebyshev.psi (√x)/√x) atTop (𝓝 1) :=
    Chebyshev.tendsto_psi_div_atTop.comp tendsto_sqrt_atTop
  have h₃ := psi_rpow_small (show (3:ℝ)⁻¹ < 1/2 by norm_num)
  have h₅ := psi_rpow_small (show (5:ℝ)⁻¹ < 1/2 by norm_num)
  have h₇ := psi_rpow_small (show (7:ℝ)⁻¹ < 1/2 by norm_num)
  have hlo := (h.add h₃).add h₇
  have hhi := (h.add h₃).add h₅
  simp only [add_zero] at hlo hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [← add_div, sqrt_eq_rpow, one_div]
    exact div_le_div_of_nonneg_right (Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx.le)
      (by positivity)
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [← add_div, sqrt_eq_rpow, one_div]
  exact div_le_div_of_nonneg_right (Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x)
    (by positivity)

def powerCost (C u : ℝ) := Chebyshev.psi (C*u) - Chebyshev.psi u

def minPowerCost (C Y : ℝ) := sInf (powerCost C '' Set.Ici Y)

theorem minPowerCost_le {C Y u : ℝ} (hC : 1 < C) (hY : 0 ≤ Y) (hu : Y ≤ u) :
    minPowerCost C Y ≤ powerCost C u := by
  refine csInf_le ⟨0,?_⟩ (Set.mem_image_of_mem _ hu)
  rintro _ ⟨x,hx,rfl⟩
  have hx₀ := hY.trans hx
  exact sub_nonneg.mpr (Chebyshev.psi_mono (le_mul_of_one_le_left hx₀ hC.le))

theorem powerCost_shift {C : ℝ} (hc : 0 < C) :
    Tendsto (fun x : ℝ => (powerCost C x - intervalPrimeCost C x)/√x) atTop (𝓝 (√C-1)) := by
  have hh := ((psi_theta_sqrt.comp (tendsto_id.const_mul_atTop hc)).mul_const
    (√C)).sub psi_theta_sqrt
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply,id_eq,powerCost,intervalPrimeCost,sqrt_mul hc.le]
  have h₁ := sqrt_pos.mpr hc
  have h₂ := sqrt_pos.mpr hx
  field_simp
  ring

theorem minPowerCost_lower {C ε : ℝ} (hC : 1 < C) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, minPrimeCost C (t^2) + (√C - 1 - ε)*t ≤ minPowerCost C (t^2) := by
  have hs : 1 < √C := lt_sqrt_of_sq_lt (by simpa using hC)
  have hb : max 0 (√C-1-ε) < √C-1 := max_lt (by linarith) (by linarith)
  obtain ⟨M,hM⟩ := ((powerCost_shift (zero_lt_one.trans hC)).eventually
    (lt_mem_nhds hb)).exists_forall_of_atTop
  filter_upwards [eventually_gt_atTop 0, (tendsto_pow_atTop
    (α := ℝ) (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop M)] with t ht hMt
  refine le_csInf ⟨powerCost C (t^2),Set.mem_image_of_mem _ (show t^2 ∈ Set.Ici (t^2) by simp)⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  have hu' : t^2 ≤ u := hu
  have hu₀ : 0 < u := (by positivity : 0 < t^2).trans_le hu'
  have h := (lt_div_iff₀ (sqrt_pos.mpr hu₀)).mp (hM u (hMt.trans hu'))
  have h' := mul_le_mul (le_max_right 0 (√C-1-ε)) (le_sqrt_of_sq_le hu') ht.le
    (le_max_left ..)
  linarith only [h,h',minPrimeCost_le hC (sq_nonneg t) hu']

theorem minPowerCost_upper {C ε : ℝ} (hC : 1 < C) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, minPrimeCost C (t^2) + ε*t ≤ (C-1)*t^2 →
      minPowerCost C (t^2) ≤ minPrimeCost C (t^2) + (√C-1+3*ε)*t := by
  have hs : 1 < √C := lt_sqrt_of_sq_lt (by simpa using hC)
  let a := √C-1+ε
  have ha : 0 < a := by unfold a; linarith
  let w := (a+ε)/a
  have hw : 1 < w := (one_lt_div ha).mpr (by linarith)
  have hw₀ := zero_lt_one.trans hw
  have hw' : 1 < w^2 := one_lt_pow₀ hw (by decide)
  have heq : a*w = a+ε := mul_div_cancel₀ _ ha.ne'
  obtain ⟨M,hM⟩ := ((powerCost_shift (zero_lt_one.trans hC)).eventually
    (gt_mem_nhds (show √C-1 < a by unfold a; linarith))).exists_forall_of_atTop
  have hpow := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  filter_upwards [eventually_gt_atTop 0,hpow.eventually (eventually_ge_atTop M),
    hpow.eventually (intervalPrimeCost_window hC hw')] with t ht hMt hwin
  intro h
  obtain ⟨u,hu,hmu⟩ := intervalPrimeCost_near (C := C) (Y := t^2) (mul_pos he ht)
  have hhi : u+1 ≤ w^2*t^2 := hwin u hu (hmu.le.trans h)
  have hu₀ : 0 < u := (by positivity : 0 < t^2).trans_le hu
  have hst : √u ≤ w*t := sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow]; linarith⟩
  have hdiff := (div_lt_iff₀ (sqrt_pos.mpr hu₀)).mp (hM u (hMt.trans hu))
  have h₁ := mul_le_mul_of_nonneg_left hst ha.le
  rw [← mul_assoc,heq] at h₁
  apply (minPowerCost_le hC (sq_nonneg _) hu).trans
  unfold a at h₁ hdiff
  linarith only [hmu,h₁,hdiff]

end
end Goldbach
