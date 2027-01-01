module

public import Goldbach.GridLoss

/-!
# Summing losses over the prime bands

This file works with finite real partitions. It checks the deterministic
estimates used after taking the expectations in the paper. The passage
from prime samples to those bounds and the analytic completion estimate
are separate inputs.
-/

@[expose] public section

open Finset Real
namespace Goldbach
noncomputable section

def bandRatio : ℝ := 10001/10000

def bandLimit (a : ℝ) : ℝ := 1 - 101*a/100

/-- A linear estimate for the loss factor after averaging the previously
selected prime factors, before the quadratic saving. -/
def bandLinear (a t : ℝ) : ℝ :=
  bandRatio * a^2 / (bandLimit a * t) *
  (1 + ((1 + bandRatio) * t - 2*a^2) / (499/1000))

def bandPenalty (a t : ℝ) : ℝ :=
  if t ≤ a/2 then (7/50)*(a^2/t)^2 else 0

def bandPotential (a t : ℝ) : ℝ :=
  (bandRatio * a^2 / bandLimit a) *
    (bandRatio * (1 - 2*a^2 / (499/1000)) * (1/t) -
       (1 + bandRatio) / (499/1000) * log t)
    - (7/100) * a^4 * max ((1/t)^2 - 4/a^2) 0

theorem band_limit_pos {a : ℝ} (ha : a ≤ 1/14) : 0 < bandLimit a := by
  unfold bandLimit
  linarith

theorem band_log_upper {t v : ℝ} (ht : 0 < t) (hv : t ≤ v)
    (hb : v ≤ bandRatio*t) :
    1/t * log (v/t) ≤ bandRatio * (1/t - 1/v) := by
  have hv' : 0 < v := ht.trans_le hv
  have hp : 0 ≤ 1/t - 1/v := sub_nonneg.mpr (one_div_le_one_div_of_le ht hv)
  calc
    _ ≤ 1/t * (v/t - 1) :=
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by positivity)
    _ = v/t * (1/t - 1/v) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mpr hb) hp

theorem band_log_lower {t v : ℝ} (ht : 0 < t) (hv : t ≤ v) :
    (1/t)^2 - (1/v)^2 ≤ 2*(1/t)^2 * log (v/t) := by
  have hv' : 0 < v := ht.trans_le hv
  calc
    _ ≤ 2*(1/t)^2 * (1 - (v/t)⁻¹) := by
      rw [inv_div]
      have h : (1/t)^2 * (t/v) = (1/t)*(1/v) := by field_simp
      nlinarith only [h, sq_nonneg (1/t - 1/v)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (one_sub_inv_le_log_of_pos (by positivity)) (by positivity)

theorem band_penalty_bound {a t v : ℝ} (ha : 0 < a) (ht : 0 < t) (hv : t ≤ v) :
    7/100 * a^4 * max ((1/t)^2 - 4/a^2) 0 -
      7/100 * a^4 * max ((1/v)^2 - 4/a^2) 0 ≤
      bandPenalty a t * log (v/t) := by
  have eq : 4/a^2 = (1/(a/2))^2 := by field_simp; ring
  unfold bandPenalty
  by_cases h : t ≤ a/2
  · have hlt := pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le ht h) 2
    have h₀ : 0 ≤ (1/t)^2 - 4/a^2 := by rw [eq]; exact sub_nonneg.mpr hlt
    rw [ite_eq_left h, max_eq_left h₀]
    have hmv := le_max_left ((1/v)^2 - 4/a^2) 0
    have hmain := mul_le_mul_of_nonneg_left (band_log_lower ht hv)
      (show (0 : ℝ) ≤ (7/100)*a^4 by positivity)
    have he : (a^2/t)^2 = a^4 * (1/t)^2 := by ring
    rw [he]
    linarith only [hmain, mul_le_mul_of_nonneg_left hmv
      (show (0 : ℝ) ≤ (7/100)*a^4 by positivity)]
  · have hlt := pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (show 0 < a/2 by positivity) (le_of_not_ge h)) 2
    have h₀ : (1/t)^2 - 4/a^2 ≤ 0 := by rw [eq]; exact sub_nonpos.mpr hlt
    rw [ite_eq_right h, max_eq_right h₀, mul_zero, zero_mul]
    exact sub_nonpos.mpr (mul_nonneg (by positivity) (le_max_right _ _))


theorem band_linear_step {a t v : ℝ} (ha : 0 < a) (ha' : a ≤ 1/14)
    (ht : 0 < t) (hv : t ≤ v) (hb : v ≤ bandRatio*t) :
    bandLinear a t * log (v/t) ≤
    bandRatio * a^2 / bandLimit a *
      (bandRatio * (1 - 2*a^2 / (499/1000)) * (1/t - 1/v) +
       (1 + bandRatio) / (499/1000) * (log v - log t)) := by
  have hL := band_limit_pos ha'
  have hC : 0 ≤ 1 - 2*a^2 / (499/1000) := by
    linarith only [pow_le_pow_left₀ ha.le ha' 2]
  have hp : 0 < bandRatio := by unfold bandRatio; norm_num
  have hvl := log_div (ne_of_gt (ht.trans_le hv)) ht.ne'
  have h := mul_le_mul_of_nonneg_left (band_log_upper ht hv hb) hC
  rw [hvl] at h
  rw [hvl]
  unfold bandLinear
  have aux := mul_le_mul_of_nonneg_left h
    (show 0 ≤ bandRatio * a^2 / bandLimit a by positivity)
  field_simp at aux ⊢
  linarith only [aux]


theorem band_loss_step {a t v : ℝ} (ha : 0 < a) (ha' : a ≤ 1/14)
    (ht : 0 < t) (hv : t ≤ v) (hb : v ≤ bandRatio*t) :
    (bandLinear a t - bandPenalty a t) * log (v/t) ≤
      bandPotential a t - bandPotential a v := by
  unfold bandPotential
  linarith only [band_linear_step ha ha' ht hv hb, band_penalty_bound ha ht hv]

theorem band_log_tangent {a : ℝ} (ha : 0 < a) :
    a * log (1/(2*a)) ≤ a + 1/14 := by
  have he : log 7 ≤ 2 := by
    rw [log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith only [Real.exp_one_gt_d9, sq_nonneg (exp 1 - 27/10)]
  have h := log_le_sub_one_of_pos (show 0 < (1/(2*a))/7 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h
  have aux := mul_le_mul_of_nonneg_left h ha.le
  have hq : a * (1/(2*a)/7 - 1) = 1/14 - a := by field_simp; ring
  linarith only [hq, aux, mul_le_mul_of_nonneg_left he ha.le]


/-- The linear part of the endpoint cost. The tangent bound eliminates
a derivative check in the parameter a. -/
theorem band_linear_bound {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/14) :
    (bandRatio * a^2 / bandLimit a) *
      (bandRatio * (1 - 2*a^2 / (499/1000)) * (1/(2*a^2) - 1/a) +
       (1 + bandRatio) / (499/1000) * (log a - log (2*a^2))) ≤ bandRatio^2/2 := by
  have hp := band_limit_pos ha'
  have he : log a - log (2*a^2) = log (1/(2*a)) := by
    rw [← log_div ha.ne' (by positivity)]
    congr 1
    field_simp
  rw [he]
  have hl : 0 ≤ log (1/(2*a)) :=
    log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have ht : a * ((1 + bandRatio)*log (1/(2*a)) - 1 + 2*a) ≤ (495/1000)*(499/1000) := by
    unfold bandRatio
    linarith only [band_log_tangent ha, ha', pow_le_pow_left₀ ha.le ha' 2]
  have hraw : (1-2*a^2/(499/1000))*(1/2-a)
      + (1+bandRatio)/(499/1000)*a^2 * log (1/(2*a)) ≤ bandLimit a / 2 := by
    unfold bandLimit
    linarith only [mul_le_mul_of_nonneg_left ht ha.le]
  have hpos : 0 < bandRatio := by unfold bandRatio; norm_num
  have hinc : 0 ≤ bandRatio - 1 := by unfold bandRatio; norm_num
  have hprod := mul_nonneg hinc (mul_nonneg
    (show 0 ≤ (1 + bandRatio)/(499/1000) * a^2 by positivity) hl)
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  have hid : a^2 * (1/(2*a^2) - 1/a) = 1/2 - a := by field_simp
  have coef := congrArg (fun y : ℝ => bandRatio^2*(1 - 2*a^2/(499/1000))*y) hid
  linarith only [coef, mul_le_mul_of_nonneg_left hraw (sq_nonneg bandRatio),
    mul_nonneg hpos.le hprod]

theorem band_endpoint_bound {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/14) :
    bandPotential a (2*a^2) - bandPotential a a ≤
    bandRatio^2/2 - (7/50)*(1/8 - 2*a^2) := by
  have c : 0 < a^2 := sq_pos_of_pos ha
  have h : 0 ≤ (1/(2*a^2))^2 - 4/a^2 := by
    apply sub_nonneg.mpr
    field_simp
    linarith only [pow_le_pow_left₀ ha.le ha' 2]
  have h' : (1/a)^2 - 4/a^2 ≤ 0 := by
    apply sub_nonpos.mpr
    field_simp
    norm_num
  have h'' : a^4 * ((1/(2*a^2))^2 - 4/a^2) = 1/4 - 4*a^2 := by
    field_simp
    ring
  unfold bandPotential
  rw [max_eq_left h, max_eq_right h']
  linarith only [band_linear_bound ha ha', h'']


/-- A finite, possibly nonuniform partition. This is the deterministic
loss budget, with the crossing probability 1/256 already charged. -/
theorem band_partition_budget {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/14)
    (n : ℕ) (t : ℕ → ℝ) (h₀ : t 0 = 2*a^2) (hn : t n = a)
    (hp : ∀ i < n, 0 < t i ∧ t i ≤ t (i+1) ∧ t (i+1) ≤ bandRatio*t i) :
    511/1000 < 1 - (∑ i ∈ range n,
        (bandLinear a (t i) - bandPenalty a (t i)) * log (t (i+1)/t i)) - 1/256 := by
  have hs : (∑ i ∈ range n,
      (bandLinear a (t i) - bandPenalty a (t i)) * log (t (i+1)/t i)) ≤
      ∑ i ∈ range n, (bandPotential a (t i) - bandPotential a (t (i+1))) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨ht,hv,hb⟩ := hp i (mem_range.mp hi)
    exact band_loss_step ha ha' ht hv hb
  rw [sum_range_sub' (fun i => bandPotential a (t i)), h₀, hn] at hs
  have endpt := band_endpoint_bound ha ha'
  unfold bandRatio at endpt
  linarith only [hs, endpt, pow_le_pow_left₀ ha.le ha' 2]


/-- Combining the two numerical factors in the small-exponent case. -/
theorem band_cost_constant {a C : ℝ} (ha : 0 < a)
    (hc : (511/1000)*(56/100)/(2*a^2) ≤ C) :
    1/(7*a^2) < C := by
  apply lt_of_lt_of_le _ hc
  field_simp
  norm_num

end
end Goldbach
