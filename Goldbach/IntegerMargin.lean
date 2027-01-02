module

public import Goldbach.BinaryStatements
public import Goldbach.IntegerWindow

/-!
# Elementary estimates for the integer margin

The fifth power of the digit count in any fixed base dominates the fourth power of the natural logarithm.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem digit_length_bounds {B n : ℕ} (hB : 2 ≤ B) (hn : B ≤ n) :
    log n ≤ ((Nat.log B n:ℝ) + 1) * log B ∧
    (Nat.log B n:ℝ) + 1 ≤ (2/log B) * log n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : 1 < (B:ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hl := log_pos hb
  have h₀ := log_le_log (zero_lt_one.trans hb) (Nat.cast_le.mpr hn)
  have hu : (B:ℝ)^Nat.log B n ≤ n := by exact_mod_cast Nat.pow_log_le_self B (by omega : n ≠ 0)
  have hd : (n:ℝ) ≤ (B:ℝ)^(Nat.log B n+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by omega : 1 < B) n).le
  have h₁ := log_le_log (by positivity) hu
  have h₂ := log_le_log hp hd
  rw [log_pow] at h₁
  rw [log_pow,Nat.cast_add_one] at h₂
  refine ⟨h₂,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith only [h₀,h₁]

theorem integerMargin_large {B : ℕ} (hB : 2 ≤ B) (K : ℝ) : ∀ᶠ n : ℕ in atTop,
    K*n*(log n)^4 + 2*(n:ℝ) + 2 < (integerMargin B n:ℝ) := by
  have hb := log_pos (by exact_mod_cast (by omega : 1 < B) : 1 < (B:ℝ))
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop B,ht.eventually (eventually_gt_atTop ((K+3)*(log B)^5)),
    ht.eventually (eventually_ge_atTop 1)] with n hn hk hl
  change (K+3)*(log B)^5 < log (n:ℝ) at hk
  change 1 ≤ log (n:ℝ) at hl
  have hn₀ : (2:ℝ) ≤ n := by exact_mod_cast (hB.trans hn)
  have hp : 0 < (n:ℝ) := by linarith
  have h₁ := one_le_pow₀ hl (n := 4)
  have hl₀ := zero_lt_one.trans_le hl
  have h₂ := mul_lt_mul_of_pos_right hk (by positivity : 0 < (n:ℝ) * (log n)^4)
  rw [integerMargin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add_one]
  have h₃ := pow_le_pow_left₀ hl₀.le (digit_length_bounds hB hn).1 5
  rw [mul_pow] at h₃
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (log (B:ℝ))^5)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hp.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hp.le)
      (by positivity : 0 ≤ (log (B:ℝ))^5),
    mul_le_mul_of_nonneg_right hn₀ (by positivity : 0 ≤ (log (B:ℝ))^5)]

theorem integerMargin_small {B : ℕ} (hB : 2 ≤ B) {b c : ℝ} (hb : 1/2 < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (integerMargin B n:ℝ) ≤ c * ((n:ℝ)^2)^b := by
  have hl := log_pos (by exact_mod_cast (by omega : 1 < B) : 1 < (B:ℝ))
  let A := (2/log B)^5
  have ha : 0 < A := by unfold A; positivity
  have hs := (isLittleO_log_rpow_rpow_atTop (5:ℕ) (show 0 < 2*b-1 by linarith)).bound
    (div_pos hc ha)
  filter_upwards [eventually_ge_atTop B,tendsto_natCast_atTop_atTop.eventually hs] with n hn hh
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
  rw [rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hh
  rw [integerMargin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add_one]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (digit_length_bounds hB hn).2 5) hp.le).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh ha.le) hp.le).trans_eq
  rw [Real.rpow_sub_one hp.ne',show (2:ℝ)*b = ((2:ℕ):ℝ)*b by norm_num,Real.rpow_natCast_mul hp.le]
  unfold A
  field_simp


theorem margin_below_square {B : ℕ} (hB : 2 ≤ B) : ∀ᶠ n : ℕ in atTop, integerMargin B n + 2 ≤ n^2 := by
  filter_upwards [integerMargin_small hB (by norm_num : (1:ℝ)/2 < 1)
    (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop 2] with n h hn
  rw [Real.rpow_one] at h
  have he : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (integerMargin B n:ℝ)+2 ≤ (n:ℝ)^2 := by nlinarith
  exact_mod_cast ht

theorem edge_bounds {B : ℕ} (hB : 2 ≤ B) : ∀ᶠ n : ℕ in atTop,
    0 < (leftEdge B n:ℝ) ∧ (n:ℝ)^2 - integerMargin B n - 2 ≤ log (leftEdge B n) ∧
    log (leftEdge B n) ≤ (n:ℝ)^2 - integerMargin B n ∧
    0 < (rightEdge B n:ℝ) ∧ (n:ℝ)^2 + integerMargin B n - 2 ≤ log (rightEdge B n) := by
  filter_upwards [margin_below_square hB] with n hn
  have hl := integerEdge_bound (by omega : 2 ≤ n^2-integerMargin B n)
  have hr := integerEdge_bound (by omega : 2 ≤ n^2+integerMargin B n)
  rw [Nat.cast_sub (by omega),Nat.cast_pow] at hl
  rw [Nat.cast_add,Nat.cast_pow] at hr
  exact ⟨hl.1,hl.2.1,hl.2.2,hr.1,hr.2.1⟩

end
end Goldbach
