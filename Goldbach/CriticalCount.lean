module

public import Goldbach.CriticalLower
public import Goldbach.CriticalUpper
public import Goldbach.PrimePowers

/-!
# A square-root law for the count of zero columns

The main term involves a future infimum of differences of the
Chebyshev function ψ. The exponential upper bound detects the
absence of zero columns even when the number is small.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

def columnExcess (X C Y : ℝ) := log X - minPowerCost C Y - √Y

theorem power_count {C ε : ℝ} (hC : 1 < C) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℝ, 0 < X → log X ≤ (C-1)*t^2 →
      let n : ℝ := (zeroColumns X (C*X) (X/t^2)).card
      let w := columnExcess X C (t^2)
      w - ε*t ≤ log (1+n) ∧ n ≤ exp (w + ε*t) := by
  let δ := min (ε/4) (√C/2)
  have hδ : 0 < δ := lt_min (by positivity) (by have := zero_lt_one.trans hC; positivity)
  have hsmall : δ ≤ ε/4 := min_le_left ..
  have hroot : δ ≤ √C/2 := min_le_right ..
  filter_upwards [critical_few hC hδ,critical_many hC hδ, minPowerCost_lower hC hδ,
    minPowerCost_upper hC hδ,eventually_gt_atTop 0] with t hf hm hl hu ht
  intro X hx hX
  dsimp only [columnExcess]
  rw [sqrt_sq ht.le]
  have h₁ : 4*δ*t ≤ ε*t :=
    mul_le_mul_of_nonneg_right (by linarith only [hsmall]) ht.le
  constructor
  · apply le_trans _ (hm X hx hX)
    linarith only [hl,h₁,mul_pos hδ ht]
  by_cases hn : (zeroColumns X (C*X) (X/t^2)).card = 0
  · rw [hn,Nat.cast_zero]
    exact (exp_pos _).le
  have hp : (1 : ℝ) ≤ ((zeroColumns X (C*X) (X/t^2)).card : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have h₂ := Real.one_le_exp_iff.mp (hp.trans (hf X hx hX))
  have h₃ := hu (by linarith only [h₂,hX,mul_le_mul_of_nonneg_right hroot ht.le])
  apply (hf X hx hX).trans
  rw [Real.exp_le_exp]
  linarith only [h₁,h₃]

theorem excess_to_log {n w e : ℝ} (hn : 0 ≤ n) (he : log 2 ≤ e)
    (hl : w-e ≤ log (1+n)) (hh : n ≤ exp (w+e)) :
    |log (1+n) - max w 0| ≤ 2*e := by
  have he₀ := (log_nonneg (show (1:ℝ) ≤ 2 by norm_num)).trans he
  have hm : w ≤ max w 0 := le_max_left ..
  have hm₀ : 0 ≤ max w 0 := le_max_right ..
  rw [abs_le]
  constructor
  · have h : max w 0 ≤ log (1+n) + e := max_le (by linarith)
      (add_nonneg (log_nonneg (by linarith)) he₀)
    linarith
  have hu : 1+n ≤ 2*exp (max w 0+e) := by
    rw [two_mul]
    exact add_le_add (one_le_exp_iff.mpr (by linarith)) (hh.trans
      (Real.exp_le_exp.mpr (by linarith)))
  have hk := log_le_log (by linarith : 0 < 1+n) hu
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hk
  linarith

theorem critical_count {C ε : ℝ} (hC : 1 < C) (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ, 0 < X → log X ≤ (C-1)*Y →
      let Z := zeroColumns X (C*X) (X/Y)
      let w := columnExcess X C Y
      |log (1+(Z.card : ℝ)) - max w 0| ≤ ε*√Y ∧
      (Z.card : ℝ) ≤ exp (w + ε*√Y) ∧ (w < -(ε*√Y) → Z = ∅) := by
  have hh := power_count hC (half_pos he)
  filter_upwards [tendsto_sqrt_atTop.eventually hh,eventually_gt_atTop 0,
    (tendsto_sqrt_atTop.const_mul_atTop (half_pos he)).eventually
      (eventually_ge_atTop (log 2))] with Y hp hy hl
  intro X hx hX
  rw [sq_sqrt hy.le] at hp
  obtain ⟨h₁,h₂⟩ := hp X hx hX
  have h₃ := excess_to_log (Nat.cast_nonneg _) hl h₁ h₂
  rw [← mul_assoc, mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h₃
  have h₄ := h₂.trans (Real.exp_le_exp.mpr
    (add_le_add_right (mul_le_mul_of_nonneg_right (half_le_self he.le) (sqrt_nonneg _)) _))
  refine ⟨h₃,h₄,?_⟩
  intro h
  have hn := h₄.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have hl' : (zeroColumns X (C*X) (X/Y)).card < 1 := by exact_mod_cast hn
  exact Finset.card_eq_zero.mp (by omega)

end
end Goldbach
