module

public import Goldbach.DyadicTheta

/-!
# A zero column above an explicit threshold

The construction uses a short interval of squarefree multipliers and an upper bound on their excluded primes.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem theta_double_upper (m : ℕ) :
    Chebyshev.theta (2*(m:ℝ)) - Chebyshev.theta m ≤ 7/5 * m := by
  have hu : primorial (m+m) ≤ primorial m * 4^m := by
    apply (primorial_add_le le_rfl).trans
    rw [← two_mul]
    exact Nat.mul_le_mul_left _ (Nat.centralBinom_le_four_pow m)
  rw [sub_le_iff_le_add,add_comm,Chebyshev.theta_eq_log_primorial,
    Chebyshev.theta_eq_log_primorial,Nat.floor_natCast,two_mul,← Nat.cast_add,Nat.floor_natCast]
  apply (log_le_log (Nat.cast_pos.mpr (primorial_pos _)) (Nat.cast_le.mpr hu)).trans
  have hp := primorial_pos m
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),
    log_pow,mul_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right log_four_bounds.2 (by positivity))

theorem pi_below_quarter {n : ℝ} (hn : 2^17 ≤ n) :
    (⌊2*(n^2+1)⌋₊.primesLE.card:ℝ) ≤ n^2/4 := by
  let v := 2*(n^2+1)
  have hp : 0 < n := by linarith
  have hv : 1 < v := by unfold v; nlinarith
  have hs : √v ≤ 2*n := sqrt_le_iff.mpr ⟨by positivity,by unfold v; nlinarith⟩
  have hl : 34/3 ≤ log √v := by
    have hh : n ≤ √v := le_sqrt_of_sq_le (by unfold v; nlinarith)
    apply le_trans _ (log_le_log (by positivity : (0:ℝ)<2^17) (hn.trans hh))
    rw [log_pow]
    norm_num
    linarith only [log_two_gt_d9]
  rw [Nat.primesLE_card_eq_primeCounting]
  apply (Chebyshev.pi_le_log4_mul_div hv).trans
  have hm : log 4 * v / log √v ≤ 21/170 * v := by
    rw [div_le_iff₀ (by linarith : 0 < log √v)]
    have hv₀ : 0 < v := by linarith
    linarith only [mul_le_mul_of_nonneg_right log_four_bounds.2 hv₀.le,
      mul_le_mul_of_nonneg_left hl hv₀.le]
  unfold v at *
  nlinarith only [hm,hs,hn,mul_le_mul_of_nonneg_right hn hp.le]


theorem square_completion_scale {n : ℝ} (hn : 2 ≤ n) :
    2*(n^2+1)+1 ≤ exp (4*n) ∧
      (2:ℝ)^⌊2*n⌋₊.primesLE.card ≤ exp (4*n) := by
  have hp : 0 < n := by linarith
  constructor
  · have h : 2*(n^2+1)+1 ≤ (2*n+1)^2 := by nlinarith
    rw [show 4*n = 2*n+2*n by ring,exp_add,← sq]
    exact h.trans (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow]
  have hc := primesThrough_bound (by positivity : (0:ℝ) ≤ 2*n)
  linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) ⌊2*n⌋₊.primesLE.card),hc,hp]

theorem square_barrier_cost {n : ℕ} (hn : 3 ≤ (n:ℝ)) :
    log (barrierProduct ((n:ℝ)^2) (2*((n:ℝ)^2+1)) (2*n)) ≤ 7/5*(n:ℝ)^2 + 15*n := by
  have hp : 0 < (n:ℝ) := by linarith
  have h := theta_double_upper (n^2)
  rw [Nat.cast_pow] at h
  let v := 2*((n:ℝ)^2+1)
  have hv : 1 ≤ v := by unfold v; nlinarith
  have hl : log v ≤ 4*n := by
    rw [log_le_iff_le_exp (by linarith : 0 < v)]
    exact (le_add_of_nonneg_right zero_le_one).trans (square_completion_scale (by linarith)).1
  have hθ := theta_unit_cost (by positivity : 0 ≤ 2*(n:ℝ)^2)
    (show 2*(n:ℝ)^2 ≤ v by unfold v; linarith) hv
  rw [show v-2*(n:ℝ)^2+1 = 3 by unfold v; ring] at hθ
  rw [barrier_log (by nlinarith) (by nlinarith) (by linarith)]
  have hz := Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ 2*(n:ℝ))
  linarith only [h,hθ,hl,hz,Chebyshev.theta_nonneg 2,
    mul_le_mul_of_nonneg_right log_four_bounds.2 hp.le,hp]


theorem missing_above_large {X n : ℕ} (hn : 2^17 ≤ (n:ℝ)) (hx : 0 < (X:ℝ))
    (hl : 29/20*(n:ℝ)^2 - 2 ≤ log X) : ¬everyColumnHit X (n^2) := by
  let m := (n:ℝ)^2
  let v := 2*(m+1)
  let z := 2*(n:ℝ)
  let D := barrierProduct m v z
  let b := (X:ℝ)/(D*m)
  let R := exp (4*n)
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 0 < m := by unfold m; positivity
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr (barrier_pos ..)
  have hb : 0 < b := by unfold b; positivity
  have hr : 0 < R := exp_pos _
  have hlog : R^8 ≤ b := by
    rw [← log_le_log_iff (by positivity) hb]
    unfold R b
    rw [log_pow,log_exp,log_div hx.ne' (by positivity),log_mul hD.ne' hm.ne']
    have hd : log D ≤ 7/5*m+15*n := square_barrier_cost (by linarith)
    unfold m at *
    rw [log_pow]
    norm_num
    nlinarith only [hd,hl,hn,log_le_sub_one_of_pos hp,mul_le_mul_of_nonneg_right hn hp.le]
  obtain ⟨h₁,h₂⟩ := square_completion_scale (by linarith : 2 ≤ (n:ℝ))
  have h₃ : 8 ≤ R := by unfold R; linarith [add_one_le_exp (4*(n:ℝ))]
  have h₄ : m+1 ≤ R := by unfold m R; linarith only [h₁,hm]
  have hc := completion_to_count hx (by norm_num : (1:ℝ)<2) hm le_rfl
    (show 4 ≤ z by unfold z; linarith) (show z ≤ m by unfold z m; nlinarith)
    (show v = 2*(m+1) from rfl) (by unfold v z m; nlinarith)
    (pi_below_quarter hn) (show b = (X:ℝ)/(D*m) from rfl) h₃ h₄ h₁ h₂ hlog
  intro h
  rw [everyColumnHit_iff,Nat.cast_pow] at h
  rw [h,card_empty,Nat.cast_zero] at hc
  exact (not_le.mpr (div_pos hb (pow_pos hr 3))) hc

end
end Goldbach
