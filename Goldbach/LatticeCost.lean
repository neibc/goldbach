module

public import Goldbach.CriticalCount

/-!
# Comparing critical counts with prime power deficits

A sampling sequence may have gaps of order x^b. For b ≥ 1/2, a
power bound on its log counts is equivalent to a one-sided bound
on the Chebyshev increments at every sufficiently large real point.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

def logCritical (C Y : ℝ) : ℝ :=
  let X := exp ((C-1)*Y)
  log (1 + ((zeroColumns X (C*X) (X/Y)).card : ℝ))

def smallOn (C : ℝ) (ys : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, logCritical C (ys n) ≤ K * (ys n)^b

def intervalDeficit (C b : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop, (C-1)*x - powerCost C x ≤ K * x^b

def leftCoverage (ys : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, ys n ≤ x ∧ x - ys n ≤ A * x^b

theorem logCritical_bound {C : ℝ} (hC : 1 < C) :
    ∀ᶠ Y : ℝ in atTop,
      (C-1)*Y - minPowerCost C Y ≤ logCritical C Y + 2*√Y ∧
      logCritical C Y ≤ max ((C-1)*Y - minPowerCost C Y) 0 + √Y := by
  filter_upwards [critical_count hC zero_lt_one] with Y h
  have hh := (h (exp ((C-1)*Y)) (exp_pos _) (log_exp _).le).1
  simp only [columnExcess,log_exp,one_mul,abs_le] at hh
  unfold logCritical
  dsimp only
  constructor
  · linarith [hh.1, le_max_left ((C-1)*Y-minPowerCost C Y-√Y) 0]
  have ht := max_le_max_left 0 (sub_le_self ((C-1)*Y-minPowerCost C Y) (sqrt_nonneg Y))
  rw [max_comm,max_comm 0] at ht
  linarith [hh.2]

theorem coverage_near {ys : ℕ → ℝ} {b : ℝ} (hb : b < 1) (hc : leftCoverage ys b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x : ℝ in atTop,
      ∃ n : ℕ, x/2 ≤ ys n ∧ ys n ≤ x ∧ x - ys n ≤ A * x^b := by
  obtain ⟨A,hA,ha⟩ := hc
  refine ⟨A,hA,?_⟩
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ha,eventually_gt_atTop 0, ht.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num))] with x hh hx hl
  obtain ⟨n,h₁,h₂⟩ := hh
  have he : A*x^(-(1-b))*x = A*x^b := by
    rw [mul_assoc,← Real.rpow_add_one hx.ne',show -(1-b)+1=b by ring]
  refine ⟨n,?_,h₁,h₂⟩
  linarith [mul_lt_mul_of_pos_right hl hx]


theorem deficit_of_smallOn {C b : ℝ} {ys : ℕ → ℝ} (hC : 1 < C)
    (hb : 1/2 ≤ b) (hb' : b < 1) (hc : leftCoverage ys b) (hs : smallOn C ys b) :
    intervalDeficit C b := by
  obtain ⟨A,hA,ha⟩ := coverage_near hb' hc
  obtain ⟨K,hK,hk⟩ := hs
  have hd : 0 < C-1 := sub_pos.mpr hC
  have hb₀ : 0 ≤ b := by linarith
  refine ⟨(C-1)*A+K+2,by positivity,?_⟩
  obtain ⟨n₀,hn⟩ := hk.exists_forall_of_atTop
  obtain ⟨M,hM⟩ := ((Set.finite_Iio n₀).image ys).bddAbove
  obtain ⟨L,hL⟩ := (logCritical_bound hC).exists_forall_of_atTop
  filter_upwards [ha,eventually_ge_atTop 2,eventually_gt_atTop (2*M),
    eventually_ge_atTop (2*L)] with x h hx hm hl
  obtain ⟨n,hlo,hhi,hgap⟩ := h
  have h₁ : 1 ≤ ys n := by linarith
  have h₀ := zero_le_one.trans h₁
  have h₂ : n₀ ≤ n := by
    by_contra! hlt
    have : ys n ≤ M := hM (Set.mem_image_of_mem ys (Set.mem_Iio.mpr hlt))
    linarith
  have h₃ := (hL (ys n) (by linarith)).1
  have h₄ := minPowerCost_le hC h₀ hhi
  have h₅ := Real.rpow_le_rpow h₀ hhi hb₀
  have h₆ : √(ys n) ≤ x^b := by
    rw [sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le h₁ hb).trans h₅
  have h₇ := (hn n h₂).trans (mul_le_mul_of_nonneg_left h₅ hK)
  linarith only [h₃,h₄,h₆,h₇,mul_le_mul_of_nonneg_left hgap hd.le]

theorem powerCost_limit {C : ℝ} (hc : 0 < C) :
    Tendsto (fun x => powerCost C x / x) atTop (𝓝 (C-1)) := by
  have h := Chebyshev.tendsto_psi_div_atTop
  simpa only [powerCost,sub_div,one_mul] using (scale_ratio_limit hc h).sub h

theorem minPowerCost_of_deficit {C b : ℝ} (hC : 1 < C) (hb : 0 ≤ b)
    (hd : intervalDeficit C b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, (C-1)*Y - minPowerCost C Y ≤ K * Y^b := by
  obtain ⟨K,hK,hk⟩ := hd
  have hp : 0 < C-1 := sub_pos.mpr hC
  obtain ⟨M,hM⟩ := hk.exists_forall_of_atTop
  obtain ⟨L,hL⟩ := ((powerCost_limit (zero_lt_one.trans hC)).eventually (lt_mem_nhds
    (show (C-1)/2 < C-1 by linarith))).exists_forall_of_atTop
  refine ⟨K*2^b,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop L,eventually_gt_atTop 0]
    with Y hY hL' hy
  rw [sub_le_comm, mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy.le]
  refine le_csInf ⟨powerCost C Y,Set.mem_image_of_mem _ (show Y ∈ Set.Ici Y by simp)⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  have hu' : Y ≤ u := hu
  have hu₀ := hy.trans_le hu'
  rcases le_or_gt u (2*Y) with h|h
  · linarith only [hM u (hY.trans hu'),
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu₀.le h hb) hK,
      mul_le_mul_of_nonneg_left hu' hp.le]
  have h₁ := (lt_div_iff₀ hu₀).mp (hL u (hL'.trans hu'))
  have h₂ : 0 ≤ K*(2*Y)^b := by positivity
  linarith only [h₁,h₂,mul_lt_mul_of_pos_left h hp]


theorem smallOn_of_deficit {C b : ℝ} {ys : ℕ → ℝ} (hC : 1 < C)
    (hb : 1/2 ≤ b) (ht : Tendsto ys atTop atTop) (hd : intervalDeficit C b) :
    smallOn C ys b := by
  obtain ⟨K,hK,hk⟩ := minPowerCost_of_deficit hC (by linarith) hd
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [ht.eventually hk,ht.eventually (logCritical_bound hC),
    ht.eventually (eventually_ge_atTop 1)] with n h hl h₁
  apply hl.2.trans
  rw [add_mul,one_mul,sqrt_eq_rpow]
  exact add_le_add (max_le h (mul_nonneg hK (Real.rpow_nonneg (zero_le_one.trans h₁) _)))
    (Real.rpow_le_rpow_of_exponent_le h₁ hb)

theorem smallOn_iff {C b : ℝ} {ys : ℕ → ℝ} (hC : 1 < C)
    (hb : 1/2 ≤ b) (hb' : b < 1) (ht : Tendsto ys atTop atTop)
    (hc : leftCoverage ys b) : smallOn C ys b ↔ intervalDeficit C b :=
  ⟨deficit_of_smallOn hC hb hb' hc,smallOn_of_deficit hC hb ht⟩

theorem arithmetic_coverage {h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b) :
    leftCoverage (fun n => h*n) b := by
  refine ⟨h,hh.le,?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx₀ := zero_le_one.trans hx
  refine ⟨⌊x/h⌋₊,?_,?_⟩
  · exact (le_div_iff₀' hh).mp (Nat.floor_le (div_nonneg hx₀ hh.le))
  have hl := (div_lt_iff₀' hh).mp (Nat.lt_floor_add_one (x/h))
  apply le_trans _ (le_mul_of_one_le_right hh.le (Real.one_le_rpow hx hb))
  linarith

theorem lattice_iff {C h b : ℝ} (hC : 1 < C) (hh : 0 < h)
    (hb : 1/2 ≤ b) (hb' : b < 1) :
    smallOn C (fun n => h*n) b ↔ intervalDeficit C b :=
  smallOn_iff hC hb hb' (tendsto_natCast_atTop_atTop.const_mul_atTop hh)
    (arithmetic_coverage hh (by linarith))

end
end Goldbach
