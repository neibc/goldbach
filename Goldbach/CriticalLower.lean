module

public import Goldbach.CriticalScale

/-!
# Completions at square-root precision

At Y = t² choose u just above the infimum for the forced primes.
For a fixed B > √C, the additional odd primes through B t suffice to
block composites. The argument uses no estimate on primes in short
intervals.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem completion_setup {C B a : ℝ} (hC : 1 < C) (hB : √C < B) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, ∀ u, t^2 ≤ u → intervalPrimeCost C u ≤ (C-1)*t^2 →
    let z := B*t
    let v := C*(u+1)
    let R := exp (a*t)
    4 ≤ z ∧ z < u ∧ v ≤ z^2 ∧ (⌊v⌋₊.primesLE.card : ℝ) ≤ u/4 ∧
    8 ≤ R ∧ u+1 ≤ R ∧ v+1 ≤ R ∧ (2 : ℝ)^⌊z⌋₊.primesLE.card ≤ R ∧
    Chebyshev.theta z ≤ (B+a)*t := by
  have hC₀ := zero_lt_one.trans hC
  have hb := (sqrt_pos.mpr hC₀).trans hB
  have hk : 1 < B^2/C := by
    rw [one_lt_div hC₀]
    nlinarith [sq_sqrt hC₀.le,sqrt_nonneg C]
  have hπ := primesThrough_sparse (show 0 < 1/(4*B^2) by positivity)
  obtain ⟨M,hM⟩ := hπ.exists_forall_of_atTop
  have ht₂ := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  have ht := scale_ratio_limit hb Chebyshev.tendsto_theta_div_atTop
  rw [one_mul] at ht
  filter_upwards [ht₂.eventually (intervalPrimeCost_window hC hk), ht₂.eventually (eventually_ge_atTop M),
    eventually_ge_atTop 1, eventually_gt_atTop B,
    (tendsto_id.const_mul_atTop hb).eventually (eventually_ge_atTop 4),
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop 8),
    scale_polynomial 2 (B^2+1) ha, scale_sieve ha hb,
    ht.eventually (gt_mem_nhds (show B < B+a by linarith))]
    with t hw hm ht₁ hBt h₄ h₈ hpol hs hθ
  intro u hu hc
  have ht₀ := zero_lt_one.trans_le ht₁
  have h₀ : 0 < u := (by positivity : 0 < t^2).trans_le hu
  have hu' : u+1 ≤ C*(u+1) := le_mul_of_one_le_left (by positivity) hC.le
  have hv : C*(u+1) ≤ (B*t)^2 := by
    have h := hw u hu hc
    change u+1 ≤ B^2/C*t^2 at h
    rw [div_mul_eq_mul_div,(le_div_iff₀ hC₀)] at h
    rw [mul_pow,mul_comm C]
    exact h
  have hv' : C*(u+1)+1 ≤ exp (a*t) := by
    apply le_trans _ hpol
    nlinarith [show 1 ≤ t^2 by nlinarith]
  have hπ' := hM (C*(u+1))
    (le_trans (show M ≤ t^2 from hm) (hu.trans (by linarith)))
  refine ⟨h₄,by nlinarith,hv,hπ'.trans ?_,h₈,by linarith,hv',hs,?_⟩
  · calc
      _ ≤ 1/(4*B^2) * (B*t)^2 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = t^2/4 := by field_simp
      _ ≤ u/4 := by linarith
  · exact ((div_lt_iff₀ ht₀).mp hθ).le

theorem completion_price {C B a t u : ℝ} (hC : 1 < C)
    (hz : 4 ≤ B*t) (hzu : B*t < u) (hr : C*(u+1)+1 ≤ exp (a*t))
    (ht : Chebyshev.theta (B*t) ≤ (B+a)*t)
    (hc : intervalPrimeCost C u < minPrimeCost C (t^2) + a*t) :
    log ((barrierProduct u (C*(u+1)) (B*t) : ℝ) * u) ≤
      minPrimeCost C (t^2) + (B + (C+4)*a)*t := by
  have hu : 1 < u := by linarith
  have huv : u < C*(u+1) := by nlinarith
  have hv := hu.trans huv
  have hl : 0 < (barrierProduct u (C*(u+1)) (B*t) : ℝ) := Nat.cast_pos.mpr (barrier_pos ..)
  have hvp : log (C*(u+1)) ≤ a*t :=
    (log_le_log (zero_lt_one.trans hv) (by linarith : C*(u+1) ≤ exp (a*t))).trans_eq
      (log_exp _)
  have hθ := theta_unit_cost (a := C*u) (b := C*(u+1))
    (by nlinarith) (by nlinarith) hv.le
  have hu' := (log_le_log (zero_lt_one.trans hu) huv.le).trans hvp
  rw [log_mul hl.ne' (zero_lt_one.trans hu).ne', barrier_log huv hzu (by linarith)]
  unfold intervalPrimeCost at hc
  linarith only [hc,hu',ht,hθ,Chebyshev.theta_nonneg 2,
    mul_le_mul_of_nonneg_left hvp (show 0 ≤ C+1 by linarith)]

theorem critical_many_aux {C B a : ℝ} (hC : 1 < C) (hB : √C < B) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℝ, 0 < X → log X ≤ (C-1)*t^2 →
      log X - minPrimeCost C (t^2) - (B+(C+13)*a)*t ≤
      log (1 + ((zeroColumns X (C*X) (X/t^2)).card : ℝ)) := by
  filter_upwards [completion_setup hC hB ha, eventually_gt_atTop 0] with t ht ht₀
  intro X hx hX
  have hn : 1 ≤ 1 + ((zeroColumns X (C*X) (X/t^2)).card : ℝ) := by simp
  by_cases he : log X - minPrimeCost C (t^2) - (B+(C+13)*a)*t ≤ 0
  · exact he.trans (log_nonneg hn)
  have ha' := mul_pos ha ht₀
  have hb := (sqrt_nonneg C).trans_lt hB
  have hpay : a*t ≤ (B+(C+13)*a)*t := by
    apply mul_le_mul_of_nonneg_right _ ht₀.le
    nlinarith
  obtain ⟨u,hu,huc⟩ := intervalPrimeCost_near (C := C) (Y := t^2) ha'
  obtain ⟨hz,hzu,hv,hπ,hR,h₁,h₂,h₃,h₄⟩ := ht u hu (by linarith only [huc,he,hX,hpay])
  have hu₀ := (by positivity : 0 < t^2).trans_le hu
  have hc := completion_price hC hz hzu h₂ h₄ huc
  let W := X / ((barrierProduct u (C*(u+1)) (B*t) : ℝ) * u)
  have hp : 0 < (barrierProduct u (C*(u+1)) (B*t) : ℝ) := Nat.cast_pos.mpr (barrier_pos ..)
  have hw : 0 < W := div_pos hx (mul_pos hp hu₀)
  have hlog : log W = log X - log ((barrierProduct u (C*(u+1)) (B*t) : ℝ)*u) :=
    log_div hx.ne' (mul_pos hp hu₀).ne'
  have hmin : exp (a*t)^8 ≤ W := by
    rw [← log_le_log_iff (by positivity) hw,log_pow,log_exp]
    push_cast
    linarith only [hc,he,hlog,ha']
  have hcard := completion_to_count hx hC (by positivity : 0 < t^2) hu hz hzu.le
    rfl hv hπ (show W = _ from rfl) hR h₁ h₂ h₃ hmin
  have hpos : 0 < W / exp (a*t)^3 := by positivity
  apply le_trans _ (log_le_log hpos (hcard.trans (le_add_of_nonneg_left zero_le_one)))
  rw [log_div hw.ne' (by positivity),log_pow,log_exp]
  push_cast
  linarith only [hc,hlog,ha',mul_pos hb ht₀]

/-- The lower bound on the count, including the cost of blocking composite
multipliers. The endpoint X may be anywhere up to the critical value. -/
theorem critical_many {C ε : ℝ} (hC : 1 < C) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℝ, 0 < X → log X ≤ (C-1)*t^2 →
      log X - minPrimeCost C (t^2) - (√C + ε)*t ≤
      log (1 + ((zeroColumns X (C*X) (X/t^2)).card : ℝ)) := by
  have h := critical_many_aux hC (show √C < √C + ε/2 by linarith)
    (show 0 < ε / (2*(C+13)) from div_pos he (by linarith))
  rw [show √C+ε/2+(C+13)*(ε/(2*(C+13))) = √C+ε by
    have : 0 < C+13 := by linarith
    field_simp
    ring] at h
  exact h

end
end Goldbach
