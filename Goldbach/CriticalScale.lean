module

public import Goldbach.CompletionBound

/-!
# Primes forced by a zero column at the critical scale

Let Y be the least possible multiplier scale. The least cost of
covering the primes alone is an infimum over u ≥ Y. The ordinary
prime number theorem localizes every affordable u near Y.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

def intervalPrimeCost (C u : ℝ) := Chebyshev.theta (C*u) - Chebyshev.theta u

def minPrimeCost (C Y : ℝ) := sInf (intervalPrimeCost C '' Set.Ici Y)

theorem minPrimeCost_le {C Y u : ℝ} (hC : 1 < C) (hY : 0 ≤ Y) (hu : Y ≤ u) :
    minPrimeCost C Y ≤ intervalPrimeCost C u := by
  refine csInf_le ⟨0,?_⟩ (Set.mem_image_of_mem _ hu)
  rintro _ ⟨x,hx,rfl⟩
  have hx₀ := hY.trans hx
  exact sub_nonneg.mpr (Chebyshev.theta_mono (le_mul_of_one_le_left hx₀ hC.le))

theorem intervalPrimeCost_near {C Y a : ℝ} (ha : 0 < a) :
    ∃ u, Y ≤ u ∧ intervalPrimeCost C u < minPrimeCost C Y + a := by
  have hn : (intervalPrimeCost C '' Set.Ici Y).Nonempty :=
    ⟨intervalPrimeCost C Y, Set.mem_image_of_mem _ (show Y ∈ Set.Ici Y by simp)⟩
  obtain ⟨_,⟨u,hu,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ ha)
  exact ⟨u,hu,h⟩

theorem intervalPrimeCost_window {C K : ℝ} (hC : 1 < C) (hK : 1 < K) :
    ∀ᶠ Y : ℝ in atTop, ∀ u, Y ≤ u → intervalPrimeCost C u ≤ (C-1)*Y → u+1 ≤ K*Y := by
  have hC₀ : 0 < C-1 := sub_pos.mpr hC
  have hK₀ := zero_lt_one.trans hK
  obtain ⟨a,ha,ha'⟩ := exists_between (show (C-1)/K < C-1 by
    exact div_lt_self hC₀ hK)
  have hap := (div_pos hC₀ hK₀).trans ha
  have hde : 0 < a*K-(C-1) := sub_pos.mpr ((div_lt_iff₀ hK₀).mp ha)
  have hc := (theta_slice_limit (zero_lt_one.trans hC)).eventually (lt_mem_nhds ha')
  obtain ⟨M,hM⟩ := hc.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0,
    (tendsto_id.const_mul_atTop hde).eventually (eventually_ge_atTop a)] with Y hY h₀ ht
  intro u hu h
  have hu₀ := h₀.trans_le hu
  have he : a*u < intervalPrimeCost C u := (lt_div_iff₀ hu₀).mp (hM u (hY.trans hu))
  change a ≤ (a*K-(C-1))*Y at ht
  apply le_of_mul_le_mul_left _ hap
  linarith only [ht,he,h]

theorem theta_unit_cost {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 1 ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a ≤ (b-a+1)*log b := by
  have hsub : primeSlice a b ⊆ Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    intro p hp
    obtain ⟨_,hl,hr⟩ := mem_primeSlice.mp hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr hl,Nat.le_floor hr⟩
  have hcard : ((primeSlice a b).card : ℝ) ≤ b-a+1 := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hab)]
    linarith [Nat.lt_floor_add_one a,Nat.floor_le (ha.trans hab)]
  rw [← primeSlice_log hab]
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard (log_nonneg hb))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro p hp
  obtain ⟨hp,_,h⟩ := mem_primeSlice.mp hp
  exact log_le_log (Nat.cast_pos.mpr hp.pos) h

theorem scale_polynomial (m : ℕ) (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, K * t^m ≤ exp (a*t) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop m ha).tendsto_div_nhds_zero.const_mul K
  filter_upwards [h.eventually (gt_mem_nhds (show K*0 < 1 by simp))] with t ht
  change K * (t^m / exp (a*t)) < 1 at ht
  rw [← mul_div_assoc, div_lt_iff₀ (exp_pos _),one_mul] at ht
  exact ht.le

theorem scale_sieve {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, (2:ℝ)^⌊b*t⌋₊.primesLE.card ≤ exp (a*t) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hp := primesThrough_sparse (show 0 < a/(b*log 2) by positivity)
  filter_upwards [(tendsto_id.const_mul_atTop hb).eventually hp] with t ht
  change (⌊b*t⌋₊.primesLE.card : ℝ) ≤ a/(b*log 2)*(b*t) at ht
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_pow, log_exp]
  refine (mul_le_mul_of_nonneg_right ht h₂.le).trans ?_
  apply le_of_eq
  field_simp

end
end Goldbach
