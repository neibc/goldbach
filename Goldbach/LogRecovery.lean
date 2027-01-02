module

public import Goldbach.PrimeGaps
public import Goldbach.ZeroColumns

/-!
# Nearly linear recovery from a short-interval hypothesis

The reduction is conditional. No short-interval estimate is assumed
as an axiom. The proof also uses Bertrand's postulate and the ordinary
prime number theorem, both from Mathlib.
-/

@[expose] public section

open Finset Filter Real Topology
open scoped Classical
namespace Goldbach
noncomputable section

theorem raisedProduct_positive {Y : ℝ} {S : Finset ℕ}
    (h : ∀ p ∈ S, p.Prime) : 0 < raisedProduct Y nextAfter S := by
  apply prod_pos
  intro p hp
  split
  · exact (nextAfter_spec p).2.pos
  · exact (h p hp).pos

theorem raisedProduct_log (Y : ℝ) {d : ℕ} (hd : Squarefree d) :
    log (raisedProduct Y nextAfter d.primeFactors) - log (d : ℝ) =
      ∑ p ∈ d.primeFactors with Y < (Nat.cast p : ℝ), gapCost p := by
  have hh : ∀ p ∈ d.primeFactors, p.Prime := fun _ h => (Nat.mem_primeFactors.mp h).1
  have he := log_prime_product hh
  rw [Nat.prod_primeFactors_of_squarefree hd] at he
  rw [he,raisedProduct,Nat.cast_prod,log_prod,← sum_sub_distrib,sum_filter]
  · refine sum_congr rfl fun p _ => ?_
    split <;> simp [gapCost, *]
  · intro p hp
    split
    · exact (Nat.cast_pos.mpr (nextAfter_spec p).2.pos).ne'
    · exact (Nat.cast_pos.mpr (hh p hp).pos).ne'

/-- The log of the product increase is small. Long gaps spend a
reciprocal tail and the other gaps spend at most a fixed multiple
of the total log of the selected primes. -/
theorem raisedProduct_budget {θ ε : ℝ} (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hs : reciprocalTail (primeMiss θ)) (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ,
      4 * Y^(θ-1) * log X ≤ ε * log Y →
      ∀ d : ℕ, (d : ℝ) ≤ X → Squarefree d →
      log (raisedProduct Y nextAfter d.primeFactors) - log (d : ℝ) < 2 * ε := by
  obtain ⟨M,hM⟩ := largeGap_total ht ht' hs he
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (M : ℝ)] with Y hY hYM
  intro X hb d hd hf
  let S := d.primeFactors.filter fun p => Y < (Nat.cast p : ℝ)
  let U := S.filter fun p => ¬largeGap θ p
  have hY₀ := zero_lt_one.trans hY
  have hpf : ∀ p ∈ d.primeFactors, p.Prime := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hbig : (∑ p ∈ S with largeGap θ p, gapCost p) < ε := by
    apply hM
    intro p hp
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    obtain ⟨hp,hpY⟩ := mem_filter.mp hp
    exact ⟨hpf p hp,by exact_mod_cast hYM.trans_lt hpY,hg⟩
  have hU : U ⊆ d.primeFactors := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hsum : (U.card : ℝ) * log Y ≤ log X := by
    have hlog := log_prime_product hpf
    rw [Nat.prod_primeFactors_of_squarefree hf] at hlog
    calc
      (U.card : ℝ) * log Y = ∑ _p ∈ U, log Y := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ U, log (p : ℝ) :=
        sum_le_sum fun _ hp => log_le_log hY₀ (mem_filter.mp (mem_filter.mp hp).1).2.le
      _ ≤ ∑ p ∈ d.primeFactors, log (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hU (fun p hp _ =>
          log_nonneg (by exact_mod_cast (hpf p hp).one_lt.le))
      _ = log d := hlog.symm
      _ ≤ log X := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf.ne_zero)) hd
  have hsmall : (∑ p ∈ U, gapCost p) ≤ ε := by
    have h := sum_le_card_nsmul U gapCost (4 * Y^(θ-1)) (fun p hp => by
      obtain ⟨h,hg⟩ := mem_filter.mp hp
      exact smallGap_bound ht' hY₀ (mem_filter.mp h).2 hg)
    rw [nsmul_eq_mul] at h
    apply h.trans
    apply le_of_mul_le_mul_right _ (log_pos hY)
    have hh := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ 4 * Y^(θ-1) by positivity)
    linarith
  rw [raisedProduct_log Y hf,← sum_filter_add_sum_filter_not S (largeGap θ)]
  change (∑ p ∈ S with largeGap θ p, gapCost p) + (∑ p ∈ U, gapCost p) < _
  linarith

theorem gap_budget_inverse {C θ : ℝ} (hC : 1 < C) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hs : reciprocalTail (primeMiss θ)) :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ, 0 < X →
      4 * Y^(θ-1) * log X ≤ (log C / 4) * log Y →
      ∀ D : ℕ, (D : ℝ) ≤ X / Y → IntegerInverse X (C*X) D := by
  let t := √C
  have hc := zero_lt_one.trans hC
  have ht₁ : 1 < t := by
    have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
    have ht₂ : t^2 = C := Real.sq_sqrt hc.le
    nlinarith
  have ht₀ := zero_lt_one.trans ht₁
  filter_upwards [eventually_ge_atTop 2,eventual_primeSupply 1 ht₁,
    raisedProduct_budget ht ht' hs (show 0 < log C / 4 by have := log_pos hC; positivity)]
    with Y hY hp hh
  intro X hx hb D hD
  have hY₁ : 1 ≤ Y := by linarith
  have hY₀ := zero_lt_one.trans_le hY₁
  have hdx := hD.trans (div_le_self hx.le hY₁)
  apply integer_inverse_of_gaps hY hdx (s := nextAfter)
    (fun x _ _ => ⟨(nextAfter_spec x).2,(nextAfter_spec x).1⟩)
  intro d hd hd' _ hf
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdD := (Nat.cast_le.mpr hd').trans hD
  have hYd : Y ≤ X/d :=
    (le_div_iff₀' hd₀).mpr ((le_div_iff₀ hY₀).mp hdD)
  obtain ⟨q,hq,_,hl,hu⟩ := hp _ hYd ∅ (by simp)
  refine ⟨q,hq,hYd.trans_lt hl,(div_lt_iff₀' hd₀).mp hl,?_⟩
  have hbound := hh X hb d ((Nat.cast_le.mpr hd').trans hdx) hf
  have hp₀ : 0 < (raisedProduct Y nextAfter d.primeFactors : ℝ) :=
    Nat.cast_pos.mpr (raisedProduct_positive fun p h => (Nat.mem_primeFactors.mp h).1)
  have hprod : (raisedProduct Y nextAfter d.primeFactors : ℝ) ≤ t * d := by
    rw [← log_le_log_iff hp₀ (mul_pos ht₀ hd₀),log_mul ht₀.ne' hd₀.ne']
    have htlog : log t = log C/2 := Real.log_sqrt hc.le
    linarith
  calc
    _ ≤ (t * d) * (t * (X/d)) :=
      mul_le_mul hprod hu (Nat.cast_nonneg _) (mul_nonneg ht₀.le hd₀.le)
    _ = t^2 * X := by field_simp
    _ = C * X := by rw [show t^2 = C from Real.sq_sqrt hc.le]

/-- If the reciprocal tail condition holds with exponent θ, then
Y = (log X)^κ is sufficient for any κ(1-θ) ≥ 1. -/
theorem integer_inverse_log_tail {C θ κ : ℝ} (hC : 1 < C)
    (ht : 0 ≤ θ) (ht' : θ < 1) (hk : 1 ≤ κ*(1-θ))
    (hs : reciprocalTail (primeMiss θ)) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, (D : ℝ) ≤ X/(log X)^κ →
      IntegerInverse X (C*X) D := by
  have hk₀ : 0 < κ := pos_of_mul_pos_left (zero_lt_one.trans_le hk) (sub_pos.mpr ht').le
  have hY := (tendsto_rpow_atTop hk₀).comp tendsto_log_atTop
  have hc := log_pos hC
  filter_upwards [hY.eventually (gap_budget_inverse hC ht ht'.le hs),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hY).eventually (eventually_ge_atTop (16 / log C)),
    eventually_gt_atTop 0] with X h hL hlog hx
  apply h X hx
  change 1 ≤ log X at hL
  change 16 / log C ≤ log ((log X)^κ) at hlog
  change 4 * ((log X)^κ)^(θ-1) * log X ≤ (log C/4) * log ((log X)^κ)
  have hpow : ((log X)^κ)^(θ-1) * log X ≤ 1 := by
    have hL₀ := zero_lt_one.trans_le hL
    have hneg : κ*(θ-1) ≤ (-1:ℝ) := by linarith
    rw [← Real.rpow_mul hL₀.le]
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL hneg)
      hL₀.le).trans ?_
    rw [Real.rpow_neg hL₀.le,Real.rpow_one,inv_mul_cancel₀ hL₀.ne']
  linarith [(div_le_iff₀ hc).mp hlog]

/-- Transfer of an almost-all short-interval estimate to every column.
The estimate appears as a hypothesis of the theorem. -/
theorem integer_inverse_log_of_exceptions {C θ κ : ℝ} (hC : 1 < C)
    (ht : 0 ≤ θ) (ht' : θ < 1) (hk : 1 ≤ κ*(1-θ))
    (hs : sparseExceptions (primeMiss θ)) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, (D : ℝ) ≤ X/(log X)^κ →
      IntegerInverse X (C*X) D :=
  integer_inverse_log_tail hC ht ht' hk (reciprocalTail_of_sparse hs)

/-- The specialization of the reduction used for the exponent 20/19 + ε.
This assumes the indicated short-interval input for θ arbitrarily close
to 1/20 from above. No such prime distribution theorem is postulated. -/
theorem integer_inverse_jia_reduction {C ε : ℝ} (hC : 1 < C) (he : 0 < ε)
    (hj : ∀ δ : ℝ, 0 < δ → ∃ θ : ℝ, 1/20 < θ ∧ θ < 1/20 + δ ∧
      sparseExceptions (primeMiss θ)) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, (D : ℝ) ≤ X/(log X)^(20/19 + ε) →
      IntegerInverse X (C*X) D := by
  let κ := 20/19 + ε
  have hk : 0 < κ := by unfold κ; positivity
  have hδ : 0 < 19/20 - 1/κ := sub_pos.mpr ((div_lt_iff₀ hk).mpr (by unfold κ; linarith))
  obtain ⟨θ,ht,hθ,hs⟩ := hj _ hδ
  have h₁ : 1/κ < 1 - θ := by linarith
  have h₂ := (div_lt_iff₀' hk).mp h₁
  have ht₁ := (div_pos one_pos hk).trans h₁
  exact integer_inverse_log_of_exceptions hC (by linarith) (by linarith) h₂.le hs

end
end Goldbach
