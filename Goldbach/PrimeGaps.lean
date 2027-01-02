module

public import Goldbach.ShortExceptions
public import Mathlib.NumberTheory.Bertrand

/-!
# Charging long prime gaps to distinct exceptional intervals

The interval attached to p is the first half of the gap up to the
next prime. If the gap is long, every starting integer in that half
is exceptional. The resulting sets are disjoint for distinct primes.
-/

@[expose] public section

open Finset Filter Real Topology
open scoped Classical
namespace Goldbach
noncomputable section

def nextAfter (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p+1))

theorem nextAfter_spec (p : ℕ) : p < nextAfter p ∧ (nextAfter p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p+1))

theorem nextAfter_le {p q : ℕ} (hq : q.Prime) (h : p < q) : nextAfter p ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (p+1)) (m := q) ⟨h,hq⟩

theorem nextAfter_double {p : ℕ} (hp : 0 < p) : nextAfter p ≤ 2*p := by
  obtain ⟨q,hq,hle,hq'⟩ := Nat.bertrand p hp.ne'
  exact (nextAfter_le hq hle).trans hq'

def gapHalf (p : ℕ) : Finset ℕ := Ioc p ((p + nextAfter p)/2)

def primeMiss (θ : ℝ) (n : ℕ) : Prop :=
  ¬∃ q : ℕ, q.Prime ∧ n ≤ q ∧ (q : ℝ) ≤ n + (n : ℝ)^θ

def largeGap (θ : ℝ) (p : ℕ) : Prop :=
  4 * (p : ℝ)^θ < (nextAfter p : ℝ) - p

def gapCost (p : ℕ) : ℝ := log (nextAfter p) - log (p : ℝ)

theorem gapHalf_disjoint {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    (S : Set ℕ).PairwiseDisjoint gapHalf := by
  apply Finset.pairwiseDisjoint_iff.mpr
  intro p hp q hq h
  obtain ⟨n,hn⟩ := h
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hn
  obtain ⟨hnp,hnp'⟩ := mem_Ioc.mp h₁
  obtain ⟨hnq,hnq'⟩ := mem_Ioc.mp h₂
  rcases lt_trichotomy p q with h | h | h
  · have := nextAfter_le (hs q hq) h
    omega
  · exact h
  · have := nextAfter_le (hs p hp) h
    omega

theorem gapHalf_misses {θ : ℝ} (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    {p : ℕ} (hp : 0 < p) (hg : largeGap θ p)
    {n : ℕ} (hn : n ∈ gapHalf p) : primeMiss θ n := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
  have hd := nextAfter_double hp
  have hn' : (n : ℝ) ≤ 2 * p := by exact_mod_cast (by omega : n ≤ 2*p)
  have hmid : 2 * (n : ℝ) ≤ p + (nextAfter p : ℝ) :=
    by exact_mod_cast (by omega : 2*n ≤ p + nextAfter p)
  have h₁ : (n : ℝ)^θ ≤ 2 * (p : ℝ)^θ := by
    calc
      (n : ℝ)^θ ≤ (2 * (p : ℝ))^θ := Real.rpow_le_rpow (by positivity) hn' ht
      _ ≤ 2 * (p : ℝ)^θ := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht'
  rintro ⟨q,hq,hqn,hq'⟩
  have h₂ : (nextAfter p : ℝ) ≤ q := by exact_mod_cast nextAfter_le hq (hl.trans_le hqn)
  unfold largeGap at hg
  linarith

theorem gapCost_linear {p : ℕ} (hp : 0 < p) :
    gapCost p ≤ ((nextAfter p : ℝ) - p) / p := by
  have hq : 0 < (nextAfter p : ℝ) := Nat.cast_pos.mpr (nextAfter_spec p).2.pos
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  unfold gapCost
  rw [← log_div hq.ne' hp'.ne', sub_div, div_self hp'.ne']
  exact log_le_sub_one_of_pos (div_pos hq hp')

theorem largeGap_charge {θ : ℝ} (ht : 0 ≤ θ)
    {p : ℕ} (hp : 0 < p) (hg : largeGap θ p) :
    gapCost p ≤ 6 * ∑ n ∈ gapHalf p, 1/(n : ℝ) := by
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hg' : p+2 ≤ nextAfter p := by
    unfold largeGap at hg
    have hh : (p : ℝ) + 2 ≤ (nextAfter p : ℝ) := by
      linarith [Real.one_le_rpow h₁ ht]
    exact_mod_cast hh
  have hcard : (nextAfter p : ℝ) - p ≤ 3 * (gapHalf p).card := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show nextAfter p ≤ 3 * (gapHalf p).card + p by
      rw [gapHalf,Nat.card_Ioc]
      omega)
  have hsum : ∑ n ∈ gapHalf p, 1/((2:ℝ)*p) ≤ ∑ n ∈ gapHalf p, 1/(n : ℝ) := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    have hd := nextAfter_double hp
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hp.trans hl))
      (by exact_mod_cast (show n ≤ 2*p by omega))
  rw [sum_const,nsmul_eq_mul] at hsum
  refine (gapCost_linear hp).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 6))
  field_simp
  linarith

/-- The bound on long gaps does not depend on the size of the selected set. -/
theorem largeGap_total {θ ε : ℝ} (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hs : reciprocalTail (primeMiss θ)) (he : 0 < ε) :
    ∃ M : ℕ, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ M < p ∧ largeGap θ p) →
      (∑ p ∈ S, gapCost p) < ε := by
  obtain ⟨M,hM⟩ := hs (ε/6) (by positivity)
  refine ⟨M,?_⟩
  intro S hS
  have h := hM (S.biUnion gapHalf) (by
    intro n hn
    obtain ⟨p,hp,hpn⟩ := mem_biUnion.mp hn
    obtain ⟨hpp,hpM,hpg⟩ := hS p hp
    exact ⟨hpM.trans (mem_Ioc.mp hpn).1,gapHalf_misses ht ht' hpp.pos hpg hpn⟩)
  rw [sum_biUnion (gapHalf_disjoint fun p hp => (hS p hp).1)] at h
  apply lt_of_le_of_lt (sum_le_sum (s := S) (fun p hp =>
    largeGap_charge ht (hS p hp).1.pos (hS p hp).2.2))
  rw [← mul_sum]
  linarith

theorem smallGap_bound {θ Y : ℝ} (ht : θ ≤ 1)
    {p : ℕ} (hY : 0 < Y) (hp : Y < (p : ℝ)) (h : ¬largeGap θ p) :
    gapCost p ≤ 4 * Y^(θ-1) := by
  have hp₀ := hY.trans hp
  refine (gapCost_linear (Nat.cast_pos.mp hp₀)).trans ?_
  calc
    ((nextAfter p : ℝ) - p)/p ≤ 4 * (p : ℝ)^θ / p :=
      div_le_div_of_nonneg_right (le_of_not_gt h) hp₀.le
    _ = 4 * (p : ℝ)^(θ-1) := by rw [Real.rpow_sub hp₀,Real.rpow_one,mul_div_assoc]
    _ ≤ 4 * Y^(θ-1) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
      exact Real.rpow_le_rpow_of_nonpos hY hp.le (sub_nonpos.mpr ht)

end
end Goldbach
