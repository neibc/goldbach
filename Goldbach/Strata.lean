module

public import Goldbach.Persistence
public import Goldbach.BandMass

/-!
# Disjoint bands of small primes

At fixed accuracy and a fixed number of bands, the onset in X is
allowed to depend on both parameters.
-/

@[expose] public section

open Finset Filter Real
open scoped Classical
namespace Goldbach
noncomputable section

def primeWindow (X α : ℝ) (l : ℕ) : Finset ℕ :=
  primeBand X (α / (l : ℝ)) ((1/2 : ℝ) / l)

def drops (Z : Finset ℕ) (c : ℕ → ℝ) (D : ℕ) : Finset ℕ :=
  Z.filter fun p => divisorSum c D p < 1/2

def pWeight (c : ℕ → ℝ) (D p : ℕ) : ℝ := |divisorSum c D p| / p

def under (X u : ℝ) : Finset ℕ :=
  (smallFree X).filter fun p => p.Prime ∧ (p : ℝ) ≤ X ^ u

theorem pWeight_nonneg (c : ℕ → ℝ) (D p : ℕ) : 0 ≤ pWeight c D p :=
  div_nonneg (abs_nonneg _) (by positivity)

theorem primeWindow_large {α η : ℝ} (ha : 0 < α) (hη : 0 < η)
    (l : ℕ) (hl : 0 < l) :
    ∀ᶠ X : ℝ in atTop, primeBlock X α l (primeWindow X α l) ∧
      (∀ p ∈ primeWindow X α l, (1 : ℝ) / p ≤ η) := by
  have ht := tendsto_rpow_atTop (show 0 < α / (l : ℝ) by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (1 / η))] with X hx h₂ hε
  constructor
  · intro p hp
    obtain ⟨pr,lo,up⟩ := (mem_primeBand hx).mp hp
    have hg : 2 < p := by exact_mod_cast h₂.trans_lt lo
    exact ⟨pr, pr.odd_of_ne_two (by omega), lo, up⟩
  · intro p hp
    obtain ⟨pr,lo,_⟩ := (mem_primeBand hx).mp hp
    have hp' : 0 < (p : ℝ) := by exact_mod_cast pr.pos
    rw [div_le_iff₀ hp', mul_comm]
    exact (div_le_iff₀ hη).mp (hε.trans lo.le)

/-- If the reciprocal mass of drops is small, weighted persistence follows. -/
theorem weight_of_few_drops (Z : Finset ℕ) (c : ℕ → ℝ) (D : ℕ) {δ : ℝ}
    (hZ : δ ≤ ∑ p ∈ Z, (1 : ℝ) / p)
    (hdrop : (∑ p ∈ drops Z c D, (1 : ℝ) / p) < δ / 2) :
    δ / 4 ≤ ∑ p ∈ Z, pWeight c D p := by
  have hh : (∑ p ∈ Z, (1 : ℝ) / p) ≤
      (∑ p ∈ drops Z c D, (1 : ℝ) / p) + 2 * ∑ p ∈ Z, pWeight c D p := by
    rw [drops, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro p _
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (pWeight_nonneg _ _ _))
    · rename_i h
      rw [zero_add, pWeight, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by linarith [le_abs_self (divisorSum c D p)]) (by positivity)
  linarith


/-- Choose an arbitrarily narrow band below a given positive exponent.
Only infinitude of the primes is needed for this choice. -/
theorem prime_index {u : ℝ} (hu : 0 < u) :
    ∃ l : ℕ, (l + 1).Prime ∧ (1/2 : ℝ) / l ≤ u := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/2 : ℝ) / u)
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n+1)
  have h : 2 ≤ p := hp.two_le
  refine ⟨p-1, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)], ?_⟩
  have hl : (n : ℝ) ≤ ↑(p - 1) := by exact_mod_cast (show n ≤ p - 1 by omega)
  have hu' := (div_le_iff₀ hu).mp (hn.le.trans hl)
  have hp' : 0 < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  rw [div_le_iff₀ hp', mul_comm]
  exact hu'

theorem add_window {X α u : ℝ} {l : ℕ} (c : ℕ → ℝ) (D : ℕ)
    (hx : 1 < X) (hb : α < 1/2) (hl : 0 < l) (hu : (1/2 : ℝ) / l ≤ u)
    (hz : primeBlock X α l (primeWindow X α l)) :
    (∑ p ∈ under X (α / (l : ℝ)), pWeight c D p) +
        (∑ p ∈ primeWindow X α l, pWeight c D p) ≤
      ∑ p ∈ under X u, pWeight c D p := by
  have hd : Disjoint (under X (α / (l : ℝ))) (primeWindow X α l) := by
    refine disjoint_left.mpr fun p h₁ h₂ => ?_
    exact (not_lt.mpr (mem_filter.mp h₁).2.2) (hz p h₂).2.2.1
  rw [← sum_union hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pWeight_nonneg _ _ _)
  intro p hp
  apply mem_filter.mpr
  rcases mem_union.mp hp with h | h
  · obtain ⟨hf, hp', he⟩ := mem_filter.mp h
    exact ⟨hf, hp', he.trans (rpow_le_rpow_of_exponent_le hx.le
      ((div_le_div_of_nonneg_right hb.le (Nat.cast_nonneg _)).trans hu))⟩
  · have hsing := block_sub hz (singleton_subset_iff.mpr h)
    have hm := block_prod_small hx hl hsing (by rw [card_singleton]; omega)
    exact ⟨by simpa only [prod_singleton] using hm, (hz p h).1,
      (hz p h).2.2.2.trans (rpow_le_rpow_of_exponent_le hx.le hu)⟩

/-- A uniform positive lower bound for each fixed prime-indexed band.
The error threshold and the onset may both depend on the index. -/
def WindowBound (α ρ : ℝ) : Prop :=
  ∀ l : ℕ, (l + 1).Prime → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (D : ℕ) (c : ℕ → ℝ), (D : ℝ) ≤ X ^ α → 1/2 ≤ divisorSum c D 1 →
    smallError X c D < ε → ρ ≤ ∑ p ∈ primeWindow X α l, pWeight c D p

/-- Add as many disjoint bands as prescribed before sending X to infinity. -/
theorem accumulate_windows {α ρ : ℝ} (ha : 0 < α) (hb : α < 1/2)
    (hwin : WindowBound α ρ) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (c : ℕ → ℝ),
      (D : ℝ) ≤ X ^ α → 1/2 ≤ divisorSum c D 1 → smallError X c D < ε →
        (n : ℝ) * ρ ≤ ∑ p ∈ under X u, pWeight c D p := by
  induction n generalizing u with
  | zero =>
    refine ⟨1, one_pos, Eventually.of_forall ?_⟩
    intro X D c _ _ _
    rw [Nat.cast_zero, zero_mul]
    exact sum_nonneg fun _ _ => pWeight_nonneg _ _ _
  | succ n ih =>
    obtain ⟨l,hp,hlu⟩ := prime_index hu
    have hp' := hp.two_le
    have hl : 0 < l := by omega
    obtain ⟨ε,hε,hsmall⟩ := ih (show 0 < α / (l : ℝ) by positivity)
    obtain ⟨η,hη,hbig⟩ := hwin l hp
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ), primeWindow_large ha one_pos l hl,
      hsmall, hbig] with X hx hz hs hb'
    intro D c hD hbase herr
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add (hs D c hD hbase (lt_min_iff.mp herr).1)
      (hb' D c hD hbase (lt_min_iff.mp herr).2)).trans (add_window c D hx hb hl hlu hz.1)

end
end Goldbach
