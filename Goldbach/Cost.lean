module

public import Goldbach.Mass

/-!
# Necessary support for bounded transfers
The approximation hypothesis is a little-o estimate along the even numbers.
-/

@[expose] public section

open Finset Filter Real Topology
open scoped Classical
namespace Goldbach
noncomputable section

def Matches (w : ℝ → ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    |corr w U U N - primeMass w N| ≤ ε * N

def totalCost (w : ℝ → ℝ) (U : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ N ∈ targets X, cost w U N

def supportUpTo (U : ℕ → ℝ) (X : ℕ) : Finset ℕ :=
  (Icc 1 (2 * X)).filter (fun p => U p ≠ 0)

theorem target_cap {w : ℝ → ℝ} {U : ℕ → ℝ} {B ε : ℝ} {X : ℕ}
    (hw : ∀ t, |w t| ≤ B) (hU : ∀ n, |U n| ≤ log n)
    (he : 0 < ε) (hm : ∀ N ∈ targets X, |corr w U U N - primeMass w N| ≤ ε * N) :
    ∑ N ∈ targets X, primeMass w N ≤
      totalCost w U X * (B * log (2 * X : ℝ) ^ 2) + 2 * ε * X ^ 2 := by
  calc
    _ ≤ ∑ N ∈ targets X, (cost w U N * (B * log (2 * X : ℝ) ^ 2) + ε * (2 * X)) := by
      apply sum_le_sum
      intro N hn
      have hg := (mem_Ioc.mp (mem_filter.mp hn).1).2
      have hu := corr_cost_bound hw hU hg
      have hv := (abs_le.mp (hm N hn)).1
      have hs := mul_le_mul_of_nonneg_left
        (show (N : ℝ) ≤ 2 * X by exact_mod_cast hg) he.le
      linarith [le_abs_self (corr w U U N)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, totalCost]
      apply add_le_add_right
      have h : ((targets X).card : ℝ) ≤ X := by exact_mod_cast card_targets X
      calc
        _ ≤ (X : ℝ) * (ε * (2 * X)) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

theorem primeLog_bound (n : ℕ) : |primeLog n| ≤ log n := by
  rw [abs_of_nonneg (primeLog_nonneg n)]
  by_cases hn : n.Prime
  · simp [primeLog, hn]
  · by_cases hz : n = 0
    · simp [hz, primeLog]
    simp only [primeLog, hn, ↓reduceIte]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))

theorem primes_match (w : ℝ → ℝ) : Matches w primeLog := by
  intro ε he
  filter_upwards with N _
  rw [primeMass, sub_self, abs_zero]
  positivity


/-- A constant independent of the approximating function. The onset may depend on it. -/
theorem cost_lower_bound {w : ℝ → ℝ} {r B : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hb : ∀ t, |w t| ≤ B)
    (hc : ContinuousAt w r) (hr : 0 < r) (hhalf : r < 1 / 2) (hp : 0 < w r) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : ℕ → ℝ, (∀ n, |U n| ≤ log n) → Matches w U →
      ∀ᶠ X : ℕ in atTop, c * X ^ 2 / log X ^ 2 ≤ totalCost w U X := by
  obtain ⟨δ, hd, hl⟩ := mass_lower_bound hw hc hr hhalf hp
  have hB := hp.trans_le ((le_abs_self _).trans (hb r))
  refine ⟨δ / (8 * B), by positivity, ?_⟩
  intro U hU hm
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hm (δ / 4) (by positivity))
  filter_upwards [hl,eventually_ge_atTop L,eventually_ge_atTop 2] with X hX hx h₂
  have hfull := target_cap (X := X) hb hU (show 0 < δ / 4 by positivity)
    (fun N hn => hL N (hx.trans (mem_Ioc.mp (mem_filter.mp hn).1).1.le) (mem_filter.mp hn).2)
  have hxr : 2 ≤ (X : ℝ) := by exact_mod_cast h₂
  have hlog := log_pos (show (1 : ℝ) < X by linarith)
  have ht : log (2 * X : ℝ) ^ 2 ≤ (2 * log X) ^ 2 := by
    apply pow_le_pow_left₀ (log_nonneg (by linarith)) _ 2
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_le_log (by norm_num) hxr]
  have hpos : 0 ≤ totalCost w U X := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hsc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hB.le) hpos
  apply (div_le_iff₀ (by positivity : 0 < log X ^ 2)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 8 * B)).mpr
  linarith


theorem totalCost_le_square (w : ℝ → ℝ) (U : ℕ → ℝ) (X : ℕ) :
    totalCost w U X ≤ ((supportUpTo U X).card : ℝ) ^ 2 := by
  have hd : (targets X : Set ℕ).PairwiseDisjoint (active w U) := by
    intro N _ M _ hne
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ hn hm
    exact hne ((mem_pairs.mp (mem_filter.mp hn).1).2.2.1.symm.trans
      (mem_pairs.mp (mem_filter.mp hm).1).2.2.1)
  have hs : (targets X).biUnion (active w U) ⊆ supportUpTo U X ×ˢ supportUpTo U X := by
    rintro ⟨p,q⟩ hp
    obtain ⟨N,hN,ha⟩ := mem_biUnion.mp hp
    have hn := (mem_Ioc.mp (mem_filter.mp hN).1).2
    obtain ⟨h₁,h₂,he,_⟩ := mem_pairs.mp (mem_filter.mp ha).1
    have hz := (mem_filter.mp ha).2
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁, by omega⟩, ?_⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂, by omega⟩, ?_⟩⟩
    · intro hu
      simp [summand,hu] at hz
    · intro hu
      simp [summand,hu] at hz
  have h := card_le_card hs
  rw [card_biUnion hd, card_product, ← sq] at h
  unfold totalCost cost
  exact_mod_cast h

theorem support_lower_bound {w : ℝ → ℝ} {r B : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hb : ∀ t, |w t| ≤ B)
    (hc : ContinuousAt w r) (hr : 0 < r) (hhalf : r < 1 / 2) (hp : 0 < w r) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : ℕ → ℝ, (∀ n, |U n| ≤ log n) → Matches w U →
      ∀ᶠ X : ℕ in atTop, c * X / log X ≤ (supportUpTo U X).card := by
  obtain ⟨c,hc',hl⟩ := cost_lower_bound hw hb hc hr hhalf hp
  refine ⟨√c, by positivity, ?_⟩
  intro U hu hm
  filter_upwards [hl U hu hm] with X hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, mul_pow, Real.sq_sqrt hc'.le]
  exact hx.trans (totalCost_le_square w U X)

end
end Goldbach
