module

public import Goldbach.PrimePairs

/-!
# The cost of blocking pairs of primes

The logarithmic price of the upper side of each pair eventually
exceeds that of the lower side. The lower intervals form a single
interval when their endpoints are joined.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem lowerBand_log {A r t : ℝ} (ha : 0 < A) (hr : 1 < r) (ht : 0 < t) (i : ℕ) :
    (∑ p ∈ lowerBand A r t i, log (p : ℝ)) =
      Chebyshev.theta (A/r^(i+1)*t) - Chebyshev.theta (A/r^(i+2)*t) := by
  have hr₀ := zero_lt_one.trans hr
  exact primeSlice_log (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left ha.le (by positivity) (pow_le_pow_right₀ hr.le (by omega))) ht.le)

theorem upperBand_log {A r t : ℝ} (ha : 0 < A) (hr : 1 < r) (ht : 0 < t) (i : ℕ) :
    (∑ p ∈ upperBand A r t i, log (p : ℝ)) =
      Chebyshev.theta (A*r^(i+1)*t) - Chebyshev.theta (A*r^i*t) := by
  exact primeSlice_log (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le (by omega)) ha.le) ht.le)

theorem theta_band_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => (Chebyshev.theta (a*t) - Chebyshev.theta (b*t))/t)
      atTop (𝓝 (a-b)) := by
  have h := Chebyshev.tendsto_theta_div_atTop
  simpa only [sub_div,one_mul] using (scale_ratio_limit ha h).sub (scale_ratio_limit hb h)

theorem band_width_lt {A r : ℝ} (ha : 0 < A) (hr : 1 < r) (i : ℕ) :
    A/r^(i+1) - A/r^(i+2) < A*r^(i+1) - A*r^i := by
  have hr₀ := zero_lt_one.trans hr
  have h : 0 < A*(r-1) := mul_pos ha (sub_pos.mpr hr)
  calc
    _ = A*(r-1)/r^(i+2) := by rw [show i+2 = (i+1)+1 by omega,pow_succ r (i+1)]; field_simp
    _ < A*(r-1) := div_lt_self h (one_lt_pow₀ hr (by omega))
    _ ≤ A*(r-1)*r^i := le_mul_of_one_le_right h.le (one_le_pow₀ hr.le)
    _ = _ := by rw [pow_succ]; ring

theorem band_log_compare {A r : ℝ} (ha : 0 < A) (hr : 1 < r) (i : ℕ) :
    ∀ᶠ t : ℝ in atTop, (∑ p ∈ lowerBand A r t i, log (p : ℝ)) ≤
      ∑ p ∈ upperBand A r t i, log (p : ℝ) := by
  have hr₀ := zero_lt_one.trans hr
  have h₁ := theta_band_limit (show 0 < A/r^(i+1) by positivity)
    (show 0 < A/r^(i+2) by positivity)
  have h₂ := theta_band_limit (show 0 < A*r^(i+1) by positivity)
    (show 0 < A*r^i by positivity)
  obtain ⟨a,hl,hu⟩ := exists_between (band_width_lt ha hr i)
  filter_upwards [eventually_gt_atTop 0, h₁.eventually (gt_mem_nhds hl),
    h₂.eventually (lt_mem_nhds hu)] with t ht h₃ h₄
  rw [lowerBand_log ha hr ht,upperBand_log ha hr ht]
  exact ((div_lt_div_iff_of_pos_right ht).mp (lt_trans h₃ h₄)).le

theorem chosen_log {A r : ℝ} (ha : 0 < A) (hr : 1 < r) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ J : Finset ℕ,
      Chebyshev.theta (A/r*t) - Chebyshev.theta (A/r^(k+1)*t) ≤
      ∑ p ∈ chosenPrimes A r t k J, log (p : ℝ) := by
  have hh : ∀ᶠ t : ℝ in atTop, ∀ i ∈ range k,
      (∑ p ∈ lowerBand A r t i, log (p : ℝ)) ≤
      ∑ p ∈ upperBand A r t i, log (p : ℝ) :=
    (Finset.eventually_all _).mpr fun i _ => band_log_compare ha hr i
  filter_upwards [hh,eventually_gt_atTop 0] with t h ht
  intro J
  have hd : (↑(range k) : Set ℕ).PairwiseDisjoint (chosenBand A r t J) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact chosenBand_disjoint ha hr ht J h'
    exact (chosenBand_disjoint ha hr ht J h').symm
  rw [chosenPrimes,Finset.sum_biUnion hd]
  let f := fun i : ℕ => Chebyshev.theta (A/r^(i+1)*t)
  have he : Chebyshev.theta (A/r*t) - Chebyshev.theta (A/r^(k+1)*t) =
      ∑ i ∈ range k, (f i - f (i+1)) := by
    rw [Finset.sum_range_sub']
    simp [f]
  rw [he]
  apply Finset.sum_le_sum
  intro i hi
  change Chebyshev.theta (A/r^(i+1)*t) - Chebyshev.theta (A/r^(i+2)*t) ≤ _
  rw [← lowerBand_log ha hr ht]
  unfold chosenBand
  split
  · exact le_rfl
  exact h i hi

theorem pair_parameters {A ε : ℝ} (ha : 1 < A) (he : 0 < ε) :
    ∃ r : ℝ, 1 < r ∧ r < A ∧ ∃ k : ℕ, A-ε < A/r - A/r^(k+1) := by
  have h₀ := zero_lt_one.trans ha
  obtain ⟨r,hr,h'⟩ := exists_between (lt_min ha
    (show 1 < 1+ε/2/A by linarith [show 0 < ε/2/A by positivity]))
  obtain ⟨hrA,hbound⟩ := lt_min_iff.mp h'
  have hr₀ := zero_lt_one.trans hr
  have hsmall : (r-1)*A < ε/2 := (lt_div_iff₀ h₀).mp (by linarith)
  have hleft : A-ε/2 < A/r := by
    rw [lt_div_iff₀ hr₀]
    nlinarith
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_gt_atTop (A/(ε/2)))).exists
  refine ⟨r,hr,hrA,k,?_⟩
  have hrk := (show A/(ε/2) < r^k from hk).trans_le (pow_le_pow_right₀ hr.le (Nat.le_succ k))
  have hright : A/r^(k+1) < ε/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < r^(k+1)),mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε/2)).mp hrk
  linarith

theorem pair_weight {A r ε : ℝ} {k : ℕ} (ha : 0 < A) (hr : 1 < r)
    (hk : A-ε < A/r - A/r^(k+1)) :
    ∀ᶠ t : ℝ in atTop, ∀ J : Finset ℕ, (A-ε)*t ≤
      ∑ p ∈ chosenPrimes A r t k J, log (p : ℝ) := by
  have hr₀ := zero_lt_one.trans hr
  have hl := theta_band_limit (show 0 < A/r by positivity)
    (show 0 < A/r^(k+1) by positivity)
  filter_upwards [hl.eventually (lt_mem_nhds hk),eventually_gt_atTop 0,chosen_log ha hr k]
    with t hp ht hc
  exact fun J => ((lt_div_iff₀ ht).mp hp).le.trans (hc J)

end
end Goldbach
