module

public import Goldbach.JointMinimum

/-!
# Exact cancellation on reflected prime and composite pairs

A primal table gives a lower bound. A positive reweighting removing the prime count rules out every strictly positive bound of this form.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

theorem joint_unit {K : Finset PairIndex} (hK : (1,1) ∈ K) (c : PairIndex → ℝ) :
    jointValue K c (1,1) = c (1,1) := by
  unfold jointValue
  rw [sum_eq_single_of_mem _ hK]
  · simp
  intro k _ hk
  exact ite_eq_right fun h => hk (Prod.ext (Nat.dvd_one.mp h.1) (Nat.dvd_one.mp h.2))

theorem joint_left_prime {K : Finset PairIndex} {p : ℕ} (hp : p.Prime)
    (hk : ∀ k ∈ K, k.1 < p) (c : PairIndex → ℝ) (n : ℕ) :
    jointValue K c (p,n) = jointValue K c (1,n) := by
  unfold jointValue
  apply sum_congr rfl
  intro k h
  simp only [Nat.dvd_prime hp, Nat.dvd_one, (hk k h).ne, or_false]

theorem joint_right_prime {K : Finset PairIndex} {p : ℕ} (hp : p.Prime)
    (hk : ∀ k ∈ K, k.2 < p) (c : PairIndex → ℝ) (n : ℕ) :
    jointValue K c (n,p) = jointValue K c (n,1) := by
  unfold jointValue
  apply sum_congr rfl
  intro k h
  simp only [Nat.dvd_prime hp, Nat.dvd_one, (hk k h).ne, or_false]

theorem joint_exact {S K : Finset PairIndex} (hK : (1,1) ∈ K)
    (hk : ∀ k ∈ K, ∀ x ∈ S, k.1 < x.1 ∧ k.2 < x.2)
    {c : PairIndex → ℝ} (hc : c (1,1) = 1) :
    jointEstimate S K c + (∑ x ∈ compositeCells S, jointValue K c x) =
      ((primeCells S).card:ℝ) := by
  unfold jointEstimate compositeCells primeCells
  rw [sum_filter, ← sum_add_distrib, ← sum_boole]
  apply sum_congr rfl
  rintro ⟨p,q⟩ h
  have h₁ : ∀ k ∈ K, k.1 < p := fun k a => (hk k a _ h).1
  have h₂ : ∀ k ∈ K, k.2 < q := fun k a => (hk k a _ h).2
  by_cases hp : p.Prime
  · by_cases hq : q.Prime
    · simp [hp,hq,joint_left_prime hp h₁,joint_right_prime hq h₂,joint_unit hK,hc]
    simp [hp,hq,joint_left_prime hp h₁]
  by_cases hq : q.Prime
  · simp [hp,hq,joint_right_prime hq h₂]
  simp [hp,hq]

theorem joint_reflection_verified : jointReflectionStatement := by
  intro N S K hK hs hk c hc hp
  have e := joint_exact hK (fun k h => (hk k h).2.2) hc
  refine ⟨e,fun h => ?_⟩
  have hpos : 0 < ((primeCells S).card:ℝ) :=
    e ▸ add_pos_of_pos_of_nonneg h (sum_nonneg hp)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (primeCells S).card by exact_mod_cast hpos)
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  exact ⟨x.1,x.2,h₁,h₂,(hs _ hx).1⟩


/-- A sharp obstruction on an individual reflection, including the case of zero prime count. -/
theorem joint_obstruction_iff {S K : Finset PairIndex} (hK : (1,1) ∈ K)
    (hk : ∀ k ∈ K, ∀ x ∈ S, k.1 < x.1 ∧ k.2 < x.2) :
    (∀ c : PairIndex → ℝ, c (1,1) = 1 → (∀ x ∈ compositeCells S, 0 ≤ jointValue K c x) →
        jointEstimate S K c ≤ 0) ↔
    ∃ w, preservesMoments (compositeCells S) K (primeCells S).card w := by
  rw [← joint_moments_verified (compositeCells S) K hK _ (Nat.cast_nonneg _)]
  constructor
  · intro h c hc hp
    rw [← joint_exact hK hk hc]
    exact add_le_of_nonpos_left (h _ hc hp)
  intro h c hc hp
  exact add_le_iff_nonpos_left.mp ((joint_exact hK hk hc).le.trans (h _ hc hp))

theorem joint_optimum {S K : Finset PairIndex} (hK : (1,1) ∈ K)
    (hk : ∀ k ∈ K, ∀ x ∈ S, k.1 < x.1 ∧ k.2 < x.2) :
    ∃ c w, c (1,1) = 1 ∧ (∀ x ∈ compositeCells S, 0 ≤ jointValue K c x) ∧
      preservesMoments (compositeCells S) K
        ((primeCells S).card - jointEstimate S K c) w ∧
      (∀ d, d (1,1) = 1 → (∀ x ∈ compositeCells S, 0 ≤ jointValue K d x) →
        jointEstimate S K d ≤ jointEstimate S K c) ∧
      (∀ t w', preservesMoments (compositeCells S) K t w' →
        t + jointEstimate S K c ≤ (primeCells S).card) := by
  obtain ⟨c,w,hc,hp,hw⟩ := joint_minimum_verified (compositeCells S) K hK
  have he := joint_exact hK hk hc
  refine ⟨c,w,hc,hp,?_,?_,?_⟩
  · rwa [← he,add_sub_cancel_left]
  · intro d hd hq
    linarith only [he,joint_exact hK hk hd,joint_cost_lower hK hw hd hq]
  intro t w' hw'
  linarith only [he,joint_cost_lower hK hw' hc hp]

end
end Goldbach
