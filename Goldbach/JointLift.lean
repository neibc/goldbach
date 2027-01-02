module

public import Goldbach.JointReflection

/-!
# Completing a divisor pattern on the actual support

A completion has the same test value as its core. Lower bounds on completion counts and a bound on overlap imply a weighted norm bound without any coefficient restriction.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

def completesTable (K : Finset PairIndex) (u x : PairIndex) : Prop :=
  ∃ h k : ℕ, x = (u.1*h,u.2*k) ∧
    ∀ d ∈ K, d.1.Coprime h ∧ d.2.Coprime k

theorem joint_complete {K : Finset PairIndex} {u x : PairIndex} (h : completesTable K u x)
    (c : PairIndex → ℝ) : jointValue K c x = jointValue K c u := by
  obtain ⟨r,s,rfl,hr⟩ := h
  apply sum_congr rfl
  intro d hd
  obtain ⟨h₁,h₂⟩ := hr d hd
  have ha : d.1 ∣ u.1*r ↔ d.1 ∣ u.1 :=
    ⟨h₁.dvd_of_dvd_mul_right,fun hh => dvd_mul_of_dvd_left hh r⟩
  have hb : d.2 ∣ u.2*s ↔ d.2 ∣ u.2 :=
    ⟨h₂.dvd_of_dvd_mul_right,fun hh => dvd_mul_of_dvd_left hh s⟩
  simp only [ha,hb]

theorem joint_lift_nonneg {K S : Finset PairIndex} {c : PairIndex → ℝ}
    (hp : ∀ x ∈ S, 0 ≤ jointValue K c x) {u : PairIndex}
    (h : ∃ x ∈ S, completesTable K u x) : 0 ≤ jointValue K c u := by
  obtain ⟨x,hx,he⟩ := h
  rw [← joint_complete he]
  exact hp x hx

/-- Multiplicities can absorb extra choices of a prime on a side with core one. -/
theorem joint_lift_bound {K S D : Finset PairIndex} {c : PairIndex → ℝ}
    (hp : ∀ x ∈ S, 0 ≤ jointValue K c x)
    (m : PairIndex → PairIndex → ℝ) (w : PairIndex → ℝ) (R : ℝ)
    (hm : ∀ u ∈ D, ∀ x ∈ S, 0 ≤ m u x)
    (hl : ∀ u ∈ D, 0 < w u ∧ w u ≤ ∑ x ∈ S, m u x)
    (hr : ∀ x ∈ S, ∑ u ∈ D, m u x ≤ R)
    (he : ∀ u ∈ D, ∀ x ∈ S, 0 < m u x → completesTable K u x) :
    (∀ u ∈ D, 0 ≤ jointValue K c u) ∧
    ∑ u ∈ D, w u * jointValue K c u ≤ R * ∑ x ∈ S, jointValue K c x := by
  have hn (u : PairIndex) (hu : u ∈ D) : 0 ≤ jointValue K c u := by
    have hi : ∃ x ∈ S, 0 < m u x := by
      by_contra! h
      exact ((hl u hu).1.trans_le (hl u hu).2).not_ge (sum_nonpos h)
    obtain ⟨x,hx,h⟩ := hi
    exact joint_lift_nonneg hp ⟨x,hx,he u hu x hx h⟩
  refine ⟨hn,?_⟩
  calc
    _ ≤ ∑ u ∈ D, ∑ x ∈ S, m u x * jointValue K c x := by
      apply sum_le_sum
      intro u hu
      refine (mul_le_mul_of_nonneg_right (hl u hu).2 (hn u hu)).trans_eq ?_
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rcases (hm u hu x hx).eq_or_lt with h | h
      · rw [← h,zero_mul,zero_mul]
      rw [joint_complete (he u hu x hx h)]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun x hx => by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hr x hx) (hp x hx)

end
end Goldbach
