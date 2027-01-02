module

public import Goldbach.JointLift
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Choosing one truncation height for both sides

A simultaneous weighted tail bound and the cost of dropping any row containing a bad index. These estimates apply to either the actual or the auxiliary measure.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

theorem dyadic_charge {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    (∑ j ∈ range n, if (2:ℝ)^j < y then (2:ℝ)^j else 0) ≤ 2*y := by
  have he (i : ℕ) : ∑ j ∈ range i, (2:ℝ)^j = 2^i-1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,ih,pow_succ]
      ring
  induction n with
  | zero => simp [hy]
  | succ n ih =>
    rw [sum_range_succ]
    split
    next h =>
      have hu : (∑ j ∈ range n, if (2:ℝ)^j < y then (2:ℝ)^j else 0) ≤
          ∑ j ∈ range n, (2:ℝ)^j := by
        apply sum_le_sum
        intro j _
        split
        · exact le_rfl
        positivity
      rw [he n] at hu
      linarith only [hu,h]
    next => rwa [add_zero]

theorem joint_height {ι : Type} (D : Finset ι) (w P : ι → ℝ)
    (hw : ∀ u ∈ D, 0 ≤ w u) (hp : ∀ u ∈ D, 0 ≤ P u) (n : ℕ) (hn : 0 < n) :
    ∃ j < n, (n:ℝ) * (2^j * ∑ u ∈ D with (2:ℝ)^j < P u, w u) ≤
      2 * ∑ u ∈ D, w u * P u := by
  let g := fun j : ℕ => (2:ℝ)^j * ∑ u ∈ D with (2:ℝ)^j < P u, w u
  have hu : (∑ j ∈ range n, g j) ≤ 2 * ∑ u ∈ D, w u * P u := by
    simp only [g,sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro u hu
    refine le_trans ?_ (show w u * (2 * P u) ≤ 2 * (w u * P u) by exact le_of_eq (by ring))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (dyadic_charge (hp u hu) n) (hw u hu))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    split <;> simp [mul_comm]
  obtain ⟨j,hj,h⟩ := exists_min_image (range n) g ⟨0,mem_range.mpr hn⟩
  refine ⟨j,mem_range.mp hj,le_trans ?_ hu⟩
  simpa only [sum_const,card_range,nsmul_eq_mul,g] using
    (sum_le_sum (f := fun _ => g j) h)


/-- Charge a discarded row to any bad subpattern that it contains. -/
theorem joint_exception_cost {ι κ : Type} (D : Finset ι) (S : Finset κ)
    (hits : ι → κ → Prop) [∀ u x, Decidable (hits u x)]
    (w : ι → ℝ) (m loss : κ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ x ∈ S, 0 ≤ m x)
    (hw : ∀ u ∈ D, ∑ x ∈ S with hits u x, m x ≤ w u)
    (hl : ∀ x ∈ S, 0 < loss x → (loss x ≤ C*m x ∧ ∃ u ∈ D, hits u x)) :
    ∑ x ∈ S, loss x ≤ C * ∑ u ∈ D, w u := by
  have hsum : ∑ u ∈ D, ∑ x ∈ S with hits u x, m x ≤ ∑ u ∈ D, w u := sum_le_sum hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hC)
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x hx
  have hp (u : ι) (_ : u ∈ D) : (0:ℝ) ≤ (if hits u x then m x else 0) := by
    split
    · exact hm x hx
    exact le_rfl
  rcases le_or_gt (loss x) 0 with h|h
  · exact h.trans (mul_nonneg hC (sum_nonneg hp))
  obtain ⟨h₁,u,hu,he⟩ := hl x hx h
  have h₂ := single_le_sum hp hu
  rw [ite_eq_left he] at h₂
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hC)

end
end Goldbach
