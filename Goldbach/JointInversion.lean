module

public import Goldbach.JointHeight
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Controlling unbounded coefficients by row values

Apply ordinary Möbius inversion twice. A pointwise bound and a weighted bound give distinct information after cutting the table.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

def pairDivisors (x : PairIndex) : Finset PairIndex := x.1.divisors ×ˢ x.2.divisors

theorem invert_row_abs (f : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    |f n| ≤ ∑ d ∈ n.divisors, |∑ a ∈ d.divisors, f a| := by
  let g (i : ℕ) := ∑ a ∈ i.divisors, f a
  have he := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp
    (fun _ _ => rfl) n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => (ArithmeticFunction.moebius x : ℝ) * g y)] at he
  rw [← he]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro d _
  have h : |(ArithmeticFunction.moebius (n/d):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n/d))
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

theorem invert_pair_abs (c : PairIndex → ℝ) {x : PairIndex}
    (h₁ : 0 < x.1) (h₂ : 0 < x.2) :
    |c x| ≤ ∑ d ∈ pairDivisors x, |∑ u ∈ pairDivisors d, c u| := by
  simp only [pairDivisors,sum_product]
  refine le_trans (invert_row_abs (fun n => c (n,x.2)) h₁) ?_
  apply sum_le_sum
  intro d _
  refine le_trans (invert_row_abs (fun m => ∑ n ∈ d.divisors, c (n,m)) h₂) ?_
  apply sum_le_sum
  intro e _
  rw [sum_comm]

theorem joint_divisor_sum (K : Finset PairIndex) (c : PairIndex → ℝ) {x : PairIndex}
    (h₁ : 0 < x.1) (h₂ : 0 < x.2) :
    (∑ d ∈ pairDivisors x, if d ∈ K then c d else 0) = jointValue K c x := by
  rw [← sum_filter,jointValue,← sum_filter]
  congr 1
  ext d
  simp only [mem_filter,pairDivisors,mem_product,Nat.mem_divisors,ne_eq,h₁.ne',h₂.ne',not_false_eq_true,and_true]
  rw [and_comm]

theorem joint_invert_abs {K : Finset PairIndex} (c : PairIndex → ℝ) {x : PairIndex}
    (hx : x ∈ K) (h₁ : 0 < x.1) (h₂ : 0 < x.2) :
    |c x| ≤ ∑ d ∈ pairDivisors x, |jointValue K c d| := by
  have h := invert_pair_abs (fun d => if d ∈ K then c d else 0) h₁ h₂
  rw [ite_eq_left hx] at h
  refine h.trans_eq (sum_congr rfl fun d hd => ?_)
  have hh := mem_product.mp hd
  rw [joint_divisor_sum K c (Nat.pos_of_mem_divisors hh.1) (Nat.pos_of_mem_divisors hh.2)]


def belowHeight (K : Finset PairIndex) (c : PairIndex → ℝ) (B : ℝ) (x : PairIndex) : Prop :=
  ∀ d ∈ pairDivisors x, |jointValue K c d| ≤ B

open Classical in
def cutJoint (K : Finset PairIndex) (c : PairIndex → ℝ) (B : ℝ) (x : PairIndex) : ℝ :=
  if belowHeight K c B x then c x else 0

theorem cut_joint_le {K : Finset PairIndex} (c : PairIndex → ℝ) {x : PairIndex}
    (hx : x ∈ K) (h₁ : 0 < x.1) (h₂ : 0 < x.2) {B : ℝ} (hb : 0 ≤ B) :
    |cutJoint K c B x| ≤ (pairDivisors x).card * B := by
  unfold cutJoint
  split
  next h =>
    refine (joint_invert_abs c hx h₁ h₂).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h
  next => rw [abs_zero]; positivity

theorem cut_joint_eq (K : Finset PairIndex) (c : PairIndex → ℝ) {x : PairIndex} {B : ℝ}
    (h : ∀ d ∈ K, d.1 ∣ x.1 → d.2 ∣ x.2 → |jointValue K c d| ≤ B)
    (hd : ∀ d ∈ K, pairDivisors d ⊆ K) :
    jointValue K (cutJoint K c B) x = jointValue K c x := by
  apply sum_congr rfl
  intro u hu
  split
  next hv =>
    apply ite_eq_left
    intro d h₀
    obtain ⟨ha,hb⟩ := mem_product.mp h₀
    exact h d (hd u hu h₀) ((Nat.mem_divisors.mp ha).1.trans hv.1)
      ((Nat.mem_divisors.mp hb).1.trans hv.2)
  rfl

theorem cut_joint_norm (K : Finset PairIndex) (c : PairIndex → ℝ) (B : ℝ)
    (w : PairIndex → ℝ) (C : ℝ) (hw : ∀ x ∈ K, 0 ≤ w x)
    (hd : ∀ x ∈ K, 0 < x.1 ∧ 0 < x.2 ∧ pairDivisors x ⊆ K)
    (hl : ∀ d ∈ K, (∑ x ∈ K with d ∈ pairDivisors x, w x) ≤ C*w d) :
    ∑ x ∈ K, w x * |cutJoint K c B x| ≤ C * ∑ d ∈ K, w d * |jointValue K c d| := by
  calc
    _ ≤ ∑ x ∈ K, ∑ d ∈ K, if d ∈ pairDivisors x then w x * |jointValue K c d| else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨ha,hb,hc⟩ := hd x hx
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hc,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hw x hx)
      unfold cutJoint
      split
      · exact joint_invert_abs c hx ha hb
      rw [abs_zero]
      exact sum_nonneg fun _ _ => abs_nonneg _
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro d hd
      rw [← sum_filter,← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl d hd) (abs_nonneg _)

end
end Goldbach
