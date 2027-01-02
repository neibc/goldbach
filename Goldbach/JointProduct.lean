module

public import Goldbach.JointSeven

/-!
# The best single product gives zero at 1978

The factors need no separate sign assumption. Three one-prime and three two-prime masks paired with the empty mask give the necessary constraints on each side.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

/-- A normalized product, allowing two different factors. -/
def sevenProduct (c : PairIndex → ℝ) : Prop :=
  ∀ k ∈ sevenGrid, c k = c (k.1,1) * c (1,k.2)

def tripleBounds (a b c : ℝ) : Prop :=
  a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ a+b ≤ 1 ∧ a+c ≤ 1 ∧ b+c ≤ 1

set_option maxHeartbeats 1500000 in
theorem seven_factors {c : PairIndex → ℝ} (h : feasible1978 c) :
    tripleBounds (-c (3,1)) (-c (5,1)) (-c (7,1)) ∧
    tripleBounds (-c (1,3)) (-c (1,5)) (-c (1,7)) := by
  obtain ⟨hc,hp⟩ := seven_feasible.mp h
  have hv (a : ℕ) (ha : (a,1) ∈ masks1978 ∧ (1,a) ∈ masks1978) :
      0 ≤ jointValue visibleGrid c (a,1) ∧ 0 ≤ jointValue visibleGrid c (1,a) :=
    ⟨hp _ ha.1,hp _ ha.2⟩
  have hh := And.intro (hv 3 (by decide)) (And.intro (hv 5 (by decide))
    (And.intro (hv 7 (by decide)) (And.intro (hv 15 (by decide))
      (And.intro (hv 21 (by decide)) (hv 35 (by decide))))))
  norm_num [jointValue,visibleGrid,sum_product,sum_insert,hc] at hh
  simp only [tripleBounds]
  repeat' apply And.intro
  all_goals linarith only [hh]

theorem triple_support_major {a b c x y z t : ℝ}
    (ha : a ≤ 1) (hb : a+b ≤ 1) (hc : a+c ≤ 1) (hl : 1 ≤ 2*a)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hx : x ≤ t) (hs : x+y+z ≤ 2*t) :
    a*x+b*y+c*z ≤ t := by
  linarith only [mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mpr hb) hy,
    mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mpr hc) hz,
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha)]

theorem triple_support {a b c x y z t : ℝ} (h : tripleBounds a b c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : x ≤ t) (h₂ : y ≤ t) (h₃ : z ≤ t) (hs : x+y+z ≤ 2*t) :
    a*x+b*y+c*z ≤ t := by
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := h
  by_cases h : 1 ≤ 2*a
  · exact triple_support_major ha hab hac h hy hz h₁ hs
  by_cases h' : 1 ≤ 2*b
  · rw [add_comm (a*x)]
    exact triple_support_major hb (by rwa [add_comm]) hbc h' hx hz h₂
      (by rwa [add_comm y])
  by_cases h'' : 1 ≤ 2*c
  · rw [add_comm _ (c*z),← add_assoc]
    exact triple_support_major hc (by rwa [add_comm]) (by rwa [add_comm]) h'' hx hy h₃
      (by rw [add_assoc,add_comm z]; exact hs)
  linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) hx,
    mul_le_mul_of_nonneg_right (le_of_not_ge h') hy,
    mul_le_mul_of_nonneg_right (le_of_not_ge h'') hz, hs]


theorem triple_bilinear {a b c d e f : ℝ} (h : tripleBounds a b c) (k : tripleBounds d e f) :
    20 ≤ 72 - 26*(a+d) - 19*(b+e) - 13*(c+f) +
      10*(a*e+b*d) + 6*(a*f+c*d) + 3*(b*f+c*e) := by
  obtain ⟨hd,he,hf,hde,hdf,hef⟩ := k
  have hr : a*(26-10*e-6*f) + b*(19-10*d-3*f) + c*(13-6*d-3*e) ≤
      52-26*d-19*e-13*f := by
    apply triple_support h <;> linarith only [hd,he,hf,hde,hdf,hef]
  linarith only [hr]

theorem seven_product_lower {c : PairIndex → ℝ} (h : feasible1978 c) (k : sevenProduct c) :
    20 ≤ cost1978 c := by
  obtain ⟨h₁,h₂⟩ := seven_factors h
  rw [seven_moments,h.1,k (3,5) (by decide),k (5,3) (by decide),
    k (3,7) (by decide),k (7,3) (by decide),k (5,7) (by decide),k (7,5) (by decide)]
  linarith only [triple_bilinear h₁ h₂]

def cutThree (n : ℕ) : ℝ := if n = 1 then 1 else if n = 3 then -1 else 0
def productThree (k : PairIndex) : ℝ := cutThree k.1 * cutThree k.2

set_option maxHeartbeats 2400000 in
theorem product_three_witness :
    feasible1978 productThree ∧ sevenProduct productThree ∧ cost1978 productThree = 20 := by
  refine ⟨?_,?_,?_⟩
  · rw [seven_feasible]
    norm_num [masks1978,List.mem_replicate,productThree,cutThree,jointValue,visibleGrid,
      sum_product,sum_insert,or_imp,forall_and]
  · intro k _
    simp [productThree,cutThree]
  rw [seven_moments]
  norm_num [productThree,cutThree]

theorem seven_product_optimum :
    (∃ c, feasible1978 c ∧ sevenProduct c ∧ jointEstimate central1978 sevenGrid c = 0) ∧
    ∀ c, feasible1978 c → sevenProduct c → jointEstimate central1978 sevenGrid c ≤ 0 := by
  obtain ⟨hh,hp,hc⟩ := product_three_witness
  exact ⟨⟨productThree,hh,hp,by linarith only [seven_cost hh.1,hc]⟩,
    fun _ h k => by linarith only [seven_cost h.1,seven_product_lower h k]⟩

/-- Only the joint test gives a strictly positive estimate in this example. -/
theorem seven_strict_gain :
    (∃ c, feasible1978 c ∧ jointEstimate central1978 sevenGrid c = 3) ∧
    ∀ c, feasible1978 c → sevenProduct c → jointEstimate central1978 sevenGrid c ≤ 0 :=
  ⟨seven_joint_optimum.1,seven_product_optimum.2⟩

end
end Goldbach
