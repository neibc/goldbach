module

public import Goldbach.JointProduct

/-!
# An exact trade-off at 1978

The unrestricted optimum exploits the freedom to take negative values on mixed rows. Require a floor on the entire central support while keeping nonnegativity on composite pairs.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

def mixed1978 (t : ℝ) (c : PairIndex → ℝ) : Prop :=
  feasible1978 c ∧ ∀ x ∈ central1978, -t ≤ jointValue sevenGrid c x

theorem central_trial_all : central1978 = (trialRows (fun _ => true)).toFinset := by
  ext x
  simp [mem_trialRows]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem extra_masks :
    let rows := (trialRows (fun _ => true)).map smallMask
    (1,105) ∈ rows ∧ (105,1) ∈ rows ∧
    rows.all (fun x => decide (x = (1,105) ∨ x = (105,1) ∨ x ∈ masks1978)) = true := by
  decide +kernel

theorem mixed_criterion {t : ℝ} (ht : 0 ≤ t) {c : PairIndex → ℝ} (h : feasible1978 c) :
    mixed1978 t c ↔ -t ≤ jointValue visibleGrid c (1,105) ∧
      -t ≤ jointValue visibleGrid c (105,1) := by
  have hc := extra_masks
  have h₀ (x : PairIndex) : x ∈ trialRows (fun _ => true) ↔ x ∈ central1978 := by
    rw [← List.mem_toFinset,← central_trial_all]
  constructor
  · intro hx
    have he (a : PairIndex) (ha : a ∈ (trialRows (fun _ => true)).map smallMask) :
        -t ≤ jointValue visibleGrid c a := by
      obtain ⟨x,hx',rfl⟩ := List.mem_map.mp ha
      have h' := (h₀ x).mp hx'
      rw [← seven_value c h']
      exact hx.2 _ h'
    exact ⟨he _ hc.1,he _ hc.2.1⟩
  intro hh
  refine ⟨h,fun x hx => ?_⟩
  rw [seven_value c hx]
  have he := List.all_eq_true.mp hc.2.2 (smallMask x)
    (List.mem_map.mpr ⟨x,(h₀ x).mpr hx,rfl⟩)
  rcases of_decide_eq_true he with he|he|he
  · rw [he]
    exact hh.1
  · rw [he]
    exact hh.2
  exact (neg_nonpos.mpr ht).trans ((seven_feasible.mp h).2 _ he)

set_option maxHeartbeats 1600000 in
theorem mixed_dual (c : PairIndex → ℝ) :
    cost1978 c = 20*c (1,1) + 6*pairTest c 1 15 + pairTest c 1 21 + 3*pairTest c 1 105 +
      7*pairTest c 3 5 + 6*pairTest c 3 7 + 3*pairTest c 5 21 := by
  rw [seven_moments]
  norm_num [pairTest,jointValue,visibleGrid,sum_product,sum_insert]
  ring


theorem mixed_upper {t : ℝ} (ht : 0 ≤ t) {c : PairIndex → ℝ} (h : mixed1978 t c) :
    jointEstimate central1978 sevenGrid c ≤ min 3 (6*t) := by
  refine le_min (seven_joint_optimum.2 c h.1) ?_
  obtain ⟨hc,hp⟩ := seven_feasible.mp h.1
  obtain ⟨hl,hr⟩ := (mixed_criterion ht h.1).mp h
  have hz : -t + -t ≤ pairTest c 1 105 := add_le_add hl hr
  have h₀ (a b : ℕ) (hs : (a,b) ∈ masks1978 ∧ (b,a) ∈ masks1978) : 0 ≤ pairTest c a b :=
    add_nonneg (hp _ hs.1) (hp _ hs.2)
  have hd := mixed_dual c
  rw [hc] at hd
  linarith only [seven_cost hc,hd,hz,h₀ 1 15 (by decide),h₀ 1 21 (by decide),
    h₀ 3 5 (by decide),h₀ 3 7 (by decide),h₀ 5 21 (by decide)]

def blend1978 (r : ℝ) (k : PairIndex) : ℝ :=
  r * sevenTable k + (1-r) * productThree k

theorem blend_value (r : ℝ) (K : Finset PairIndex) (x : PairIndex) :
    jointValue K (blend1978 r) x =
      r * jointValue K sevenTable x + (1-r) * jointValue K productThree x := by
  simp only [jointValue,blend1978,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  split <;> simp

theorem blend_cost (r : ℝ) : cost1978 (blend1978 r) = r*17 + (1-r)*20 := by
  rw [← seven_table_cost,← product_three_witness.2.2]
  simp only [cost1978,blend_value,mul_sum,sum_add_distrib]

theorem blend_feasible {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hrt : r ≤ 2*t) : mixed1978 t (blend1978 r) := by
  have hc : feasible1978 (blend1978 r) := by
    constructor
    · rw [blend1978,seven_table_feasible.1,product_three_witness.1.1]
      ring
    intro x hx
    rw [blend_value]
    exact add_nonneg (mul_nonneg hr (seven_table_feasible.2 _ hx))
      (mul_nonneg (sub_nonneg.mpr hr₁) (product_three_witness.1.2 _ hx))
  apply (mixed_criterion ht hc).mpr
  rw [blend_value,blend_value]
  norm_num [jointValue,visibleGrid,sum_product,sum_insert,sevenTable,productThree,cutThree]
  linarith only [hrt]

theorem mixed_optimum (t : ℝ) (ht : 0 ≤ t) :
    (∃ c, mixed1978 t c ∧ jointEstimate central1978 sevenGrid c = min 3 (6*t)) ∧
    ∀ c, mixed1978 t c → jointEstimate central1978 sevenGrid c ≤ min 3 (6*t) := by
  let r := min 1 (2*t)
  have hr : 0 ≤ r := le_min zero_le_one (by linarith)
  have hc := blend_feasible ht hr (min_le_left _ _) (min_le_right _ _)
  refine ⟨⟨_,hc,?_⟩,fun _ h => mixed_upper ht h⟩
  have he := seven_cost hc.1.1
  rw [blend_cost] at he
  have hm : 3*r = min 3 (6*t) := by
    unfold r
    rcases le_total 1 (2*t) with h|h
    · rw [min_eq_left h,min_eq_left (by linarith : 3 ≤ 6*t),mul_one]
    rw [min_eq_right h,min_eq_right (by linarith : 6*t ≤ 3)]
    ring
  linarith only [hm,he]

end
end Goldbach
