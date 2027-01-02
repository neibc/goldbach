module

public import Goldbach.JointSeven
public import Goldbach.JointBounded

/-!
# The exact penalty curve at 1978

For every cap at least two, the optimum has two pieces. Both bounds follow from ordered moment identities. The hypotheses impose no signs on the array.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

def losses1978 (c : PairIndex → ℝ) : ℝ :=
  ∑ x ∈ compositeCells central1978, max (-jointValue sevenGrid c x) 0

def priced1978 (K : ℝ) (c : PairIndex → ℝ) : ℝ :=
  20 - ∑ x ∈ compositeCells central1978, penalty K (jointValue sevenGrid c x)

theorem priced1978_eq {K : ℝ} (hK : 2 ≤ K) {c : PairIndex → ℝ} (hc : c (1,1) = 1) :
    priced1978 K c = jointEstimate central1978 sevenGrid c - K * losses1978 c := by
  have aux (x : ℝ) : penalty K x = x + K * max (-x) 0 := by
    rw [penalty_abs (show 1 ≤ K by linarith)]
    rcases le_total 0 x with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      ring
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  simp only [priced1978,losses1978,aux,sum_add_distrib,← mul_sum]
  have he := seven_cost hc
  unfold cost1978 at he
  linarith only [he]

def maskLoss (c : PairIndex → ℝ) (x : PairIndex) : ℝ :=
  max (-jointValue visibleGrid c x) 0

def pairLoss (c : PairIndex → ℝ) (a b : ℕ) : ℝ := maskLoss c (a,b) + maskLoss c (b,a)

theorem seven_losses (c : PairIndex → ℝ) :
    losses1978 c = 6*maskLoss c (1,1) +
      6*pairLoss c 1 3 +
      2*pairLoss c 1 5 +
      2*pairLoss c 1 7 +
      3*pairLoss c 1 15 +
      1*pairLoss c 1 21 +
      2*pairLoss c 1 35 +
      9*pairLoss c 3 5 +
      5*pairLoss c 3 7 +
      1*pairLoss c 5 7 +
      1*pairLoss c 5 21 +
      1*pairLoss c 7 15 := by
  have hc : losses1978 c = (masks1978.map (maskLoss c)).sum := by
    rw [← sumMask1978]
    apply sum_congr rfl
    intro x hx
    rw [seven_value c (mem_filter.mp hx).1]
    rfl
  rw [hc]
  simp only [masks1978,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
    nsmul_eq_mul,pairLoss]
  norm_num
  ring


theorem seven_priced_lower {c : PairIndex → ℝ} (hc : c (1,1) = 1) :
    14 ≤ cost1978 c + 2 * losses1978 c ∧
    17 ≤ cost1978 c + 11 / 4 * losses1978 c := by
  have h (a b : ℕ) : 0 ≤ pairLoss c a b ∧ 0 ≤ pairTest c a b + pairLoss c a b := by
    refine ⟨add_nonneg (le_max_right _ _) (le_max_right _ _),?_⟩
    unfold pairTest pairLoss maskLoss
    linarith only [le_max_left (-jointValue visibleGrid c (a,b)) 0,
      le_max_left (-jointValue visibleGrid c (b,a)) 0]
  have h₀ : 0 ≤ maskLoss c (1,1) := le_max_right _ _
  have h3 : 2*cost1978 c = 28*c (1,1) +
      4*pairTest c 1 3 +
      12*pairTest c 1 15 +
      4*pairTest c 1 21 +
      4*pairTest c 1 35 +
      16*pairTest c 3 5 +
      12*pairTest c 3 7 +
      2*pairTest c 5 7 +
      4*pairTest c 5 21 := by
    rw [seven_moments]
    norm_num [pairTest,jointValue,visibleGrid,sum_product,sum_insert]
    ring
  have h4 : 4*cost1978 c = 68*c (1,1) +
      29*pairTest c 1 15 +
      11*pairTest c 1 21 +
      6*pairTest c 1 35 +
      29*pairTest c 3 5 +
      23*pairTest c 3 7 +
      11*pairTest c 5 21 +
      1*pairTest c 7 15 := by
    rw [seven_moments]
    norm_num [pairTest,jointValue,visibleGrid,sum_product,sum_insert]
    ring
  rw [seven_losses]
  constructor
  · linarith only [hc,h₀,h3,h 1 3,
      h 1 5,
      h 1 7,
      h 1 15,
      h 1 21,
      h 1 35,
      h 3 5,
      h 3 7,
      h 5 7,
      h 5 21,
      h 7 15]
  linarith only [hc,h₀,h4,h 1 3,
    h 1 5,
    h 1 7,
    h 1 15,
    h 1 21,
    h 1 35,
    h 3 5,
    h 3 7,
    h 5 7,
    h 5 21,
    h 7 15]

def priceFactor (a : ℕ) : ℝ :=
  if a = 1 then 1 else if a = 3 ∨ a = 7 then -1 else 0

def priceWitness (x : PairIndex) : ℝ := priceFactor x.1 * priceFactor x.2

theorem price_witness_cost : cost1978 priceWitness = 6 := by
  rw [seven_moments]
  norm_num [priceWitness,priceFactor]

set_option maxHeartbeats 2500000 in
theorem price_witness_losses : losses1978 priceWitness = 4 := by
  rw [seven_losses]
  norm_num [pairLoss,maskLoss,jointValue,visibleGrid,sum_product,sum_insert,priceWitness,
    priceFactor]


theorem priced1978_upper {K : ℝ} (hK : 2 ≤ K) {c : PairIndex → ℝ} (hc : c (1,1) = 1) :
    priced1978 K c ≤ max (14 - 4*K) 3 := by
  rw [priced1978_eq hK hc]
  obtain ⟨h₁,h₂⟩ := seven_priced_lower hc
  have hl : 0 ≤ losses1978 c := sum_nonneg fun _ _ => le_max_right _ _
  rcases le_total (11/4) K with hk|hk
  · apply le_max_of_le_right
    linarith only [h₂,seven_cost hc,mul_le_mul_of_nonneg_right hk hl]
  apply le_max_of_le_left
  rcases le_total (losses1978 c) 4 with h|h
  · linarith only [h₂,seven_cost hc,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hk)]
  linarith only [h₁,seven_cost hc,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hK)]

theorem priced1978_optimum (K : ℝ) (hK : 2 ≤ K) :
    (∃ c : PairIndex → ℝ, c (1,1) = 1 ∧ priced1978 K c = max (14 - 4*K) 3) ∧
    ∀ c : PairIndex → ℝ, c (1,1) = 1 → priced1978 K c ≤ max (14 - 4*K) 3 := by
  refine ⟨?_,fun _ hc => priced1978_upper hK hc⟩
  rcases le_total 3 (14 - 4*K) with hk|hk
  · have hc : priceWitness (1,1) = 1 := by norm_num [priceWitness,priceFactor]
    refine ⟨priceWitness,hc,?_⟩
    rw [priced1978_eq hK hc,price_witness_losses,max_eq_left hk]
    linarith only [seven_cost hc,price_witness_cost]
  have hc := seven_table_feasible
  have hl : losses1978 sevenTable = 0 := by
    exact sum_eq_zero fun x hx => max_eq_right (neg_nonpos.mpr (hc.2 x hx))
  refine ⟨sevenTable,hc.1,?_⟩
  rw [priced1978_eq hK hc.1,hl,mul_zero,max_eq_right hk]
  linarith only [seven_cost hc.1,seven_table_cost]

end
end Goldbach
