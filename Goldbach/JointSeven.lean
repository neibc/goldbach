module

public import Goldbach.JointInterval
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Arbitrary real tables at level seven

All 49 positions are allowed. Remove even indices only after checking the actual row support. The dual certificate is an identity of linear forms.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

def sevenGrid : Finset PairIndex := (Icc 1 7) ×ˢ (Icc 1 7)
def visibleGrid : Finset PairIndex := ({1,3,5,7} : Finset ℕ) ×ˢ ({1,3,5,7} : Finset ℕ)

def feasible1978 (c : PairIndex → ℝ) : Prop :=
  c (1,1) = 1 ∧ (∀ x ∈ compositeCells central1978, 0 ≤ jointValue sevenGrid c x)

def cost1978 (c : PairIndex → ℝ) : ℝ :=
  ∑ x ∈ compositeCells central1978, jointValue sevenGrid c x

theorem seven_cost {c : PairIndex → ℝ} (hc : c (1,1) = 1) :
    jointEstimate central1978 sevenGrid c + cost1978 c = 20 := by
  have hk : ∀ k ∈ sevenGrid, ∀ x ∈ central1978, k.1 < x.1 ∧ k.2 < x.2 := by
    rintro ⟨a,b⟩ h ⟨x,y⟩ hx
    simp only [sevenGrid,mem_product,mem_Icc] at h
    obtain ⟨e,h₁,h₂,_⟩ := (mem_central1978 _).mp hx
    simp only at e h₁ h₂ ⊢
    omega
  have he := joint_exact (S := central1978) (K := sevenGrid)
    (by simp [sevenGrid]) hk hc
  rw [primeCount1978] at he
  exact he.trans (by norm_num)

theorem seven_visible {a d : ℕ} (ha : Odd a) (hd : d ∈ Icc 1 7) (h : d ∣ a) :
    d ∈ ({1,3,5,7} : Finset ℕ) := by
  have he : d%2=1 := Nat.odd_iff.mp (ha.of_dvd_nat h)
  simp only [mem_Icc] at hd
  simp only [mem_insert,mem_singleton]
  omega

theorem seven_value (c : PairIndex → ℝ) {x : PairIndex} (hx : x ∈ central1978) :
    jointValue sevenGrid c x = jointValue visibleGrid c (smallMask x) := by
  obtain ⟨_,_,_,h₁,h₂,_⟩ := (mem_central1978 x).mp hx
  have hs : visibleGrid ⊆ sevenGrid := by
    simp only [visibleGrid,sevenGrid,Finset.subset_iff,mem_product,mem_insert,mem_singleton,
      mem_Icc]
    intro a ha
    omega
  unfold jointValue
  have hg (d : ℕ) (h : d ∈ Icc 1 7) : d ∣ 5040 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact Nat.dvd_factorial hl hu
  trans ∑ k ∈ visibleGrid, if k.1 ∣ x.1 ∧ k.2 ∣ x.2 then c k else 0
  · exact (sum_subset hs fun k hk hn => ite_eq_right fun h => hn
      (mem_product.mpr ⟨seven_visible h₁ (mem_product.mp hk).1 h.1,
        seven_visible h₂ (mem_product.mp hk).2 h.2⟩)).symm
  apply sum_congr rfl
  intro k hk
  have hw := mem_product.mp (hs hk)
  simp only [smallMask,Nat.dvd_gcd_iff,hg _ hw.1,hg _ hw.2,and_true]


theorem seven_feasible {c : PairIndex → ℝ} :
    feasible1978 c ↔ c (1,1) = 1 ∧ ∀ x ∈ masks1978, 0 ≤ jointValue visibleGrid c x := by
  rw [← testMask1978 (fun x => 0 ≤ jointValue visibleGrid c x)]
  refine and_congr_right fun _ => forall_congr' fun x => forall_congr' fun hx => ?_
  rw [seven_value c (mem_filter.mp hx).1]

theorem seven_compressed (c : PairIndex → ℝ) :
    cost1978 c = (masks1978.map (jointValue visibleGrid c)).sum := by
  rw [← sumMask1978]
  exact sum_congr rfl fun _ hx => seven_value c (mem_filter.mp hx).1

set_option maxHeartbeats 2000000 in
theorem seven_moments (c : PairIndex → ℝ) :
    cost1978 c = 72*c (1,1) + 26*(c (1,3) + c (3,1)) + 19*(c (1,5) + c (5,1)) +
      13*(c (1,7) + c (7,1)) + 10*(c (3,5) + c (5,3)) + 6*(c (3,7) + c (7,3)) +
      3*(c (5,7) + c (7,5)) := by
  rw [seven_compressed]
  simp only [masks1978,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
    nsmul_eq_mul]
  norm_num [jointValue,visibleGrid,sum_product,sum_insert]
  ring


def pairTest (c : PairIndex → ℝ) (a b : ℕ) : ℝ :=
  jointValue visibleGrid c (a,b) + jointValue visibleGrid c (b,a)

set_option maxHeartbeats 1500000 in
theorem seven_dual_identity (c : PairIndex → ℝ) :
    2*cost1978 c = 34*c (1,1) + 15*pairTest c 1 15 + 5*pairTest c 1 21 +
      3*pairTest c 1 35 + 14*pairTest c 3 5 + 12*pairTest c 3 7 + 6*pairTest c 5 21 := by
  rw [seven_moments]
  norm_num [pairTest,jointValue,visibleGrid,sum_product,sum_insert]
  ring

theorem seven_lower {c : PairIndex → ℝ} (h : feasible1978 c) : 17 ≤ cost1978 c := by
  obtain ⟨hc,hp⟩ := seven_feasible.mp h
  have he := seven_dual_identity c
  rw [hc] at he
  have h₀ (a b : ℕ) (hs : (a,b) ∈ masks1978 ∧ (b,a) ∈ masks1978) : 0 ≤ pairTest c a b :=
    add_nonneg (hp _ hs.1) (hp _ hs.2)
  linarith only [he,h₀ 1 15 (by decide),h₀ 1 21 (by decide),h₀ 1 35 (by decide),
    h₀ 3 5 (by decide),h₀ 3 7 (by decide),h₀ 5 21 (by decide)]

def sevenTable (k : PairIndex) : ℝ :=
  if k = (1,1) then 1 else
    if k.1 = 1 ∨ k.2 = 1 then -(1/2) else
    if k = (5,7) ∨ k = (7,5) then 1/2 else 0

set_option maxHeartbeats 2400000 in
theorem seven_table_feasible : feasible1978 sevenTable := by
  rw [seven_feasible]
  norm_num [masks1978,List.mem_replicate,sevenTable,jointValue,visibleGrid,
    sum_product,sum_insert,or_imp,forall_and]

theorem seven_table_cost : cost1978 sevenTable = 17 := by
  rw [seven_moments]
  norm_num [sevenTable]

theorem seven_joint_optimum :
    (∃ c, feasible1978 c ∧ jointEstimate central1978 sevenGrid c = 3) ∧
    ∀ c, feasible1978 c → jointEstimate central1978 sevenGrid c ≤ 3 := by
  constructor
  · exact ⟨sevenTable,seven_table_feasible,by
      linarith only [seven_cost seven_table_feasible.1, seven_table_cost]⟩
  intro c hc
  linarith only [seven_cost hc.1,seven_lower hc]

end
end Goldbach
