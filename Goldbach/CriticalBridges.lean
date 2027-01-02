module

public import Goldbach.CriticalStatements
public import Goldbach.BitLength
public import Goldbach.ChebyshevLower

/-!
# Proofs of the critical column statements

The final two implications have unproved growth hypotheses.
The count law and the comparisons between growth tests are unconditional.
-/

@[expose] public section

open Finset Filter Real Topology
open scoped Classical
namespace Goldbach
noncomputable section

theorem emptyColumnsAt_eq (X C Y : ℝ) :
    emptyColumnsAt X C Y = zeroColumns X (C*X) (X/Y) := by
  ext d
  simp only [emptyColumnsAt,zeroColumns,mem_filter,silent,mem_shellRows]
  constructor
  · rintro ⟨hm,ho,hs,hn⟩
    exact ⟨hm,ho,hs,fun n h hd => hn ⟨n,h.1,h.2.1,h.2.2.1,h.2.2.2,hd⟩⟩
  · rintro ⟨hm,ho,hs,hn⟩
    refine ⟨hm,ho,hs,?_⟩
    rintro ⟨n,h₁,h₂,h₃,h₄,hd⟩
    exact hn n ⟨h₁,h₂,h₃,h₄⟩ hd

theorem critical_law_verified : criticalLawStatement := by
  intro C ε hc he
  obtain ⟨Y₀,h⟩ := (critical_count hc he).exists_forall_of_atTop
  refine ⟨Y₀,fun Y hy X hx hl => ?_⟩
  dsimp only
  rw [emptyColumnsAt_eq]
  exact h Y hy X hx hl

theorem uniform_law_verified : uniformLawStatement := by
  intro C ε hc he
  obtain ⟨Y₀,h⟩ := (uniform_count hc he).exists_forall_of_atTop
  refine ⟨Y₀,fun Y hy X hx => ?_⟩
  dsimp only
  rw [emptyColumnsAt_eq]
  exact h Y hy X hx

theorem sparseBound_eq {C : ℝ} (hC : 1 < C) (b : ℝ) :
    sparseBound C b ↔ smallOn C (squareGrid (log 2/(C-1))) b := by
  have he (n : ℕ) :
      exp ((C-1)*(log 2/(C-1)*(n:ℝ)^2)) = 2^(n^2) := by
    have h := dyadic_grid_eq hC (n^2)
    rw [Nat.cast_pow] at h
    exact h
  simp only [sparseBound,smallOn,eventually_atTop,logCritical,squareGrid,he,emptyColumnsAt_eq]

theorem sparse_deficit_verified : sparseDeficitStatement := by
  intro C b hC hb hb'
  have hh := div_pos (log_pos (by norm_num : (1:ℝ) < 2)) (sub_pos.mpr hC)
  rw [sparseBound_eq hC,square_lattice_iff hC hh hb hb']
  simp only [intervalDeficit,powerCost,eventually_atTop]

theorem sparse_RH_verified : sparseRHStatement := by
  intro C hC hs
  have hh := div_pos (log_pos (by norm_num : (1:ℝ) < 2)) (sub_pos.mpr hC)
  exact RH_of_smallOn hC (ys := squareGrid (log 2/(C-1))) fun b hb hb' =>
    ⟨square_coverage hh hb.le,(sparseBound_eq hC b).mp (hs b hb hb')⟩

theorem integer_column_count (n : ℕ) :
    let m := n^2
    let X := (m+1)^(m^2) / m^(m^2)
    let Z := (Icc 1 (X/m)).filter fun d : ℕ =>
      Odd d ∧ Squarefree d ∧
      ¬∃ t ∈ Ioc X (2*X), Odd t ∧ Squarefree t ∧ d ∣ t
    Z.card = edgeCount n := by
  let m := n^2
  let X := integerEdge m
  change ((Icc 1 (X/m)).filter fun d : ℕ =>
    Odd d ∧ Squarefree d ∧
    ¬∃ t ∈ Ioc X (2*X), Odd t ∧ Squarefree t ∧ d ∣ t).card =
      (zeroColumns X (2*(X:ℝ)) ((X:ℝ)/(n:ℝ)^2)).card
  rw [← emptyColumnsAt_eq,emptyColumnsAt,← Nat.cast_pow,
    Nat.floor_div_natCast,Nat.floor_natCast]
  apply congrArg Finset.card
  ext d
  have he (t : ℕ) : (t:ℝ) ≤ 2*X ↔ t ≤ 2*X := by norm_cast
  simp only [m,mem_filter,mem_Ioc,Nat.cast_lt,he,and_assoc]


theorem arithmetic_bitGrowth : arithmeticTest ↔ bitGrowth edgeCount := by
  have he (n : ℕ) := integer_column_count n
  dsimp only at he
  simp only [arithmeticTest,he,bitGrowth]

theorem arithmetic_equivalence_verified : arithmeticEquivalenceStatement := by
  rw [arithmeticEquivalenceStatement,arithmetic_bitGrowth,bitGrowth_iff]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  apply forall_congr'
  intro hb'
  rw [edge_iff hb.le hb',sparse_deficit_verified 2 b (by norm_num) hb.le hb']
  simp only [intervalDeficit,powerCost,eventually_atTop]

theorem arithmetic_RH_verified : arithmeticRHStatement := by
  intro h
  exact sparse_RH_verified 2 (by norm_num) (arithmetic_equivalence_verified.mp h)

end
end Goldbach
