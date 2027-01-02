module

public import Goldbach.PsiRecovery
public import Goldbach.CriticalBridges

/-!
# Equivalence of the two column criteria with the Riemann hypothesis

Both directions are proved in Lean. The truth of each equivalent assertion remains open here.
-/

@[expose] public section

open Filter Topology
namespace Goldbach
noncomputable section

theorem vonKoch_power_verified : vonKochPowerStatement := by
  constructor
  · exact fun hrh _ ha ha' => psi_error_of_RH hrh ha ha'
  intro h
  apply RH_of_psi_lower
  intro b hb hb'
  obtain ⟨K,hK,hu⟩ := h b hb hb'
  refine ⟨K+3,fun t ht => ?_⟩
  have hp := Real.one_le_rpow ht.le (show 0 ≤ b by linarith)
  by_cases ht' : 3 ≤ t
  · linarith [(abs_le.mp (hu t ht')).1]
  linarith [Chebyshev.psi_nonneg t,mul_nonneg hK (zero_le_one.trans hp)]

theorem sparseBound_of_RH (hrh : RiemannHypothesis) {C b : ℝ} (hC : 1 < C)
    (hb : 1/2 < b) (hb' : b < 1) : sparseBound C b := by
  apply (sparse_deficit_verified C b hC hb.le hb').mpr
  obtain ⟨K,hK,hu⟩ := psi_error_of_RH hrh hb hb'
  refine ⟨K*(C^b+1),by positivity,3,fun x hx => ?_⟩
  have hcx := hx.trans (le_mul_of_one_le_left (by linarith) hC.le)
  have hlow := (abs_le.mp (hu (C*x) hcx)).1
  rw [Real.mul_rpow (by linarith) (by linarith)] at hlow
  linarith only [hlow,(abs_le.mp (hu x hx)).2]

theorem sparse_iff_RH_verified : sparseIffRHStatement := by
  intro C hC
  exact ⟨sparse_RH_verified C hC,fun hrh _ hb hb' => sparseBound_of_RH hrh hC hb hb'⟩

theorem arithmetic_iff_RH_verified : arithmeticIffRHStatement :=
  arithmetic_equivalence_verified.trans (sparse_iff_RH_verified 2 (by norm_num))

theorem arithmeticTest_iff_RiemannHypothesis : arithmeticTest ↔ RiemannHypothesis :=
  arithmetic_iff_RH_verified

end
end Goldbach
