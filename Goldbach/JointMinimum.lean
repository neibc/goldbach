module

public import Goldbach.JointDuality
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A minimum and a matching reweighting

Work in the space of row values and the constant coefficient. The space of all coefficient tables need not be finite dimensional.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

theorem joint_attains (S : Finset PairIndex) {K : Finset PairIndex} (hk : (1,1) ∈ K) :
    ∃ c : PairIndex → ℝ, c (1,1) = 1 ∧ 0 ≤ tableMap S K c ∧
      ∀ d : PairIndex → ℝ, d (1,1) = 1 → 0 ≤ tableMap S K d →
        (∑ x, tableMap S K c x) ≤ ∑ x, tableMap S K d x := by
  classical
  let T := tableMap S K
  let B : (PairIndex → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1,1)
  let U := LinearMap.range (T.prod B)
  let box := Set.Icc (0 : S → ℝ) (fun _ => (S.card:ℝ))
  let D := box ∩ (fun y : S → ℝ => (y,(1:ℝ))) ⁻¹' (U : Set ((S → ℝ) × ℝ))
  have cD : IsCompact D :=
    isCompact_Icc.inter_right (U.isClosed_of_finiteDimensional.preimage
      (continuous_id.prodMk continuous_const))
  have one_in : (1 : S → ℝ) ∈ D := by
    refine ⟨⟨zero_le_one,fun i => ?_⟩,?_⟩
    · change (1:ℝ) ≤ (S.card:ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.card_pos.mpr (show S.Nonempty from ⟨i.val,i.property⟩)).ne'
    · exact LinearMap.mem_range.mpr ⟨Pi.single (1,1) 1,
        Prod.ext (tableMap_one S hk) (by simp [T,B])⟩
  have cont : Continuous fun y : S → ℝ => ∑ x, y x :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  obtain ⟨y, hy, m⟩ := cD.exists_isMinOn ⟨_,one_in⟩ cont.continuousOn
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (show (y, (1:ℝ)) ∈ U from hy.2)
  have hcy : tableMap S K c = y := congrArg Prod.fst hc
  refine ⟨c,congrArg Prod.snd hc, hcy.symm ▸ hy.1.1,?_⟩
  intro d hd hd₀
  rw [hcy]
  by_cases h : (∑ x, tableMap S K d x) ≤ S.card
  · refine m (show tableMap S K d ∈ D from ⟨⟨hd₀,fun i => ?_⟩,?_⟩)
    · exact (single_le_sum (f := tableMap S K d) (fun j _ => hd₀ j) (mem_univ i)).trans h
    · exact LinearMap.mem_range.mpr ⟨d,Prod.ext rfl hd⟩
  have hm : (∑ x, y x) ≤ (S.card:ℝ) := by simpa using m one_in
  exact hm.trans (le_of_not_ge h)


theorem joint_minimum_verified : jointMinimumStatement := by
  intro S K hK
  obtain ⟨c,hc,hp,hm⟩ := joint_attains S hK
  have hn : ∀ x ∈ S, 0 ≤ jointValue K c x := fun x hx => hp ⟨x,hx⟩
  have ht : 0 ≤ ∑ x ∈ S, jointValue K c x := sum_nonneg hn
  have hlow : ∀ d : PairIndex → ℝ, d (1,1) = 1 → (∀ x ∈ S, 0 ≤ jointValue K d x) →
      (∑ x ∈ S, jointValue K c x) ≤ ∑ x ∈ S, jointValue K d x := by
    intro d hd hd₀
    rw [← tableMap_sum,← tableMap_sum]
    exact hm d hd fun i => hd₀ i i.property
  obtain ⟨w,hw⟩ := (joint_moments_verified S K hK _ ht).mp hlow
  exact ⟨c,w,hc,hn,hw⟩

end
end Goldbach
