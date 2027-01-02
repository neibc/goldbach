module

public import Goldbach.PositiveMoments
public import Goldbach.JointStatements

/-!
# The exact price of preserving divisor moments

The rows can be any finite collection of pairs. No bound on the coefficient size or on the replacement weights is imposed.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

def tableMap (S K : Finset PairIndex) : (PairIndex → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun c x := jointValue K c x
  map_add' c d := by
    ext x
    simp only [jointValue,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by split <;> simp
  map_smul' a c := by
    ext x
    simp only [jointValue,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun k _ => by split <;> simp

theorem tableMap_apply (S K : Finset PairIndex) (c : PairIndex → ℝ) (x : S) :
    tableMap S K c x = jointValue K c x := rfl

theorem tableMap_sum (S K : Finset PairIndex) (c : PairIndex → ℝ) :
    ∑ x, tableMap S K c x = ∑ x ∈ S, jointValue K c x :=
  sum_coe_sort S (jointValue K c)

theorem joint_single {K : Finset PairIndex} {u : PairIndex} (hu : u ∈ K) (x : PairIndex) :
    jointValue K (Pi.single u 1) x = if u.1 ∣ x.1 ∧ u.2 ∣ x.2 then 1 else 0 := by
  unfold jointValue
  rw [sum_eq_single_of_mem u hu]
  · simp
  intro k _ h
  simp [h]

theorem tableMap_one (S : Finset PairIndex) {K : Finset PairIndex} (hK : (1,1) ∈ K) :
    tableMap S K (Pi.single (1,1) 1) = 1 := by
  ext x
  simp [tableMap_apply,joint_single hK]

theorem joint_swap (S K : Finset PairIndex) (c w : PairIndex → ℝ) :
    ∑ x ∈ S, w x * jointValue K c x = ∑ k ∈ K, divisorMoment S w k * c k := by
  simp only [jointValue,divisorMoment,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro x _
  split <;> simp


theorem joint_reweight {S K : Finset PairIndex} (hK : (1,1) ∈ K)
    {w : PairIndex → ℝ} {t : ℝ} (h : preservesMoments S K t w) (c : PairIndex → ℝ) :
    ∑ x ∈ S, w x * jointValue K c x = (∑ x ∈ S, jointValue K c x) - t*c (1,1) := by
  have hd (k : PairIndex) (hk : k ∈ K) :
      divisorMoment S w k * c k = divisorMoment S (fun _ => 1) k * c k -
        (if k = (1,1) then t*c (1,1) else 0) := by
    by_cases he : k = (1,1)
    · subst k
      have hw : ∑ x ∈ S, w x = (S.card:ℝ) - t := eq_sub_of_add_eq h.2.1
      simp [divisorMoment,hw,sub_mul]
    rw [h.2.2 k hk he,ite_eq_right he,sub_zero]
  have he := joint_swap S K c (fun _ => 1)
  simp only [one_mul] at he
  rw [joint_swap,sum_congr rfl hd,sum_sub_distrib,← he,sum_ite_eq',ite_eq_left hK]

theorem joint_cost_lower {S K : Finset PairIndex} (hK : (1,1) ∈ K)
    {w : PairIndex → ℝ} {t : ℝ} (h : preservesMoments S K t w) {c : PairIndex → ℝ}
    (hc : c (1,1) = 1) (hp : ∀ x ∈ S, 0 ≤ jointValue K c x) :
    t ≤ ∑ x ∈ S, jointValue K c x := by
  have hu : 0 ≤ ∑ x ∈ S, w x * jointValue K c x :=
    sum_nonneg fun x hx => mul_nonneg (h.1 x hx) (hp x hx)
  rwa [joint_reweight hK h,hc,mul_one,sub_nonneg] at hu

theorem moments_of_joint_reweight {S K : Finset PairIndex} (hK : (1,1) ∈ K)
    {w : PairIndex → ℝ} {t : ℝ} (hw : ∀ x ∈ S, 0 ≤ w x)
    (he : ∀ c, ∑ x ∈ S, w x * jointValue K c x =
        (∑ x ∈ S, jointValue K c x) - t*c (1,1)) :
    preservesMoments S K t w := by
  refine ⟨hw,?_,?_⟩
  · have h := he (Pi.single (1,1) 1)
    simp [joint_single hK] at h
    exact eq_sub_iff_add_eq.mp h
  intro k hk hne
  have h := he (Pi.single k 1)
  simpa [joint_single hk,Ne.symm hne,divisorMoment,mul_ite] using h


theorem joint_moments_verified : jointMomentsStatement := by
  classical
  intro S K hK t ht
  refine ⟨?_,fun ⟨w,hw⟩ _ hc hp => joint_cost_lower hK hw hc hp⟩
  intro h
  let B : (PairIndex → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1,1)
  have h₁ : ∃ c, tableMap S K c = 1 := ⟨_,tableMap_one S hK⟩
  have h₂ : ∀ c, B c = 1 → 0 ≤ tableMap S K c → t ≤ ∑ x, tableMap S K c x := by
    intro c hc hp
    rw [tableMap_sum]
    exact h c hc fun x hx => hp ⟨x,hx⟩
  obtain ⟨v,hv,e⟩ := (lower_iff_positive_moments (tableMap S K) B h₁ ht).mp h₂
  let w := fun x : PairIndex => if hx : x ∈ S then v ⟨x,hx⟩ else 0
  have hw (x : S) : w x = v x := by simp [w]
  refine ⟨w,moments_of_joint_reweight hK (fun x hx => (hv ⟨x,hx⟩).trans (hw ⟨x,hx⟩).ge) ?_⟩
  intro c
  have eq := e c
  rw [tableMap_sum] at eq
  rw [← sum_coe_sort S (fun x => w x * jointValue K c x)]
  apply Eq.trans _ eq
  exact sum_congr rfl fun x _ => by rw [hw,tableMap_apply]

end
end Goldbach
