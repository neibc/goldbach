module

public import Goldbach.BoxMoments
public import Goldbach.JointMinimum
public import Mathlib.Tactic.Ring

/-!
# Capping the replacement weights

Negative values of the table are allowed with a price. For a finite cap B the price of a negative value is B minus one times its magnitude.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

def penalty (B x : ℝ) : ℝ := boxCost (1-B) 1 x

theorem penalty_nonneg {B : ℝ} (hB : 1 ≤ B) (x : ℝ) : 0 ≤ penalty B x := by
  simpa only [penalty,zero_mul] using box_le (1-B) 1 0 x (sub_nonpos.mpr hB) zero_le_one

theorem abs_le_penalty {B : ℝ} (hB : 2 ≤ B) (x : ℝ) : |x| ≤ penalty B x := by
  apply abs_le.mpr
  have h := box_le (1-B) 1 (-1) x (by linarith) (by linarith)
  have h' := box_le (1-B) 1 1 x (by linarith) le_rfl
  unfold penalty
  constructor <;> linarith

theorem penalty_abs {B x : ℝ} (hB : 1 ≤ B) :
    penalty B x = max x 0 + (B-1) * max (-x) 0 := by
  unfold penalty boxCost
  rcases le_total 0 x with h|h
  · rw [max_eq_right (mul_le_mul_of_nonneg_right (by linarith : 1-B ≤ 1) h),
      max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring
  rw [max_eq_left (mul_le_mul_of_nonpos_right (by linarith : 1-B ≤ 1) h),
    max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  ring

/-- Duality for any finite set of rows with a bounded change at every row. -/
theorem penalty_dual {C ι : Type} [AddCommGroup C] [Module ℝ C] [Fintype ι]
    (T : C →ₗ[ℝ] (ι → ℝ)) (b : C →ₗ[ℝ] ℝ) {t B : ℝ} (ht : 0 ≤ t) (hB : 1 ≤ B) :
    (∀ c, b c = 1 → t ≤ ∑ i, penalty B (T c i)) ↔
    ∃ v : ι → ℝ, (∀ i, 1-B ≤ v i ∧ v i ≤ 1) ∧
      ∀ c, ∑ i, v i * T c i = t * b c := by
  have eq := box_moments T (t • b) (show 1-B ≤ 1 by linarith)
  simp only [LinearMap.smul_apply,smul_eq_mul] at eq
  rw [← eq]
  constructor
  · intro h c
    change t * b c ≤ ∑ i, penalty B (T c i)
    rcases le_or_gt (b c) 0 with hb | hb
    · exact (mul_nonpos_of_nonneg_of_nonpos ht hb).trans
        (sum_nonneg fun _ _ => penalty_nonneg hB _)
    have hu := h ((b c)⁻¹ • c) (by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hb.ne'])
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,penalty,box_hom _ _ (inv_pos.mpr hb)] at hu
    rw [← mul_sum,← div_eq_inv_mul] at hu
    exact (le_div_iff₀ hb).mp hu
  intro h c hc
  simpa only [hc,mul_one,penalty] using h c


def penalizedCost (S K : Finset PairIndex) (B : ℝ) (c : PairIndex → ℝ) : ℝ :=
  ∑ x ∈ S, penalty B (jointValue K c x)

theorem bounded_moments {S K : Finset PairIndex} (hk : (1,1) ∈ K)
    {B t : ℝ} (ht : 0 ≤ t) (hB : 1 ≤ B) :
    (∀ c, c (1,1) = 1 → t ≤ penalizedCost S K B c) ↔
    ∃ w, preservesMoments S K t w ∧ (∀ x ∈ S, w x ≤ B) := by
  classical
  constructor
  · intro h
    let b : (PairIndex → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1,1)
    have hu : ∀ c, b c = 1 → t ≤ ∑ i, penalty B (tableMap S K c i) := by
      intro c hc
      exact (h c hc).trans_eq (sum_coe_sort S (fun x => penalty B (jointValue K c x))).symm
    obtain ⟨v,hv,he⟩ := (penalty_dual (tableMap S K) b ht hB).mp hu
    let w (x : PairIndex) := if hx : x ∈ S then 1 - v ⟨x,hx⟩ else 0
    have hw (x : S) : w x = 1 - v x := by simp [w]
    refine ⟨w,moments_of_joint_reweight hk ?_ ?_,?_⟩
    · intro x hx
      rw [show w x = 1 - v ⟨x,hx⟩ from hw ⟨x,hx⟩]
      exact sub_nonneg.mpr (hv _).2
    · intro c
      rw [← sum_coe_sort,← tableMap_sum,← (show ∑ i, v i * tableMap S K c i =
          t * c (1,1) from he c),← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rw [hw,tableMap_apply,sub_mul,one_mul]
    intro x hx
    rw [show w x = 1 - v ⟨x,hx⟩ from hw ⟨x,hx⟩]
    exact sub_le_comm.mp (hv _).1
  rintro ⟨w,hm,hw⟩ c hc
  have e := joint_reweight hk hm c
  rw [hc,mul_one] at e
  have ht' : t = ∑ x ∈ S, (1-w x)*jointValue K c x := by
    simp only [sub_mul,one_mul,sum_sub_distrib,e]
    ring
  rw [ht']
  exact sum_le_sum fun x hx => box_le _ _ _ _ (sub_le_sub_left (hw x hx) 1)
    (sub_le_self _ (hm.1 x hx))


theorem bounded_attains (S : Finset PairIndex) {K : Finset PairIndex} (hk : (1,1) ∈ K)
    {B : ℝ} (hB : 2 ≤ B) :
    ∃ c : PairIndex → ℝ, c (1,1) = 1 ∧
      ∀ d : PairIndex → ℝ, d (1,1) = 1 → penalizedCost S K B c ≤ penalizedCost S K B d := by
  classical
  let T := tableMap S K
  let b : (PairIndex → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1,1)
  let U := LinearMap.range (T.prod b)
  let D := Set.Icc (fun _ : S => -(S.card:ℝ)) (fun _ => (S.card:ℝ)) ∩
    (fun y : S → ℝ => (y,(1:ℝ))) ⁻¹' (U : Set ((S → ℝ) × ℝ))
  have cD : IsCompact D :=
    isCompact_Icc.inter_right (U.isClosed_of_finiteDimensional.preimage
      (continuous_id.prodMk continuous_const))
  have one_in : (1 : S → ℝ) ∈ D := by
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans zero_le_one
    · change (1:ℝ) ≤ (S.card:ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (Finset.card_pos.mpr (show S.Nonempty from ⟨i.val,i.property⟩)).ne'
    · exact LinearMap.mem_range.mpr ⟨Pi.single (1,1) 1,
        Prod.ext (tableMap_one S hk) (by simp [T,b])⟩
  let F := fun y : S → ℝ => ∑ i, penalty B (y i)
  have hF (c : PairIndex → ℝ) : F (T c) = penalizedCost S K B c :=
    sum_coe_sort S (fun x => penalty B (jointValue K c x))
  have cont : Continuous F := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_const.mul (continuous_apply i)).max
      (continuous_const.mul (continuous_apply i))
  obtain ⟨y, hy, m⟩ := cD.exists_isMinOn ⟨_,one_in⟩ cont.continuousOn
  obtain ⟨c,hc⟩ := LinearMap.mem_range.mp (show (y, (1:ℝ)) ∈ U from hy.2)
  have hcy : T c = y := congrArg Prod.fst hc
  refine ⟨c,congrArg Prod.snd hc,fun d hd => ?_⟩
  rw [← hF,← hF,hcy]
  by_cases h : F (T d) ≤ S.card
  · have hi (i : S) : |T d i| ≤ S.card := by
      apply (abs_le_penalty hB _).trans
      exact (single_le_sum (f := fun j : S => penalty B (T d j))
        (fun _ _ => penalty_nonneg (by linarith) _) (mem_univ i)).trans h
    exact m (show T d ∈ D from ⟨⟨fun i => (abs_le.mp (hi i)).1,
      fun i => (abs_le.mp (hi i)).2⟩,LinearMap.mem_range.mpr ⟨d,Prod.ext rfl hd⟩⟩)
  have hm : F y ≤ (S.card:ℝ) := by
    have hh : penalty B 1 = 1 := by simp [penalty,boxCost,max_eq_right (by linarith : 1-B ≤ 1)]
    simpa [F,hh] using m one_in
  exact hm.trans (le_of_not_ge h)

theorem bounded_minimum (S : Finset PairIndex) {K : Finset PairIndex} (hk : (1,1) ∈ K)
    {B : ℝ} (hB : 2 ≤ B) :
    ∃ c w : PairIndex → ℝ, c (1,1) = 1 ∧ preservesMoments S K (penalizedCost S K B c) w ∧
      ∀ x ∈ S, w x ≤ B := by
  obtain ⟨c,hc,h⟩ := bounded_attains S hk hB
  have hB' : 1 ≤ B := by linarith
  have hp : 0 ≤ penalizedCost S K B c := sum_nonneg fun _ _ => penalty_nonneg hB' _
  obtain ⟨w,hw,h₁⟩ := (bounded_moments hk hp hB').mp h
  exact ⟨c,w,hc,hw,h₁⟩

end
end Goldbach
