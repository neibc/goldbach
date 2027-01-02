module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Linarith

/-!
# Positive representations for finite systems of tests

A constant test in the range allows the M. Riesz extension theorem to be applied without a closure assumption.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

variable {C ι : Type} [AddCommGroup C] [Module ℝ C] [Fintype ι]

theorem nonnegative_extension (T : C →ₗ[ℝ] (ι → ℝ)) (L : C →ₗ[ℝ] ℝ)
    (h₁ : ∃ c, T c = 1) (h : ∀ c, 0 ≤ T c → 0 ≤ L c) :
    ∃ G : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ c, G (T c) = L c) ∧ (∀ y, 0 ≤ y → 0 ≤ G y) := by
  obtain ⟨R,hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hr (x : T.range) : T (R x) = x := by
    have e : T.rangeRestrict (R x) = x := LinearMap.congr_fun hR x
    exact congrArg Subtype.val e
  obtain ⟨v,hv⟩ := h₁
  let s : PointedCone ℝ (ι → ℝ) :=
    { carrier := {y | 0 ≤ y}
      zero_mem' := by simp
      add_mem' := fun hx hy i => add_nonneg (hx i) (hy i)
      smul_mem' := fun a _ hx i => mul_nonneg a.property (hx i) }
  let f := LinearPMap.mk T.range (L.comp R)
  have h₀ : ∀ x : T.range, (x : ι → ℝ) ∈ s → 0 ≤ L (R x) := by
    intro x hx
    apply h
    rw [hr]
    exact hx
  have hd : ∀ y : ι → ℝ, ∃ x : T.range, (x : ι → ℝ) + y ∈ s := by
    intro y
    let b := ∑ i, |y i|
    refine ⟨T.rangeRestrict (b • v),?_⟩
    change 0 ≤ T (b • v) + y
    rw [map_smul,hv]
    intro i
    have hh : |y i| ≤ b := single_le_sum (f := fun j => |y j|)
      (fun j _ => abs_nonneg _) (mem_univ i)
    change 0 ≤ b*1+y i
    linarith only [hh,neg_le_abs (y i)]
  obtain ⟨G,hG,hG₀⟩ := riesz_extension s f h₀ hd
  refine ⟨G,?_,hG₀⟩
  intro c
  let x := T.rangeRestrict c
  have he : T (R x) = T c := hr x
  have e₁ := h (R x-c) (by rw [map_sub,he,sub_self])
  have e₂ := h (c-R x) (by rw [map_sub,he,sub_self])
  rw [map_sub] at e₁ e₂
  exact (hG x).trans (le_antisymm (sub_nonneg.mp e₂) (sub_nonneg.mp e₁))


theorem finite_positive_moments (T : C →ₗ[ℝ] (ι → ℝ)) (L : C →ₗ[ℝ] ℝ)
    (h₁ : ∃ c, T c = 1) (h : ∀ c, 0 ≤ T c → 0 ≤ L c) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ c, ∑ i, w i * T c i = L c := by
  classical
  obtain ⟨G,hG,hpos⟩ := nonnegative_extension T L h₁ h
  refine ⟨fun i => G (Pi.single i 1),?_,?_⟩
  · intro i
    apply hpos
    intro j
    simp only [Pi.single_apply,Pi.zero_apply]
    split <;> simp
  intro c
  have he : T c = ∑ i, T c i • Pi.single i (1:ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = G (∑ i, T c i • Pi.single i (1:ℝ)) := by
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    _ = L c := by rw [← he,hG]


theorem lower_iff_positive_moments (T : C →ₗ[ℝ] (ι → ℝ)) (B : C →ₗ[ℝ] ℝ)
    (h₁ : ∃ c, T c = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∀ c, B c = 1 → 0 ≤ T c → t ≤ ∑ i, T c i) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
        ∀ c, ∑ i, w i * T c i = (∑ i, T c i) - t * B c := by
  let L : C →ₗ[ℝ] ℝ := (∑ i : ι, (LinearMap.proj i).comp T) - t • B
  have e (c : C) : L c = (∑ i, T c i) - t * B c := by
    simp only [L,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,LinearMap.smul_apply,smul_eq_mul]
  constructor
  · intro h
    have hL : ∀ c, 0 ≤ T c → 0 ≤ L c := by
      intro c hc
      rw [e,sub_nonneg]
      rcases le_or_gt (B c) 0 with hb|hb
      · exact (mul_nonpos_of_nonneg_of_nonpos ht hb).trans (sum_nonneg fun i _ => hc i)
      have hn : B ((B c)⁻¹ • c) = 1 := by
        rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hb.ne']
      have hp : 0 ≤ T ((B c)⁻¹ • c) := by
        rw [map_smul]
        exact fun i => mul_nonneg (inv_nonneg.mpr hb.le) (hc i)
      have hu := h _ hn hp
      simp only [map_smul,Pi.smul_apply,smul_eq_mul] at hu
      rw [← mul_sum,← div_eq_inv_mul] at hu
      exact (le_div_iff₀ hb).mp hu
    obtain ⟨w,hw,he⟩ := finite_positive_moments T L h₁ hL
    exact ⟨w,hw,fun c => (he c).trans (e c)⟩
  rintro ⟨w,hw,he⟩ c hc hp
  have h : 0 ≤ ∑ i, w i * T c i := sum_nonneg fun i _ => mul_nonneg (hw i) (hp i)
  rwa [he,hc,mul_one,sub_nonneg] at h

end
end Goldbach
