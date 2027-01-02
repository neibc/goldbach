module

public import Goldbach.PositiveMoments

/-!
# Exact bounded moment representations

A finite test space admits a signed representation with coefficients in an interval precisely when every test satisfies the support function inequality. The parameter space can be infinite dimensional.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

variable {C ι : Type} [AddCommGroup C] [Module ℝ C] [Fintype ι]

def boxCost (a b x : ℝ) : ℝ := max (a*x) (b*x)

theorem box_hom (a b : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    boxCost a b (c*x) = c*boxCost a b x := by
  rw [boxCost,boxCost,mul_max_of_nonneg _ _ hc.le,mul_left_comm a,mul_left_comm b]

theorem box_le (a b w x : ℝ) (hl : a ≤ w) (hu : w ≤ b) :
    w*x ≤ boxCost a b x := by
  rcases le_total 0 x with h|h
  · exact (mul_le_mul_of_nonneg_right hu h).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonpos_right hl h).trans (le_max_left _ _)

theorem box_add (a b x y : ℝ) :
    boxCost a b (x+y) ≤ boxCost a b x + boxCost a b y := by
  unfold boxCost
  rw [mul_add,mul_add]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem box_extension (T : C →ₗ[ℝ] (ι → ℝ)) (L : C →ₗ[ℝ] ℝ) (a b : ℝ)
    (h : ∀ c, L c ≤ ∑ i, boxCost a b (T c i)) :
    ∃ G : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ c, G (T c) = L c) ∧
      ∀ y, G y ≤ ∑ i, boxCost a b (y i) := by
  obtain ⟨R,hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hr (x : T.range) : T (R x) = x := by
    have e : T.rangeRestrict (R x) = x := LinearMap.congr_fun hR x
    exact congrArg Subtype.val e
  let f := LinearPMap.mk T.range (L.comp R)
  let N (x : ι → ℝ) := ∑ i, boxCost a b (x i)
  have hh : ∀ r : ℝ, 0 < r → ∀ x, N (r • x) = r*N x := by
    intro r h x
    simp only [N,Pi.smul_apply,smul_eq_mul,box_hom a b h,mul_sum]
  have ha (x y : ι → ℝ) : N (x+y) ≤ N x + N y := by
    simp only [N,Pi.add_apply,← sum_add_distrib]
    exact sum_le_sum fun i _ => box_add _ _ _ _
  have hf : ∀ x : f.domain, f x ≤ N x := by
    intro x
    exact (h (R x)).trans_eq (congrArg N (hr x))
  obtain ⟨G,hG,hu⟩ := exists_extension_of_le_sublinear f N hh ha hf
  refine ⟨G,?_,hu⟩
  intro c
  let x := T.rangeRestrict c
  have he : T (R x) = T c := hr x
  have h₀ (y : C) (hy : T y = 0) : L y ≤ 0 := by simpa [hy,boxCost] using h y
  have e₁ := h₀ (R x-c) (by rw [map_sub,he,sub_self])
  have e₂ := h₀ (c-R x) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_nonpos] at e₁ e₂
  exact (hG x).trans (le_antisymm e₁ e₂)


theorem box_moments (T : C →ₗ[ℝ] (ι → ℝ)) (L : C →ₗ[ℝ] ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∀ c, L c ≤ ∑ i, boxCost a b (T c i)) ↔
      ∃ w : ι → ℝ, (∀ i, a ≤ w i ∧ w i ≤ b) ∧ ∀ c, ∑ i, w i * T c i = L c := by
  classical
  constructor
  · intro h
    obtain ⟨G,hG,hu⟩ := box_extension T L a b h
    refine ⟨fun i => G (Pi.single i 1),?_,?_⟩
    · intro i
      let u : ι → ℝ := Pi.single i 1
      have e : ∑ j, boxCost a b (u j) = b := by
        rw [sum_eq_single i]
        · simp [u,boxCost,max_eq_right hab]
        · intro j _ hh
          simp [u,boxCost,hh]
        simp
      have f : ∑ j, boxCost a b ((-u) j) = -a := by
        rw [sum_eq_single i]
        · simp [u,boxCost,max_eq_left (neg_le_neg hab)]
        · intro j _ hh
          simp [u,boxCost,hh]
        simp
      have ge := (hu (-u)).trans_eq f
      rw [map_neg,neg_le_neg_iff] at ge
      exact ⟨ge,(hu u).trans_eq e⟩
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
  rintro ⟨w,hw,he⟩ c
  rw [← he]
  exact sum_le_sum fun i _ => box_le a b _ _ (hw i).1 (hw i).2

theorem symmetric_moments (T : C →ₗ[ℝ] (ι → ℝ)) (L : C →ₗ[ℝ] ℝ) :
    (∀ c, L c ≤ ∑ i, |T c i|) ↔ ∃ w : ι → ℝ, (∀ i, |w i| ≤ 1) ∧
      ∀ c, ∑ i, w i * T c i = L c := by
  have h := box_moments T L (show (-1:ℝ) ≤ 1 by simp)
  simpa only [boxCost,neg_one_mul,one_mul,max_comm (-_ : ℝ),← abs_eq_max_neg,abs_le] using h

end
end Goldbach
