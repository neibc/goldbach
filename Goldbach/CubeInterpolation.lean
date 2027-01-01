module

public import Goldbach.DivisorCube
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Finite alphabets on subsets of a prime set

The alternating sum of a short divisor sum vanishes on every sufficiently
large subcube. A finite alphabet separates all nonzero differences from zero.
This turns approximate agreement on the cube into exact interpolation on
the integer grid of subset sizes.
-/

@[expose] public section

open Finset Polynomial
open scoped Classical
namespace Goldbach
noncomputable section

/-- For fixed weights, the possible sums of n letters lie in a finite set. -/
theorem cube_weighted_values (A : Finset ℝ) (w : ℕ → ℝ) (n : ℕ) :
    ∃ V : Finset ℝ, ∀ b : ℕ → ℝ, (∀ i < n, b i ∈ A) →
      (∑ i ∈ range n, w i * b i) ∈ V := by
  induction n with
  | zero => exact ⟨{0}, by simp⟩
  | succ n ih =>
    obtain ⟨V,hV⟩ := ih
    refine ⟨(V ×ˢ A).image (fun z => z.1 + w n * z.2), ?_⟩
    intro b hb
    rw [sum_range_succ]
    exact mem_image.mpr ⟨(∑ i ∈ range n, w i * b i, b n),
      mem_product.mpr ⟨hV b (fun i hi => hb i (by omega)), hb n (by omega)⟩, rfl⟩

/-- A single separation works for all difference orders through l. -/
theorem cube_difference_gap (A : Finset ℝ) (l : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ k ≤ l, ∀ b : ℕ → ℝ, (∀ i ≤ k, b i ∈ A) →
      |∑ i ∈ range (k + 1), (gridCoeff k i : ℝ) * b i| < η →
      ∑ i ∈ range (k + 1), (gridCoeff k i : ℝ) * b i = 0 := by
  let V := fun k : ℕ => (cube_weighted_values A (fun i => (gridCoeff k i : ℝ)) (k+1)).choose
  let W := (range (l + 1)).biUnion V
  obtain ⟨x,hx,hmin⟩ := exists_min_image (insert 1 (W.erase 0)) abs (insert_nonempty _ _)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  refine ⟨|x|, abs_pos.mpr hx0, ?_⟩
  intro k hk b hb hsmall
  have hmem : (∑ i ∈ range (k + 1), (gridCoeff k i : ℝ) * b i) ∈ W := by
    refine mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), ?_⟩
    exact (cube_weighted_values A (fun i => (gridCoeff k i : ℝ)) (k+1)).choose_spec b
      fun i hi => hb i (by omega)
  by_contra hn
  exact hsmall.not_ge (hmin _ (mem_insert_of_mem (mem_erase.mpr ⟨hn,hmem⟩)))

/-- Group an alternating sum by subset size. -/
theorem cube_grid_sum (T : Finset ℕ) (b : ℕ → ℝ) :
    ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * b U.card =
      ∑ i ∈ range (T.card + 1), (gridCoeff T.card i : ℝ) * b i := by
  rw [sum_powerset_apply_card (fun i => (-1 : ℝ) ^ (T.card - i) * b i)]
  refine sum_congr rfl fun i _ => ?_
  simp only [gridCoeff, nsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  ring

/-- On a subcube whose full product exceeds the cutoff, the error controls
the entire alternating sum of the letters. -/
theorem cube_difference_bound (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (c : ℕ → ℝ) {D : ℕ} (hD : D < ∏ p ∈ T, p) (b : ℕ → ℝ) {ε : ℝ}
    (he : ∀ U ⊆ T, |divisorSum c D (∏ p ∈ U, p) - b U.card| < ε) :
    |∑ i ∈ range (T.card + 1), (gridCoeff T.card i : ℝ) * b i| < 2 ^ T.card * ε := by
  rw [← cube_grid_sum]
  calc
    _ = |∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) *
          (b U.card - divisorSum c D (∏ p ∈ U, p))| := by
        simp only [mul_sub, sum_sub_distrib, divisor_cube_cancels T hT c hD, sub_zero]
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ < ∑ _U ∈ T.powerset, ε := by
        refine sum_lt_sum_of_nonempty (powerset_nonempty T) fun U hU => ?_
        rw [abs_mul, abs_neg_one_pow, one_mul, abs_sub_comm]
        exact he U (mem_powerset.mp hU)
    _ = _ := by rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Interpolate the first d+1 values. Each later forward difference has
last coefficient one, so it determines the next value uniquely. -/
theorem cube_interpolate_differences (b : ℕ → ℝ) (d l : ℕ)
    (hz : ∀ k : ℕ, d < k → k ≤ l →
      ∑ i ∈ range (k + 1), (gridCoeff k i : ℝ) * b i = 0) :
    ∃ H : ℝ[X], H.natDegree ≤ d ∧ ∀ k : ℕ, k ≤ l → H.eval (k : ℝ) = b k := by
  have hinj : Set.InjOn (fun i : ℕ => (i : ℝ)) ↑(range (d+1)) :=
    Nat.cast_injective.injOn
  let H := Lagrange.interpolate (range (d+1)) (fun i : ℕ => (i : ℝ)) b
  have hdeg : H.natDegree ≤ d := by
    simpa only [H, card_range, Nat.add_sub_cancel] using
      natDegree_le_of_degree_le (Lagrange.degree_interpolate_le b hinj)
  refine ⟨H,hdeg,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkl
    rcases le_or_gt k d with hkd | hdk
    · exact Lagrange.eval_interpolate_at_node b hinj (mem_range.mpr (by omega))
    have hp := gridCoeff_annihilates (hdeg.trans_lt hdk)
    have hb := hz k hdk hkl
    have heq : (∑ i ∈ range k, (gridCoeff k i : ℝ) * H.eval (i : ℝ)) =
        ∑ i ∈ range k, (gridCoeff k i : ℝ) * b i := by
      refine sum_congr rfl fun i hi => ?_
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hkl)]
    have hone : (gridCoeff k k : ℝ) = 1 := by simp [gridCoeff]
    rw [sum_range_succ, hone, one_mul] at hp hb
    rw [heq] at hp
    exact add_left_cancel (hp.trans hb.symm)

/-- The tolerance depends only on the finite alphabet and the size of the
prime set. Both the coefficients and the degree threshold may vary. -/
theorem cube_interpolation (A : Finset ℝ) (l : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : Finset ℕ) (c : ℕ → ℝ) (D d : ℕ) (b : ℕ → ℝ),
      S.card = l → (∀ p ∈ S, p.Prime) →
      (∀ U ⊆ S, d < U.card → D < ∏ p ∈ U, p) →
      (∀ k ≤ l, b k ∈ A) →
      (∀ U ⊆ S, |divisorSum c D (∏ p ∈ U, p) - b U.card| < ε) →
      ∃ H : ℝ[X], H.natDegree ≤ d ∧ ∀ k : ℕ, k ≤ l → H.eval (k : ℝ) = b k := by
  obtain ⟨η,hη,hgap⟩ := cube_difference_gap A l
  let ε := η / (2 : ℝ)^l
  have hε : 0 < ε := by
    unfold ε
    positivity
  refine ⟨ε,hε,?_⟩
  intro S c D d b hcard hs hD hb he
  apply cube_interpolate_differences
  intro k hdk hkl
  apply hgap k hkl b (fun i hi => hb i (hi.trans hkl))
  obtain ⟨T,ht,htk⟩ := exists_subset_card_eq (hkl.trans hcard.ge)
  have h := cube_difference_bound T (fun p hp => hs p (ht hp)) c (hD T ht (by omega))
    b (fun U hu => he U (hu.trans ht))
  rw [htk] at h
  calc
    _ < 2 ^ k * ε := h
    _ ≤ 2 ^ l * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkl) hε.le
    _ = η := mul_div_cancel₀ _ (by positivity)

end
end Goldbach
