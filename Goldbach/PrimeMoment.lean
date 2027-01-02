module

public import Goldbach.PrimeGaps
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Exponential moments of a sum over the prime divisors

All estimates are finite. After expanding the product, each term
counts multiples of a product of distinct primes. The count is at
most the length divided by that product.
-/

@[expose] public section

open Finset Real
open scoped Classical
namespace Goldbach
noncomputable section

theorem multiple_card_bound (D Q : ℕ) :
    (((Icc 1 D).filter (fun d => Q ∣ d)).card : ℝ) ≤ (D : ℝ)/Q := by
  have h : ((Icc 1 D).filter (fun d => Q ∣ d)).card ≤
      ((range D).filter (fun i => Q ∣ i+1)).card := by
    apply card_le_card_of_injOn (fun n => n-1)
    · intro d hd
      obtain ⟨hd,h⟩ := mem_filter.mp hd
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
      change d-1 ∈ _
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel h₁]⟩
    · intro d hd e he heq
      have h₁ := (mem_Icc.mp (mem_filter.mp hd).1).1
      have h₂ := (mem_Icc.mp (mem_filter.mp he).1).1
      change d-1 = e-1 at heq
      omega
  rw [Nat.card_multiples] at h
  exact (Nat.cast_le.mpr h).trans Nat.cast_div_le

theorem selected_prime_product {U : Finset ℕ} (hu : ∀ p ∈ U, p.Prime)
    {d : ℕ} (hd : 1 ≤ d) :
    (∀ p ∈ U, p ∣ d) ↔ (∏ p ∈ U, p) ∣ d := by
  constructor
  · intro h
    have hs : U ⊆ d.primeFactors :=
      fun p hp => Nat.mem_primeFactors.mpr ⟨hu p hp,h p hp,Nat.ne_of_gt hd⟩
    exact (prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans (Nat.prod_primeFactors_dvd d)
  · intro h p hp
    exact (dvd_prod_of_mem _ hp).trans h

theorem prime_product_average {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (D : ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ d ∈ Icc 1 D, ∏ p ∈ P with p ∣ d, (w p + 1)) ≤
      (D : ℝ) * ∏ p ∈ P, (w p / p + 1) := by
  have he (d : ℕ) : (∏ p ∈ P with p ∣ d, (w p + 1)) =
      ∑ U ∈ P.powerset, ∏ p ∈ U, if p ∣ d then w p else 0 := by
    rw [← prod_add_one,prod_filter]
    apply prod_congr rfl
    intro p _
    split <;> simp
  simp_rw [he]
  rw [sum_comm,prod_add_one,mul_sum]
  apply sum_le_sum
  intro U hU
  have hu := mem_powerset.mp hU
  let Q := ∏ p ∈ U, p
  have hW : 0 ≤ ∏ p ∈ U, w p := prod_nonneg (fun p h => hw p (hu h))
  calc
    _ = ∑ d ∈ Icc 1 D, if Q ∣ d then ∏ p ∈ U, w p else 0 := by
      refine sum_congr rfl fun d hd => ?_
      simp only [Q,prod_ite_zero,selected_prime_product (U := U)
        (fun p h => hp p (hu h)) (mem_Icc.mp hd).1]
    _ = (((Icc 1 D).filter fun d => Q ∣ d).card : ℝ) * ∏ p ∈ U, w p := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ ((D : ℝ)/Q) * ∏ p ∈ U, w p :=
      mul_le_mul_of_nonneg_right (multiple_card_bound _ _) hW
    _ = _ := by rw [prod_div_distrib,← Nat.cast_prod]; unfold Q; ring

def primeCost (P : Finset ℕ) (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ P with p ∣ d, g p

theorem prime_cost_moment {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (D : ℕ) {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p) {t : ℝ} (ht : 0 ≤ t) :
    (∑ d ∈ Icc 1 D, exp (t * primeCost P g d)) ≤
      (D : ℝ) * exp (∑ p ∈ P, (exp (t * g p) - 1)/p) := by
  let w := fun p => exp (t * g p) - 1
  have hw : ∀ p ∈ P, 0 ≤ w p :=
    fun p h => sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg ht (hg p h)))
  have he (d : ℕ) : exp (t * primeCost P g d) = ∏ p ∈ P with p ∣ d, (w p + 1) := by
    simp only [primeCost,mul_sum,Real.exp_sum,w,sub_add_cancel]
  simp_rw [he]
  refine (prime_product_average hp D w hw).trans ?_
  rw [Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact prod_le_prod₀ (fun p h => add_nonneg (div_nonneg (hw p h) (Nat.cast_nonneg _)) zero_le_one)
    (fun p _ => add_one_le_exp _)

/-- Use the chord of exp from 0 to log Y. -/
theorem exponential_chord {x b Y : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) (hb : 0 < b)
    (hy : 0 < Y) :
    exp (log Y / b * x) - 1 ≤ Y/b * x := by
  have h₁ : 0 ≤ x / b := div_nonneg hx hb.le
  have h₂ : 0 ≤ 1 - x/b := sub_nonneg.mpr ((div_le_one hb).mpr hxb)
  have h := convexOn_exp.2 (Set.mem_univ (log Y)) (Set.mem_univ 0) h₁ h₂ (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,exp_log hy] at h
  rw [show log Y/b*x = x/b*log Y by ring,show Y/b*x = x/b*Y by ring]
  linarith

def aboveCost (P : Finset ℕ) (g : ℕ → ℝ) (D : ℕ) (a : ℝ) : Finset ℕ :=
  (Icc 1 D).filter fun d => a < primeCost P g d

/-- A finite upper tail for arbitrary nonnegative costs on primes. -/
theorem few_above_cost {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (D : ℕ)
    {Y b a : ℝ} (hY : 1 < Y) (hb : 0 < b) (ha : 4 ≤ a * log Y)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ b)
    (hs : (∑ p ∈ P, g p / p) ≤ 2/Y) :
    ((aboveCost P g D a).card : ℝ) ≤ (D : ℝ) * exp (-(a/2) * log Y / b) := by
  have hy := zero_lt_one.trans hY
  let t := log Y / b
  have ht : 0 < t := div_pos (log_pos hY) hb
  let B := aboveCost P g D a
  have hsub : B ⊆ Icc 1 D := filter_subset _ _
  have hsum : (∑ p ∈ P, (exp (t*g p)-1)/p) ≤ 2/b := by
    calc
      _ ≤ ∑ p ∈ P, Y/b * (g p/p) := by
        apply sum_le_sum
        intro p h
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (exponential_chord (hg p h).1 (hg p h).2 hb hy) (Nat.cast_nonneg _)
      _ = Y/b * ∑ p ∈ P, g p/p := (mul_sum ..).symm
      _ ≤ Y/b * (2/Y) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2/b := by field_simp
  have hcount : (B.card : ℝ) * exp (t*a) ≤ (D : ℝ) * exp (2/b) := by
    calc
      _ = ∑ _d ∈ B, exp (t*a) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ d ∈ B, exp (t * primeCost P g d) := by
        apply sum_le_sum
        intro d h
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp h).2.le ht.le)
      _ ≤ ∑ d ∈ Icc 1 D, exp (t * primeCost P g d) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (exp_pos _).le)
      _ ≤ _ := (prime_cost_moment hp D (fun p h => (hg p h).1) ht.le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (Nat.cast_nonneg _))
  have he : 2/b - t*a ≤ -(a/2) * log Y / b := by
    unfold t
    field_simp
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Nat.cast_nonneg D))
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  exact hcount

end
end Goldbach
