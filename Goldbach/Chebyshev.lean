module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bounded polynomials with prescribed integer roots

For each target r, composition with an affine map moves [0,R] to [-1,1].
The rounded Chebyshev order makes the value at r nonpositive. Subtracting
this value, normalizing at zero and squaring gives a factor in [0,1].
A Newton expansion over disjoint bands of prime factors then yields a short
squarefree divisor sum with coefficients bounded by the divisor count.
-/

@[expose] public section

open Finset Real Polynomial
namespace Goldbach
noncomputable section

/-- The integer frequency attached to the root r. -/
def chebOrder (R : ℝ) (r : ℕ) : ℕ := ⌈√(R / r)⌉₊

/-- The Chebyshev polynomial evaluated after rescaling the real variable. -/
def chebValue (R : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ (chebOrder R r : ℤ)).eval (1 - 2 * t / R)

/-- The offset subtracted in the factor for r. -/
def chebCenter (R : ℝ) (r : ℕ) : ℝ := chebValue R r r

/-- The phase is kept within the negative half of the cosine wave. -/
theorem cheb_phase {x d : ℝ} (hx : 0 ≤ x) (hs : x ^ 2 ≤ 1 / 8)
    (hd : 0 ≤ d) (hl : 1 ≤ d * x) (hu : d * x ≤ 1 + x) :
    2 ≤ d * (2 * arcsin x) ∧ d * (2 * arcsin x) < 3 := by
  have hx' : x < 3 / 8 := by nlinarith
  have hx1 : x < 1 := by linarith
  have ht := Real.arcsin_nonneg.mpr hx
  have hlo : x ≤ arcsin x := by
    have h := Real.sin_le ht
    rwa [Real.sin_arcsin (by linarith) hx1.le] at h
  have hi : 11 / 12 ≤ √(1 - x ^ 2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have htan := Real.le_tan ht (Real.arcsin_lt_pi_div_two.mpr hx1)
  rw [Real.tan_arcsin, le_div_iff₀ (by linarith : 0 < √(1 - x ^ 2))] at htan
  have hh : arcsin x * (11 / 12) ≤ x :=
    (mul_le_mul_of_nonneg_left hi ht).trans htan
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_left hlo hd]
  · linarith only [hu, hx', mul_le_mul_of_nonneg_left hh hd]

theorem cheb_order_phase {R : ℝ} {r : ℕ} (hR : 0 < R) (hr : 0 < r)
    (h : (r : ℝ) ≤ R / 8) :
    2 ≤ (chebOrder R r : ℝ) * (2 * arcsin (√(r / R))) ∧
      (chebOrder R r : ℝ) * (2 * arcsin (√(r / R))) < 3 := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have he : √(R / r) * √(r / R) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hp.ne',
      div_self hR.ne', Real.sqrt_one]
  refine cheb_phase (Real.sqrt_nonneg _) ?_ (Nat.cast_nonneg _) ?_ ?_
  · rw [Real.sq_sqrt (by positivity), div_le_iff₀ hR]
    linarith
  · rw [← he]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.sqrt_nonneg _)
  · have hd : (chebOrder R r : ℝ) < √(R / r) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hh := mul_le_mul_of_nonneg_right hd.le (Real.sqrt_nonneg (r / R))
    rwa [add_mul, he, one_mul] at hh

theorem cheb_value_bound {R t : ℝ} (r : ℕ) (hR : 0 < R) (ht : 0 ≤ t) (htR : t ≤ R) :
    |chebValue R r t| ≤ 1 := by
  apply Polynomial.Chebyshev.abs_eval_T_real_le_one
  have hle : 2 * t / R ≤ 2 := (div_le_iff₀ hR).mpr (by linarith)
  have hge : 0 ≤ 2 * t / R := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cheb_center_nonpos {R : ℝ} {r : ℕ} (hR : 0 < R) (hr : 0 < r)
    (h : (r : ℝ) ≤ R / 8) : chebCenter R r ≤ 0 := by
  have hrR : 0 ≤ (r : ℝ) / R := by positivity
  have hle : √(r / R) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨zero_le_one, (div_le_iff₀ hR).mpr (by linarith)⟩
  have he : 1 - 2 * r / R = cos (2 * arcsin (√(r / R))) := by
    rw [Real.cos_two_mul, Real.cos_sq',
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg (r / R)]) hle, Real.sq_sqrt hrR]
    ring
  rw [chebCenter, chebValue, he, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
  obtain ⟨hl, hu⟩ := cheb_order_phase hR hr h
  exact Real.cos_nonpos_of_pi_div_two_le_of_le
    (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_gt_three])

/-- One squared factor, normalized to have value 1 at 0. -/
def chebFactor (R : ℝ) (r : ℕ) : ℝ[X] :=
  (((Polynomial.Chebyshev.T ℝ (chebOrder R r : ℤ)).comp (1 - C (2 / R) * X)
      - C (chebCenter R r)) * C (1 - chebCenter R r)⁻¹) ^ 2

/-- The product over all prescribed positive integer roots. -/
def chebPoly (R : ℝ) (h : ℕ) : ℝ[X] :=
  ∏ r ∈ Icc 1 h, chebFactor R r

theorem cheb_factor_eval (R : ℝ) (r : ℕ) (t : ℝ) :
    (chebFactor R r).eval t = ((chebValue R r t - chebCenter R r) / (1 - chebCenter R r)) ^ 2 := by
  simp only [chebFactor, eval_pow, eval_mul, eval_sub, eval_comp, eval_C, eval_X,
    eval_one, chebValue, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv]

theorem cheb_poly_eval (R : ℝ) (h : ℕ) (t : ℝ) :
    (chebPoly R h).eval t =
      ∏ r ∈ Icc 1 h, ((chebValue R r t - chebCenter R r) / (1 - chebCenter R r)) ^ 2 := by
  simp only [chebPoly, eval_prod, cheb_factor_eval]

theorem cheb_factor_nonneg (R : ℝ) (r : ℕ) (t : ℝ) : 0 ≤ (chebFactor R r).eval t := by
  rw [cheb_factor_eval]
  exact sq_nonneg _

theorem cheb_factor_one {R : ℝ} {r : ℕ} (hR : 0 < R) (hr : 0 < r)
    (h : (r : ℝ) ≤ R / 8) : (chebFactor R r).eval 0 = 1 := by
  have ha : 0 < 1 - chebCenter R r := by linarith [cheb_center_nonpos hR hr h]
  rw [cheb_factor_eval, chebValue, mul_zero, zero_div, sub_zero,
    Polynomial.Chebyshev.T_eval_one, div_self ha.ne', one_pow]

theorem cheb_factor_le_one {R t : ℝ} {r : ℕ} (hR : 0 < R) (hr : 0 < r)
    (h : (r : ℝ) ≤ R / 8) (ht : 0 ≤ t) (htR : t ≤ R) :
    (chebFactor R r).eval t ≤ 1 := by
  have ha := cheb_center_nonpos hR hr h
  obtain ⟨hl, hu⟩ := abs_le.mp (cheb_value_bound r hR ht htR)
  have hp : 0 < 1 - chebCenter R r := by linarith
  rw [cheb_factor_eval, sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hp, div_le_iff₀ hp,
    one_mul, abs_le]
  exact ⟨by linarith, by linarith⟩

theorem cheb_root_range {R : ℝ} {r h : ℕ} (hh : (h : ℝ) ≤ R / 8)
    (hr : r ∈ Icc 1 h) : 0 < r ∧ (r : ℝ) ≤ R / 8 := by
  obtain ⟨ha, hb⟩ := mem_Icc.mp hr
  exact ⟨ha, (Nat.cast_le.mpr hb).trans hh⟩

theorem cheb_poly_one {R : ℝ} {h : ℕ} (hR : 0 < R) (hh : (h : ℝ) ≤ R / 8) :
    (chebPoly R h).eval 0 = 1 := by
  rw [chebPoly, eval_prod]
  apply prod_eq_one
  intro r hr
  obtain ⟨hr0, hrR⟩ := cheb_root_range hh hr
  exact cheb_factor_one hR hr0 hrR

theorem cheb_poly_root (R : ℝ) {r h : ℕ} (hr : 1 ≤ r) (hrh : r ≤ h) :
    (chebPoly R h).eval (r : ℝ) = 0 := by
  rw [chebPoly, eval_prod]
  apply prod_eq_zero (mem_Icc.mpr ⟨hr, hrh⟩)
  simp [cheb_factor_eval, chebCenter]

theorem cheb_poly_nonneg (R : ℝ) (h : ℕ) (t : ℝ) : 0 ≤ (chebPoly R h).eval t := by
  rw [chebPoly, eval_prod]
  exact prod_nonneg fun r _ => cheb_factor_nonneg R r t

theorem cheb_poly_le_one {R t : ℝ} {h : ℕ} (hR : 0 < R) (hh : (h : ℝ) ≤ R / 8)
    (ht : 0 ≤ t) (htR : t ≤ R) : (chebPoly R h).eval t ≤ 1 := by
  rw [chebPoly, eval_prod]
  refine prod_le_one₀ (fun r _ => cheb_factor_nonneg R r t) ?_
  intro r hr
  obtain ⟨hr0, hrR⟩ := cheb_root_range hh hr
  exact cheb_factor_le_one hR hr0 hrR ht htR

/-- Twice the sum of the rounded frequencies. -/
def chebDegree (R : ℝ) (h : ℕ) : ℕ :=
  2 * ∑ r ∈ Icc 1 h, chebOrder R r

theorem cheb_factor_natDegree {R : ℝ} {r : ℕ} (hR : 0 < R) (hr : 0 < r)
    (h : (r : ℝ) ≤ R / 8) : (chebFactor R r).natDegree = 2 * chebOrder R r := by
  have ha : 0 < 1 - chebCenter R r := by linarith [cheb_center_nonpos hR hr h]
  have hlin : (C (2 / R) * X).natDegree = 1 := natDegree_C_mul_X _ (by positivity)
  have hlt : (1 : ℝ[X]).natDegree < (C (2 / R) * X).natDegree := by
    rw [natDegree_one, hlin]
    norm_num
  rw [chebFactor, natDegree_pow, natDegree_mul_C (inv_ne_zero ha.ne'), natDegree_sub_C,
    natDegree_comp, Polynomial.Chebyshev.natDegree_T,
    natDegree_sub_eq_right_of_natDegree_lt hlt, hlin, mul_one, Int.natAbs_natCast]

theorem cheb_poly_natDegree {R : ℝ} {h : ℕ} (hR : 0 < R) (hh : (h : ℝ) ≤ R / 8) :
    (chebPoly R h).natDegree = chebDegree R h := by
  have hn : ∀ r ∈ Icc 1 h, chebFactor R r ≠ 0 := by
    intro r hr hzero
    obtain ⟨hr0, hrR⟩ := cheb_root_range hh hr
    have hone := cheb_factor_one hR hr0 hrR
    rw [hzero, eval_zero] at hone
    exact zero_ne_one hone
  rw [chebPoly, natDegree_prod _ _ hn, chebDegree, mul_sum]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hr0, hrR⟩ := cheb_root_range hh hr
  exact cheb_factor_natDegree hR hr0 hrR

/-- A telescoping upper bound for each summand in the degree. -/
theorem cheb_sqrt_step {R k : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k) :
    √(R / (k + 1)) ≤ 2 * (√(R * (k + 1)) - √(R * k)) := by
  have hp : 0 < √(k + 1) := by positivity
  have hs : 1 / √(k + 1) ≤ 2 * (√(k + 1) - √k) := by
    rw [div_le_iff₀ hp]
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ k + 1),
      Real.sq_sqrt hk, sq_nonneg (√(k + 1) - √k)]
  rw [Real.sqrt_div hR, Real.sqrt_mul hR, Real.sqrt_mul hR]
  have hh := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg R)
  rw [mul_one_div] at hh
  linarith only [hh]

theorem cheb_degree_bound {R : ℝ} (hR : 0 ≤ R) (h : ℕ) :
    (chebDegree R h : ℝ) ≤ 4 * √(R * h) + 2 * h := by
  induction h with
  | zero => simp [chebDegree]
  | succ h ih =>
    have hstep : chebDegree R (h + 1) = chebDegree R h + 2 * chebOrder R (h + 1) := by
      unfold chebDegree
      rw [sum_Icc_succ_top (by omega : 1 ≤ h + 1), mul_add]
    have hd : (chebOrder R (h + 1) : ℝ) < √(R / ((h : ℝ) + 1)) + 1 := by
      unfold chebOrder
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    rw [hstep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
    linarith only [hd, ih, cheb_sqrt_step hR (Nat.cast_nonneg h)]

/-- This sufficient size condition ensures that every integer up to the
degree is inside the interval of control. -/
theorem cheb_degree_le {R : ℝ} {h : ℕ} (hh : 20 * (h : ℝ) ≤ R) :
    (chebDegree R h : ℝ) ≤ R := by
  have hh0 : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
  have hR : 0 ≤ R := by linarith
  apply (cheb_degree_bound hR h).trans
  have hs : (4 * √(R * h)) ^ 2 ≤ (R - 2 * h) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hh hR, sq_nonneg (h : ℝ)]
  have hx : 4 * √(R * h) ≤ R - 2 * h := by
    nlinarith only [hs, show 0 ≤ R - 2 * h by linarith,
      show 0 ≤ 4 * √(R * h) by positivity]
  linarith

/-- The finite filter, with no arithmetic assumptions on its real argument. -/
theorem cheb_poly_spec {R : ℝ} {h : ℕ} (hR : 0 < R) (hh : (h : ℝ) ≤ R / 8) :
    (chebPoly R h).eval 0 = 1 ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ h → (chebPoly R h).eval (r : ℝ) = 0) ∧
    (∀ t : ℝ, 0 ≤ (chebPoly R h).eval t) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ R → (chebPoly R h).eval t ≤ 1) ∧
    (chebPoly R h).natDegree = chebDegree R h ∧
    (chebDegree R h : ℝ) ≤ 4 * √(R * h) + 2 * h :=
  ⟨cheb_poly_one hR hh, fun _ hr hrh => cheb_poly_root R hr hrh,
    cheb_poly_nonneg R h, fun _ ht htR => cheb_poly_le_one hR hh ht htR,
    cheb_poly_natDegree hR hh, cheb_degree_bound hR.le h⟩

/-! ## Finite Newton expansion and bounds beyond the interval -/

/-- Coefficients in the binomial basis, computed by differences at zero. -/
def chebCoeff (R : ℝ) (h k : ℕ) : ℝ := (fwdDiff (1 : ℝ))^[k] (chebPoly R h).eval 0

theorem cheb_coeff_zero {R : ℝ} {h : ℕ} (hR : 0 < R) (hh : (h : ℝ) ≤ R / 8) :
    chebCoeff R h 0 = 1 :=
  cheb_poly_one hR hh

theorem cheb_coeff_above {R : ℝ} {h k : ℕ} (hR : 0 < R) (hh : (h : ℝ) ≤ R / 8)
    (hk : chebDegree R h < k) : chebCoeff R h k = 0 := by
  have hdeg : (chebPoly R h).natDegree < k := by rwa [cheb_poly_natDegree hR hh]
  rw [chebCoeff, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg, Pi.zero_apply]

theorem cheb_newton (R : ℝ) (h t : ℕ) :
    (chebPoly R h).eval (t : ℝ) =
      ∑ k ∈ range (t + 1), (t.choose k : ℝ) * chebCoeff R h k := by
  simpa only [chebCoeff, nsmul_eq_mul, mul_one, zero_add] using
    shift_eq_sum_fwdDiff_iter (1 : ℝ) (chebPoly R h).eval t 0

/-- The expansion uses only subsets of the finite set being counted. -/
theorem cheb_subset_expansion (R : ℝ) (h : ℕ) (s : Finset ℕ) :
    (chebPoly R h).eval (s.card : ℝ) =
      ∑ u ∈ s.powerset, chebCoeff R h u.card := by
  rw [cheb_newton, sum_powerset]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_powersetCard k s (chebCoeff R h), nsmul_eq_mul]

theorem cheb_coeff_bound {R : ℝ} {h : ℕ} (hR : 0 < R) (hh : (h : ℝ) ≤ R / 8)
    (hd : (chebDegree R h : ℝ) ≤ R) (k : ℕ) : |chebCoeff R h k| ≤ 2 ^ k := by
  by_cases hk : chebDegree R h < k
  · rw [cheb_coeff_above hR hh hk, abs_zero]
    positivity
  have hkr : (k : ℝ) ≤ R := (Nat.cast_le.mpr (le_of_not_gt hk)).trans hd
  rw [chebCoeff, fwdDiff_iter_eq_sum_shift]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (k + 1), (k.choose i : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hir : (i : ℝ) ≤ R :=
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans hkr
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, nsmul_eq_mul, mul_one, zero_add, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k.choose i)),
        abs_of_nonneg (cheb_poly_nonneg R h _)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _)
        (cheb_poly_le_one hR hh (Nat.cast_nonneg _) hir)
    _ = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k

theorem cheb_poly_growth {R : ℝ} {h : ℕ} (hR : 0 < R) (hh : (h : ℝ) ≤ R / 8)
    (hd : (chebDegree R h : ℝ) ≤ R) (t : ℕ) :
    (chebPoly R h).eval (t : ℝ) ≤ 3 ^ t := by
  rw [cheb_newton]
  calc
    _ ≤ ∑ k ∈ range (t + 1), (2 : ℝ) ^ k * 1 ^ (t - k) * (t.choose k : ℝ) := by
      refine sum_le_sum fun k _ => ?_
      rw [one_pow, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (cheb_coeff_bound hR hh hd k))
        (Nat.cast_nonneg _)
    _ = 3 ^ t := by rw [← add_pow]; norm_num

/-! ## A finite degree bound across dyadic bands -/

/-- The scale M_j used with h = j + 1 and R = 2 M_j. -/
def chebScale (c : ℝ) (j : ℕ) : ℝ := 2 ^ j * (⌈(100 / c) ^ 2⌉₊ : ℝ)

theorem cheb_scale_succ (c : ℝ) (j : ℕ) : chebScale c (j + 1) = 2 * chebScale c j := by
  unfold chebScale
  rw [pow_succ]
  ring

theorem cheb_scale_size {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (j : ℕ) :
    10000 * ((j : ℝ) + 1) ≤ chebScale c j := by
  induction j with
  | zero =>
    simp only [chebScale, pow_zero, one_mul, Nat.cast_zero, zero_add, mul_one]
    have h : 100 ≤ 100 / c := (le_div_iff₀ hc).mpr (by linarith)
    exact le_trans (by nlinarith : 10000 ≤ (100 / c) ^ 2) (Nat.le_ceil _)
  | succ j ih =>
    rw [cheb_scale_succ, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) j]

theorem cheb_scale_pos {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (j : ℕ) :
    0 < chebScale c j :=
  lt_of_lt_of_le (by positivity) (cheb_scale_size hc hc1 j)

theorem cheb_scale_degree {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (j : ℕ) :
    (chebDegree (2 * chebScale c j) (j + 1) : ℝ) ≤ 2 * chebScale c j := by
  apply cheb_degree_le
  rw [Nat.cast_add, Nat.cast_one]
  linarith [cheb_scale_size hc hc1 j, Nat.cast_nonneg (α := ℝ) j]

/-- The rational ratio 17/24 exceeds 1 / sqrt 2 and has (1 - 17/24)⁻² < 12. -/
theorem cheb_scale_weight_sharp {c : ℝ} (hc : 0 < c) (j : ℕ) :
    100 ≤ c * (17 / 24) ^ j * √(chebScale c j) := by
  induction j with
  | zero =>
    rw [pow_zero, mul_one, mul_comm, ← div_le_iff₀ hc, chebScale, pow_zero, one_mul]
    exact (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr (Nat.le_ceil _)
  | succ j ih =>
    rw [cheb_scale_succ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), pow_succ]
    have ht : (24 : ℝ) / 17 ≤ √2 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hu : 1 ≤ 17 / 24 * √2 := by linarith
    have hm := le_mul_of_one_le_right (le_trans (by norm_num : (0 : ℝ) ≤ 100) ih) hu
    linarith only [ih, hm]

theorem cheb_scale_weight {c : ℝ} (hc : 0 < c) (j : ℕ) :
    100 ≤ c * (3 / 4) ^ j * √(chebScale c j) := by
  apply (cheb_scale_weight_sharp hc j).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) j) hc.le) (Real.sqrt_nonneg _)

theorem cheb_scale_ratio_sharp {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (j : ℕ) :
    (chebDegree (2 * chebScale c j) (j + 1) : ℝ) / chebScale c j ≤
      c / 16 * (((j : ℝ) + 1) * (17 / 24) ^ j) := by
  let M := chebScale c j
  let k := (j : ℝ) + 1
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hk0 : 0 ≤ k := by linarith
  have hm : 0 < M := cheb_scale_pos hc hc1 j
  have hs : 10000 * k ≤ M := cheb_scale_size hc hc1 j
  have hl : 8 ≤ √M := (Real.le_sqrt (by norm_num) hm.le).mpr (by linarith)
  have hroot : √(2 * M * k) ≤ (3 / 2) * √M * k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hm.le]
    have hu : k ≤ k ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hu hm.le, mul_nonneg hm.le hk0]
  have hd := cheb_degree_bound (by positivity : 0 ≤ 2 * M) (j + 1)
  rw [Nat.cast_add, Nat.cast_one] at hd
  have hd' : (chebDegree (2 * M) (j + 1) : ℝ) ≤ 100 / 16 * √M * k := by
    change (chebDegree (2 * M) (j + 1) : ℝ) ≤ 4 * √(2 * M * k) + 2 * k at hd
    linarith only [hd, hroot, mul_le_mul_of_nonneg_right hl hk0]
  have hw : 100 ≤ c * (17 / 24) ^ j * √M := cheb_scale_weight_sharp hc j
  have hb := mul_le_mul_of_nonneg_right hw (show 0 ≤ √M * k by positivity)
  have hsq := congrArg (fun x : ℝ => c * (17 / 24) ^ j * k * x) (Real.sq_sqrt hm.le)
  change (chebDegree (2 * M) (j + 1) : ℝ) / M ≤ c / 16 * (k * (17 / 24) ^ j)
  rw [div_le_iff₀ hm]
  linarith only [hd', hb, hsq]

theorem cheb_scale_ratio {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (j : ℕ) :
    (chebDegree (2 * chebScale c j) (j + 1) : ℝ) / chebScale c j ≤
      c / 16 * (((j : ℝ) + 1) * (3 / 4) ^ j) := by
  apply (cheb_scale_ratio_sharp hc hc1 j).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity)) (by positivity)

theorem cheb_geometric_sum_sharp (s : Finset ℕ) :
    (∑ j ∈ s, ((j : ℝ) + 1) * (17 / 24) ^ j) < 12 := by
  obtain ⟨n, hs⟩ := exists_nat_subset_range s
  have he : (∑ j ∈ range n, ((j : ℝ) + 1) * (17 / 24) ^ j) =
      576 / 49 - 24 / 7 * ((n : ℝ) + 24 / 7) * (17 / 24) ^ n := by
    clear hs
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ, pow_succ]
      ring
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) ?_
  rw [he]
  exact lt_trans (sub_lt_self _ (by positivity)) (by norm_num)

theorem cheb_geometric_sum (s : Finset ℕ) :
    (∑ j ∈ s, ((j : ℝ) + 1) * (3 / 4) ^ j) < 16 := by
  obtain ⟨n, hs⟩ := exists_nat_subset_range s
  have he : (∑ j ∈ range n, ((j : ℝ) + 1) * (3 / 4) ^ j) =
      16 - 4 * (n + (4 : ℝ)) * (3 / 4) ^ n := by
    clear hs
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ, pow_succ]
      ring
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) ?_
  rw [he]
  exact sub_lt_self _ (by positivity)

/-- The total degree divided by the corresponding scales is below 3c/4. -/
theorem cheb_degree_budget_sharp {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (s : Finset ℕ) :
    (∑ j ∈ s, (chebDegree (2 * chebScale c j) (j + 1) : ℝ) / chebScale c j) < 3 * c / 4 := by
  refine lt_of_le_of_lt (sum_le_sum fun j _ => cheb_scale_ratio_sharp hc hc1 j) ?_
  rw [← mul_sum]
  have h := mul_lt_mul_of_pos_left (cheb_geometric_sum_sharp s) (by positivity : 0 < c / 16)
  linarith only [h]

theorem cheb_degree_budget {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (s : Finset ℕ) :
    (∑ j ∈ s, (chebDegree (2 * chebScale c j) (j + 1) : ℝ) / chebScale c j) < c :=
  (cheb_degree_budget_sharp hc hc1 s).trans (by linarith)

theorem cheb_scale_length {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) ≤ 2 * chebScale c j / 8 := by
  rw [Nat.cast_add, Nat.cast_one]
  linarith [cheb_scale_size hc hc1 j, Nat.cast_nonneg (α := ℝ) j]

/-- A nonzero Newton coefficient forces the chosen subset size to stay within
the degree. The bound is uniform in the finite collection of bands. -/
theorem cheb_subset_budget_sharp {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (s : Finset ℕ) (k : ℕ → ℕ)
    (hn : ∀ j ∈ s, chebCoeff (2 * chebScale c j) (j + 1) (k j) ≠ 0) :
    (∑ j ∈ s, (k j : ℝ) / chebScale c j) < 3 * c / 4 := by
  refine lt_of_le_of_lt (sum_le_sum ?_) (cheb_degree_budget_sharp hc hc1 s)
  intro j hj
  have hm := cheb_scale_pos hc hc1 j
  apply div_le_div_of_nonneg_right _ hm.le
  apply Nat.cast_le.mpr
  exact le_of_not_gt fun hgt =>
    hn j hj (cheb_coeff_above (by positivity) (cheb_scale_length hc hc1 j) hgt)

theorem cheb_subset_budget {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (s : Finset ℕ) (k : ℕ → ℕ)
    (hn : ∀ j ∈ s, chebCoeff (2 * chebScale c j) (j + 1) (k j) ≠ 0) :
    (∑ j ∈ s, (k j : ℝ) / chebScale c j) < c :=
  (cheb_subset_budget_sharp hc hc1 s k hn).trans (by linarith)

/-! ## From a finite family of disjoint bands to divisor coefficients -/

/-- Splitting a chosen subset along two disjoint sets loses no multiplicity. -/
theorem cheb_subset_split (F A B : Finset ℕ) (hd : Disjoint A B)
    (f g : Finset ℕ → ℝ) :
    (∑ t ∈ (F ∩ (A ∪ B)).powerset, f (t ∩ A) * g (t ∩ B)) =
    (∑ u ∈ (F ∩ A).powerset, f u) * ∑ v ∈ (F ∩ B).powerset, g v := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun t => (t ∩ A, t ∩ B)) (fun uv => uv.1 ∪ uv.2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_powerset, mem_product] at *
    exact ⟨inter_subset_inter (ht.trans inter_subset_left) (Subset.refl _),
      inter_subset_inter (ht.trans inter_subset_left) (Subset.refl _)⟩
  · rintro ⟨u,v⟩ huv
    simp only [mem_product, mem_powerset] at *
    grind
  · intro t ht
    rw [mem_powerset] at ht
    exact (inter_union_distrib_left _ _ _).symm.trans
      (inter_eq_left.mpr (ht.trans inter_subset_right))
  · rintro ⟨u,v⟩ huv
    rw [disjoint_left] at hd
    simp only [mem_product, mem_powerset, Prod.mk.injEq] at *
    constructor <;> ext p <;> grind
  · exact fun _ _ => rfl

/-- The same subset expansion for every finite collection of disjoint bands. -/
theorem cheb_band_expansion (c : ℝ) (s F : Finset ℕ) (A : ℕ → Finset ℕ)
    (hd : (s : Set ℕ).PairwiseDisjoint A) :
    (∏ j ∈ s, (chebPoly (2 * chebScale c j) (j + 1)).eval ((F ∩ A j).card : ℝ)) =
    ∑ t ∈ (F ∩ s.biUnion A).powerset,
      ∏ j ∈ s, chebCoeff (2 * chebScale c j) (j + 1) (t ∩ A j).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hdisj : Disjoint (A j) (s.biUnion A) := by
      rw [disjoint_biUnion_right]
      exact fun k hk => hd (mem_insert_self _ _) (mem_insert_of_mem hk)
        (fun he => hj (he ▸ hk))
    have hs : (s : Set ℕ).PairwiseDisjoint A :=
      fun _ hi _ hk he => hd (mem_insert_of_mem hi) (mem_insert_of_mem hk) he
    rw [prod_insert hj, cheb_subset_expansion, ih hs, biUnion_insert,
      ← cheb_subset_split F (A j) (s.biUnion A) hdisj]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_insert hj]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    have hm : A k ⊆ s.biUnion A := fun _ hp => mem_biUnion.mpr ⟨k, hk, hp⟩
    rw [inter_assoc, inter_eq_right.mpr hm]

/-- A subset of the prime factors gives a squarefree divisor with exactly those primes. -/
theorem cheb_subset_divisor {n : ℕ} (hn : n ≠ 0) {t : Finset ℕ}
    (ht : t ⊆ n.primeFactors) :
    (∏ p ∈ t, p) ∈ n.divisors ∧ (∏ p ∈ t, p).primeFactors = t ∧
      Squarefree (∏ p ∈ t, p) := by
  have he : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (ht hp)
  have hs := Nat.squarefree_prod_primeFactors (∏ p ∈ t, p)
  rw [he] at hs
  exact ⟨Nat.mem_divisors.mpr
    ⟨(prod_dvd_prod_of_subset _ _ (fun p => p) ht).trans (Nat.prod_primeFactors_dvd _), hn⟩,
    he, hs⟩

/-- The coefficient of the divisor d, independent of the input integer n. -/
def chebBeta (c : ℝ) (s : Finset ℕ) (A : ℕ → Finset ℕ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ d.primeFactors ⊆ s.biUnion A then
    ∏ j ∈ s, chebCoeff (2 * chebScale c j) (j + 1) (d.primeFactors ∩ A j).card
  else 0

/-- Exact divisor expansion, with squarefree support built into the coefficient. -/
theorem cheb_divisor_expansion (c : ℝ) (s : Finset ℕ) (A : ℕ → Finset ℕ)
    (hd : (s : Set ℕ).PairwiseDisjoint A) {n : ℕ} (hn : n ≠ 0) :
    (∏ j ∈ s, (chebPoly (2 * chebScale c j) (j + 1)).eval
      ((n.primeFactors ∩ A j).card : ℝ)) =
    ∑ d ∈ n.divisors, chebBeta c s A d := by
  rw [cheb_band_expansion _ _ _ _ hd]
  unfold chebBeta
  rw [← sum_filter]
  have hsub : ∀ t ∈ (n.primeFactors ∩ s.biUnion A).powerset, t ⊆ n.primeFactors :=
    fun _ ht => (mem_powerset.mp ht).trans inter_subset_left
  refine sum_nbij' (fun t => ∏ p ∈ t, p) Nat.primeFactors ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hdv, he, hsq⟩ := cheb_subset_divisor hn (hsub t ht)
    refine mem_filter.mpr ⟨hdv, hsq, ?_⟩
    rw [he]
    exact (mem_powerset.mp ht).trans inter_subset_right
  · intro d hdv
    obtain ⟨hdn, _, hs⟩ := mem_filter.mp hdv
    exact mem_powerset.mpr (subset_inter (Nat.primeFactors_mono (Nat.mem_divisors.mp hdn).1 hn) hs)
  · exact fun t ht => (cheb_subset_divisor hn (hsub t ht)).2.1
  · exact fun _ hdv => Nat.prod_primeFactors_of_squarefree (mem_filter.mp hdv).2.1
  · intro t ht
    rw [(cheb_subset_divisor hn (hsub t ht)).2.1]

theorem cheb_beta_one {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (s : Finset ℕ) (A : ℕ → Finset ℕ) : chebBeta c s A 1 = 1 := by
  simp only [chebBeta, squarefree_one, Nat.primeFactors_one, empty_subset, and_self, ite_true,
    empty_inter, card_empty]
  exact prod_eq_one fun j _ => cheb_coeff_zero
    (mul_pos (by norm_num) (cheb_scale_pos hc hc1 j)) (cheb_scale_length hc hc1 j)

theorem cheb_divisor_count {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun t => ∏ p ∈ t, p) ?_ ?_
  · exact fun _ ht => (cheb_subset_divisor hn (mem_powerset.mp ht)).1
  · intro u hu v hv he
    have he' := congrArg Nat.primeFactors he
    exact (cheb_subset_divisor hn (mem_powerset.mp hu)).2.1.symm.trans
      (he'.trans (cheb_subset_divisor hn (mem_powerset.mp hv)).2.1)

theorem cheb_beta_bound {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (s : Finset ℕ) (A : ℕ → Finset ℕ) (hd : (s : Set ℕ).PairwiseDisjoint A) (d : ℕ) :
    |chebBeta c s A d| ≤ (d.divisors.card : ℝ) := by
  rw [chebBeta]
  split
  · rename_i h
    have hp : (s : Set ℕ).PairwiseDisjoint (fun j => d.primeFactors ∩ A j) :=
      hd.mono fun _ => inter_subset_right
    have he : s.biUnion (fun j => d.primeFactors ∩ A j) = d.primeFactors := by
      rw [← inter_biUnion, inter_eq_left.mpr h.2]
    rw [abs_prod]
    calc
      _ ≤ ∏ j ∈ s, (2 : ℝ) ^ (d.primeFactors ∩ A j).card := by
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
        exact cheb_coeff_bound (mul_pos (by norm_num) (cheb_scale_pos hc hc1 j))
          (cheb_scale_length hc hc1 j) (cheb_scale_degree hc hc1 j) _
      _ = (2 : ℝ) ^ d.primeFactors.card := by
        rw [prod_pow_eq_pow_sum, ← card_biUnion hp, he]
      _ ≤ _ := by exact_mod_cast cheb_divisor_count h.1.ne_zero
  · rw [abs_zero]
    positivity

/-- The sharper degree budget bounds each squarefree support index by Y^(3c/4). -/
theorem cheb_beta_support_sharp {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y)
    (s : Finset ℕ) (A : ℕ → Finset ℕ) (hd : (s : Set ℕ).PairwiseDisjoint A)
    (ha : ∀ j ∈ s, ∀ p ∈ A j, (p : ℝ) ≤ Y ^ (1 / chebScale c j))
    {d : ℕ} (hn : chebBeta c s A d ≠ 0) :
    Squarefree d ∧ d.primeFactors ⊆ s.biUnion A ∧ (d : ℝ) ≤ Y ^ (3 * c / 4) := by
  rw [chebBeta] at hn
  split at hn
  · rename_i h
    refine ⟨h.1, h.2, ?_⟩
    let B := fun j => d.primeFactors ∩ A j
    have hp : (s : Set ℕ).PairwiseDisjoint B := hd.mono fun _ => inter_subset_right
    have he : s.biUnion B = d.primeFactors := by
      unfold B
      rw [← inter_biUnion, inter_eq_left.mpr h.2]
    have hy : 0 < Y := zero_lt_one.trans_le hY
    have hb := cheb_subset_budget_sharp hc hc1 s (fun j => (B j).card) (prod_ne_zero_iff.mp hn)
    calc
      (d : ℝ) = ∏ j ∈ s, ∏ p ∈ B j, (p : ℝ) := by
        rw [← prod_biUnion hp, he, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h.1]
      _ ≤ ∏ j ∈ s, Y ^ (((B j).card : ℝ) / chebScale c j) := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
        have hr : ((B j).card : ℝ) / chebScale c j =
            (1 / chebScale c j) * (B j).card := by ring
        rw [hr, Real.rpow_mul_natCast hy.le, ← prod_const]
        exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hmem =>
          ha j hj p (mem_inter.mp hmem).2
      _ ≤ Y ^ (3 * c / 4) := by
        rw [← Real.rpow_sum_of_pos hy]
        exact Real.rpow_le_rpow_of_exponent_le hY hb.le
  · exact (hn rfl).elim

/-- Nonzero support is squarefree and is short in the original real scale. -/
theorem cheb_beta_support {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y)
    (s : Finset ℕ) (A : ℕ → Finset ℕ) (hd : (s : Set ℕ).PairwiseDisjoint A)
    (ha : ∀ j ∈ s, ∀ p ∈ A j, (p : ℝ) ≤ Y ^ (1 / chebScale c j))
    {d : ℕ} (hn : chebBeta c s A d ≠ 0) :
    Squarefree d ∧ d.primeFactors ⊆ s.biUnion A ∧ (d : ℝ) ≤ Y ^ c := by
  obtain ⟨hsq, hs, hle⟩ := cheb_beta_support_sharp hc hc1 hY s A hd ha hn
  exact ⟨hsq, hs, hle.trans (Real.rpow_le_rpow_of_exponent_le hY (by linarith))⟩

/-! ## Concrete bands of prime factors -/

/-- Upper endpoint of band j. -/
def chebCut (c Y : ℝ) (j : ℕ) : ℝ := Y ^ (1 / chebScale c j)

/-- The prime band with its lower endpoint excluded and its upper endpoint included. -/
def chebBand (c Y : ℝ) (j : ℕ) : Finset ℕ :=
  (range (⌊chebCut c Y j⌋₊ + 1)).filter fun p => p.Prime ∧ chebCut c Y (j + 1) < p

theorem cheb_band_mem {c Y : ℝ} (hY : 1 ≤ Y) {p j : ℕ} :
    p ∈ chebBand c Y j ↔
      p.Prime ∧ chebCut c Y (j + 1) < p ∧ (p : ℝ) ≤ chebCut c Y j := by
  have hz : 0 ≤ chebCut c Y j := Real.rpow_nonneg (zero_le_one.trans hY) _
  rw [chebBand, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hz]
  tauto

theorem cheb_cut_antitone {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hY : 1 ≤ Y) : Antitone (chebCut c Y) := by
  have hm : Monotone (chebScale c) := monotone_nat_of_le_succ fun j => by
    rw [cheb_scale_succ]
    linarith [cheb_scale_pos hc hc1 j]
  intro i j hij
  exact Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le
    (cheb_scale_pos hc hc1 i) (hm hij))

theorem cheb_band_disjoint {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hY : 1 ≤ Y) (s : Finset ℕ) : (s : Set ℕ).PairwiseDisjoint (chebBand c Y) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨_, hi, hi'⟩ := (cheb_band_mem hY).mp hpi
  obtain ⟨_, hj, hj'⟩ := (cheb_band_mem hY).mp hpj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hi.not_ge (hj'.trans (cheb_cut_antitone hc hc1 hY (Nat.succ_le_of_lt h)))
  · exact hj.not_ge (hi'.trans (cheb_cut_antitone hc hc1 hY (Nat.succ_le_of_lt h)))

theorem cheb_cut_lt_two {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y)
    {j : ℕ} (hj : ⌈Y⌉₊ ≤ j) : chebCut c Y j < 2 := by
  have hm := cheb_scale_pos hc hc1 j
  have hy : Y ≤ (j : ℝ) := (Nat.le_ceil Y).trans (Nat.cast_le.mpr hj)
  have hj' : (j : ℝ) < (2 : ℝ) ^ j := by
    exact_mod_cast (Nat.lt_two_pow_self : j < 2 ^ j)
  have hlt : Y < (2 : ℝ) ^ chebScale c j := by
    refine (hy.trans_lt hj').trans_le ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [cheb_scale_size hc hc1 j])
  have h := Real.rpow_lt_rpow (zero_le_one.trans hY) hlt (one_div_pos.mpr hm)
  rwa [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_one_div, div_self hm.ne',
    Real.rpow_one] at h

/-- The deliberately coarse cutoff makes the infinite tail empty. -/
theorem cheb_band_empty {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y)
    {j : ℕ} (hj : ⌈Y⌉₊ ≤ j) : chebBand c Y j = ∅ := by
  have hcut := cheb_cut_lt_two hc hc1 hY hj
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨hprime, _, hle⟩ := (cheb_band_mem hY).mp hp
  exact (not_lt_of_ge (by exact_mod_cast hprime.two_le : (2 : ℝ) ≤ p)) (hle.trans_lt hcut)

/-- An integer at most Y cannot have more than 2 M_j distinct factors in band j. -/
theorem cheb_count_bound {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 < Y)
    {n : ℕ} (hn : n ≠ 0) (hnY : (n : ℝ) ≤ Y) (j : ℕ) :
    ((n.primeFactors ∩ chebBand c Y j).card : ℝ) ≤ 2 * chebScale c j := by
  let t := n.primeFactors ∩ chebBand c Y j
  have hy := zero_le_one.trans hY.le
  have hd := (cheb_subset_divisor (t := t) hn inter_subset_left).1
  have he : chebCut c Y (j + 1) ^ t.card ≤ Y := by
    calc
      _ = ∏ _ ∈ t, chebCut c Y (j + 1) := (prod_const _).symm
      _ ≤ ∏ p ∈ t, (p : ℝ) := by
        refine prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hy _) fun p hp => ?_
        exact ((cheb_band_mem hY.le).mp (mem_inter.mp hp).2).2.1.le
      _ ≤ (n : ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.mem_divisors.mp hd).1)
      _ ≤ Y := hnY
  rw [chebCut, ← Real.rpow_mul_natCast hy, mul_comm (1 / _), mul_one_div,
    cheb_scale_succ] at he
  by_contra! h
  have hlt : 1 < (t.card : ℝ) / (2 * chebScale c j) :=
    (one_lt_div (mul_pos (by norm_num) (cheb_scale_pos hc hc1 j))).mpr h
  exact (Real.rpow_lt_rpow_of_exponent_lt hY hlt).not_ge
    (he.trans_eq (Real.rpow_one _).symm)

/-- The product from index i onward. Every band past this cutoff is empty. -/
def chebShort (c Y : ℝ) (i n : ℕ) : ℝ :=
  ∏ j ∈ Ico i ⌈Y⌉₊, (chebPoly (2 * chebScale c j) (j + 1)).eval
    ((n.primeFactors ∩ chebBand c Y j).card : ℝ)

/-- The single coefficient sequence shared by every input n. -/
def chebShortBeta (c Y : ℝ) (i : ℕ) : ℕ → ℝ :=
  chebBeta c (Ico i ⌈Y⌉₊) (chebBand c Y)

/-- The concrete coefficients satisfy the stronger support bound for every starting band. -/
theorem cheb_short_support_sharp {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y)
    (i : ℕ) {d : ℕ} (hn : chebShortBeta c Y i d ≠ 0) :
    (d : ℝ) ≤ Y ^ (3 * c / 4) :=
  (cheb_beta_support_sharp hc hc1 hY _ _ (cheb_band_disjoint hc hc1 hY (Ico i ⌈Y⌉₊))
    (fun _ _ _ hp => ((cheb_band_mem hY).mp hp).2.2) hn).2.2

/-- At the upper endpoint Y = 2X the support fits inside X^c as soon as X ≥ 8. -/
theorem cheb_short_support_dyadic {c X : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hX : 8 ≤ X)
    (i : ℕ) {d : ℕ} (hn : chebShortBeta c (2 * X) i d ≠ 0) :
    (d : ℝ) ≤ X ^ c := by
  have hx : 0 < X := by linarith
  have hpow : (2 * X) ^ (3 : ℕ) ≤ X ^ (4 : ℕ) := by
    rw [mul_pow, pow_succ X 3, mul_comm (X ^ 3) X]
    exact mul_le_mul_of_nonneg_right (by norm_num; exact hX) (by positivity)
  apply (cheb_short_support_sharp hc hc1 (by linarith : 1 ≤ 2 * X) i hn).trans
  have h := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ c / 4)
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul hx.le] at h
  norm_num at h
  ring_nf at h ⊢
  exact h

/-- The short squarefree divisor expansion, with uniform bounds on every coefficient. -/
theorem cheb_short_expansion {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y) (i : ℕ) :
    (∀ n : ℕ, n ≠ 0 → chebShort c Y i n = ∑ d ∈ n.divisors, chebShortBeta c Y i d) ∧
    chebShortBeta c Y i 1 = 1 ∧
    (∀ d : ℕ, |chebShortBeta c Y i d| ≤ (d.divisors.card : ℝ)) ∧
    ∀ d : ℕ, chebShortBeta c Y i d ≠ 0 →
      (d : ℝ) ≤ Y ^ c ∧ Squarefree d ∧
      ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Y ^ (1 / chebScale c i) := by
  have hd := cheb_band_disjoint hc hc1 hY (Ico i ⌈Y⌉₊)
  refine ⟨fun _ hn => cheb_divisor_expansion c _ _ hd hn, cheb_beta_one hc hc1 _ _,
    cheb_beta_bound hc hc1 _ _ hd, ?_⟩
  intro d hn
  obtain ⟨hsq, hs, hle⟩ := cheb_beta_support hc hc1 hY _ _ hd
    (fun _ _ _ hp => ((cheb_band_mem hY).mp hp).2.2) hn
  refine ⟨hle, hsq, ?_⟩
  intro p hp hpd
  have hm := hs ((Nat.mem_primeFactors_of_ne_zero hsq.ne_zero).mpr ⟨hp, hpd⟩)
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hm
  exact ((cheb_band_mem hY).mp hpj).2.2.trans
    (cheb_cut_antitone hc hc1 hY (mem_Ico.mp hj).1)

theorem cheb_short_bounds {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 < Y)
    (i : ℕ) {n : ℕ} (hn : n ≠ 0) (hnY : (n : ℝ) ≤ Y) :
    0 ≤ chebShort c Y i n ∧ chebShort c Y i n ≤ 1 := by
  unfold chebShort
  constructor
  · exact prod_nonneg fun _ _ => cheb_poly_nonneg _ _ _
  · refine prod_le_one₀ (fun _ _ => cheb_poly_nonneg _ _ _) fun j _ => ?_
    exact cheb_poly_le_one (mul_pos (by norm_num) (cheb_scale_pos hc hc1 j))
      (cheb_scale_length hc hc1 j) (Nat.cast_nonneg _) (cheb_count_bound hc hc1 hY hn hnY j)

/-- A nonzero weight excludes every intermediate factor count in every band. -/
theorem cheb_short_gap {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y)
    {i n : ℕ} (hn : chebShort c Y i n ≠ 0) {j : ℕ} (hj : i ≤ j) :
    (n.primeFactors ∩ chebBand c Y j).card = 0 ∨
      j + 2 ≤ (n.primeFactors ∩ chebBand c Y j).card := by
  by_cases ht : j < ⌈Y⌉₊
  · have hh := prod_ne_zero_iff.mp hn j (mem_Ico.mpr ⟨hj, ht⟩)
    by_contra! h
    exact hh (cheb_poly_root _ (Nat.pos_of_ne_zero h.1) (Nat.le_of_lt_succ h.2))
  · rw [cheb_band_empty hc hc1 hY (le_of_not_gt ht), inter_empty, card_empty]
    exact Or.inl rfl

/-- An integer with no prime factors up to the initial cutoff has weight one. -/
theorem cheb_short_rough {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y)
    {i n : ℕ} (hr : ∀ p ∈ n.primeFactors, chebCut c Y i < p) :
    chebShort c Y i n = 1 := by
  refine prod_eq_one fun j hj => ?_
  have hem : n.primeFactors ∩ chebBand c Y j = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hpn, hpj⟩ := mem_inter.mp hp
    exact (hr p hpn).not_ge (((cheb_band_mem hY).mp hpj).2.2.trans
      (cheb_cut_antitone hc hc1 hY (mem_Ico.mp hj).1))
  rw [hem, card_empty, Nat.cast_zero]
  exact cheb_poly_one (mul_pos (by norm_num) (cheb_scale_pos hc hc1 j))
    (cheb_scale_length hc hc1 j)

/-- At a prime the weight is exactly the indicator of the open upper tail. -/
theorem cheb_short_prime {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y)
    (i : ℕ) {p : ℕ} (hp : p.Prime) :
    chebShort c Y i p = if chebCut c Y i < p then 1 else 0 := by
  split
  · rename_i h
    refine cheb_short_rough hc hc1 hY ?_
    simpa only [hp.primeFactors, mem_singleton, forall_eq] using h
  · rename_i h
    by_contra hn
    have hprop : ∀ j, i ≤ j → (p : ℝ) ≤ chebCut c Y j := by
      intro j hij
      induction j, hij using Nat.le_induction with
      | base => exact le_of_not_gt h
      | succ j hj ih =>
        by_contra! ht
        have hm := (cheb_band_mem hY).mpr ⟨hp, ht, ih⟩
        have hg := cheb_short_gap hc hc1 hY hn hj
        rw [hp.primeFactors, inter_eq_left.mpr (singleton_subset_iff.mpr hm), card_singleton] at hg
        omega
    have ht := cheb_cut_lt_two hc hc1 hY (le_max_right i ⌈Y⌉₊)
    have hge : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact ht.not_ge (hge.trans (hprop _ (le_max_left _ _)))

end
end Goldbach
