module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# The numerical part of the integer-grid estimate

The Chebyshev comparison and the continuous oscillation estimate are
inputs here. The loss saved beyond the first derivative bound and the
constants in the subsequent band calculation are checked separately.
-/

@[expose] public section

open Finset Real
namespace Goldbach
noncomputable section

/-- The range of rescaled second derivatives in the two degree regimes. -/
theorem grid_saving {x κ : ℝ}
    (h : (3/4 ≤ κ ∧ x ≤ 3/10) ∨ (8/9 ≤ κ ∧ x ≤ 9/10)) :
    7/50 ≤ κ * (1/3 - 19*x/90 + (7/50)*x^2/6) := by
  have dec (b : ℝ) (hb : x ≤ b) (hb' : b ≤ 9/10) :
      1/3 - 19*b/90 + (7/50)*b^2/6 ≤
        1/3 - 19*x/90 + (7/50)*x^2/6 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb)
        (show 0 ≤ 19/90 - (7/300)*(b+x) by linarith)]
  rcases h with ⟨hk,hs⟩ | ⟨hk,hs⟩
  · exact le_trans (by norm_num) (mul_le_mul hk (dec _ hs (by norm_num))
        (by norm_num) (by linarith))
  · exact le_trans (by norm_num) (mul_le_mul hk (dec _ hs le_rfl)
        (by norm_num) (by linarith))

/-- From the two analytic inequalities for a polynomial on the real
interval to the difference bound for its grid approximation. -/
theorem grid_drop_from_bounds {x y κ M E z : ℝ}
    (hx : 0 ≤ x) (hy : x ≤ y)
    (hr : (3/4 ≤ κ ∧ x ≤ 3/10) ∨ (8/9 ≤ κ ∧ x ≤ 9/10))
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hz : z ≤ 1)
    (osc : M ≤ 1 + 2*E + κ*x^2*M/6)
    (cheb : y < 6/5 → z ≤ M*y*(1 - κ*y*(1/3 - 2*y/45)) + 2*E) :
    z ≤ y*(1 - (7/50)*x)*(1+2*E) + 2*E := by
  have x9 : x ≤ 9/10 := by rcases hr with h|h <;> linarith
  have k0 : 0 ≤ κ := by rcases hr with h|h <;> linarith
  have h0 : 0 ≤ y := hx.trans hy
  have nr : 0 ≤ 1 - (7/50)*x := by linarith
  have co : 0 ≤ y*(1 - (7/50)*x) := mul_nonneg h0 nr
  by_cases hy' : y < 6/5
  · have inc : x*(1/3 - 2*x/45) ≤ y*(1/3 - 2*y/45) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hy)
        (show 0 ≤ 1/3 - 2*(x+y)/45 by linarith)]
    have saving := mul_le_mul_of_nonneg_left (grid_saving hr) hx
    have comp : 1 - κ*y*(1/3 - 2*y/45) ≤ (1 - (7/50)*x)*(1-κ*x^2/6) := by
      linarith only [saving, mul_le_mul_of_nonneg_left inc k0]
    have os : (1-κ*x^2/6)*M ≤ 1 + 2*E := by linarith only [osc]
    linarith only [cheb hy', mul_le_mul_of_nonneg_left comp (mul_nonneg hM h0),
        mul_le_mul_of_nonneg_left os co]
  · have h1 : 1 ≤ y*(1 - (7/50)*x) := by
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt hy') nr, x9]
    linarith only [hz, h1, hE, mul_nonneg co hE]

/-- The lower envelope obtained after truncating the product at five
times the length exponent. -/
theorem band_grid_range {a t R : ℝ} (ha : 0 < a) (ha' : a ≤ 1/14)
    (ht : 2*a^2 ≤ t) (ht' : t ≤ a) (hr : R ≤ 5*a) :
    499/1000 < 1 - 101*a/100 - R - (10001/10000)*t ∧
    (10001/10000)*a^2 / (t*(1 - 101*a/100 - R - (10001/10000)*t)) < 9/10 ∧
    (t ≤ a/2 → 4*(10001/10000)*t/(499/1000) < 3/10) := by
  have h0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h : 499/1000 < 1 - 101*a/100 - R - (10001/10000)*t := by linarith
  refine ⟨h, ?_, fun h₂ => by linarith⟩
  have hδ : 0 < 1 - 101*a/100 - R - (10001/10000)*t := by linarith
  apply (div_lt_iff₀ (mul_pos h0 hδ)).mpr
  have ha2 : a^2 ≤ (1/14 : ℝ)^2 := pow_le_pow_left₀ ha.le ha' _
  have hmin : 557/1000 < 1 - 101*a/100 - R - (10001/10000)*(2*a^2) := by
    linarith
  have hstep := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 1 - 101*a/100 - R - (10001/10000)*(t + 2*a^2) by linarith)
  linarith only [hstep, mul_lt_mul_of_pos_left hmin (sq_pos_of_pos ha),
    sq_pos_of_pos ha]

end
end Goldbach
