module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Two-valued approximation on a prime-sized grid

This is the finite difference step of the indicator obstruction in
the companion paper. The grid includes both endpoints.
-/

@[expose] public section

open Finset Polynomial
namespace Goldbach
noncomputable section

def gridCoeff (l k : ℕ) : ℤ := (-1 : ℤ) ^ (l - k) * l.choose k

theorem prime_grid_pascal {l : ℕ} (hp : (l + 1).Prime) {k : ℕ} (hk : k ≤ l) :
    (-1 : ZMod (l + 1)) ^ k * l.choose k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz := (ZMod.natCast_eq_zero_iff _ (l + 1)).mpr
      (hp.dvd_choose_self (k := k.succ) (by omega) (by omega))
    rw [Nat.choose_succ_succ, Nat.cast_add] at hz
    have hg : (l.choose k.succ : ZMod (l + 1)) = -(l.choose k : ZMod (l + 1)) :=
      neg_eq_of_add_eq_zero_right hz |>.symm
    rw [pow_succ, hg, mul_assoc, neg_mul_neg, one_mul]
    exact ih (by omega)

theorem gridCoeff_mod {l k : ℕ} (hp : (l + 1).Prime) (hk : k ≤ l) :
    (gridCoeff l k : ZMod (l + 1)) = 1 := by
  have h := prime_grid_pascal hp (Nat.sub_le l k)
  rw [Nat.choose_symm hk] at h
  simpa only [gridCoeff, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast] using h

theorem gridCoeff_annihilates {l : ℕ} {H : ℝ[X]} (h : H.natDegree < l) :
    ∑ k ∈ range (l + 1), (gridCoeff l k : ℝ) * H.eval (k : ℝ) = 0 := by
  have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h) 0
  rw [fwdDiff_iter_eq_sum_shift] at hz
  simpa only [gridCoeff, Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul] using hz

theorem gridCoeff_abs (l k : ℕ) :
    |(gridCoeff l k : ℝ)| = (l.choose k : ℝ) := by
  simp [gridCoeff, abs_mul]


/-- The tolerance makes an integer alternating sum strictly smaller than one. -/
theorem grid_integer_vanishes {l : ℕ} {H : ℝ[X]} (h : H.natDegree < l)
    {b : ℕ → ℕ} (he : ∀ k ≤ l, |H.eval (k : ℝ) - b k| < 1 / (2 : ℝ)^l) :
    ∑ k ∈ range (l + 1), gridCoeff l k * (b k : ℤ) = 0 := by
  let z := ∑ k ∈ range (l + 1), gridCoeff l k * (b k : ℤ)
  have hz : |(z : ℝ)| < 1 := by
    have hb : ∑ k ∈ range (l + 1), (l.choose k : ℝ) = (2 : ℝ)^l := by
      exact_mod_cast Nat.sum_range_choose l
    calc
      _ = |∑ k ∈ range (l + 1), (gridCoeff l k : ℝ) * ((b k : ℝ) - H.eval (k : ℝ))| := by
        simp only [mul_sub, sum_sub_distrib, gridCoeff_annihilates h, sub_zero,
          z, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      _ ≤ _ := abs_sum_le_sum_abs _ _
      _ < ∑ k ∈ range (l + 1), (l.choose k : ℝ) * (1 / (2 : ℝ)^l) := by
        apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
        intro k hk
        have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
        rw [abs_mul, gridCoeff_abs, abs_sub_comm]
        exact mul_lt_mul_of_pos_left (he k hk') (by exact_mod_cast Nat.choose_pos hk')
      _ = _ := by rw [← sum_mul, hb, mul_one_div, div_self (by positivity)]
  have hz' : |z| < 1 := by exact_mod_cast hz
  change z = 0
  rw [abs_lt] at hz'
  omega

theorem prime_grid_dvd {l : ℕ} (hp : (l + 1).Prime) {b : ℕ → ℕ}
    (hz : ∑ k ∈ range (l + 1), gridCoeff l k * (b k : ℤ) = 0) :
    l + 1 ∣ ∑ k ∈ range (l + 1), b k := by
  have hcast := congrArg (fun n : ℤ => (n : ZMod (l+1))) hz
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] at hcast
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  refine Eq.trans (sum_congr rfl ?_) hcast
  intro k hk
  rw [gridCoeff_mod hp (Nat.le_of_lt_succ (mem_range.mp hk)), one_mul]

theorem grid_bits_constant {l : ℕ} {b : ℕ → ℕ} (hb : ∀ k ≤ l, b k ≤ 1)
    (hd : l + 1 ∣ ∑ k ∈ range (l + 1), b k) :
    (∀ k ≤ l, b k = 0) ∨ (∀ k ≤ l, b k = 1) := by
  have hle : ∀ k ∈ range (l + 1), b k ≤ 1 :=
    fun k hk => hb k (Nat.le_of_lt_succ (mem_range.mp hk))
  have hc : (∑ _k ∈ range (l + 1), 1 : ℕ) = l + 1 := by simp
  rcases lt_or_eq_of_le (sum_le_sum hle) with hlt | heq
  · rw [hc] at hlt
    have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => Nat.zero_le (b k))).mp
      (Nat.eq_zero_of_dvd_of_lt hd hlt)
    exact Or.inl fun k hk => hz k (mem_range.mpr (by omega))
  · exact Or.inr fun k hk => (sum_eq_sum_iff_of_le hle).mp heq k (mem_range.mpr (by omega))

/-- A real polynomial of degree below l cannot approximate a nonconstant
bit pattern this closely on 0, ..., l when l+1 is prime. -/
theorem prime_grid_rigidity {l : ℕ} (hp : (l + 1).Prime)
    {H : ℝ[X]} (h : H.natDegree < l) {b : ℕ → ℕ} (hb : ∀ k ≤ l, b k ≤ 1)
    (he : ∀ k ≤ l, |H.eval (k : ℝ) - b k| < 1 / (2 : ℝ)^l) :
    (∀ k ≤ l, b k = 0) ∨ (∀ k ≤ l, b k = 1) := by
  exact grid_bits_constant hb (prime_grid_dvd hp (grid_integer_vanishes h he))

end
end Goldbach
