module

public import Goldbach.DivisorCube
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Indicator weights on the odd squarefree part of a real dyadic interval

The divisor sum is defined for every natural number, using the same
coefficient vector throughout the interval. Its cutoff is a natural number.
-/

@[expose] public section

open Finset Real
open scoped Classical
namespace Goldbach
noncomputable section

def oddFree (X : ℝ) : Finset ℕ :=
  (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun n => Odd n ∧ Squarefree n

def smallFree (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊√X⌋₊).filter fun n => Odd n ∧ Squarefree n

def semiFree (X : ℝ) : Finset ℕ :=
  (oddFree X).filter fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p * q = n

def IsPrimeCover (X : ℝ) (F : ℕ → ℝ) : Prop :=
  (∀ n ∈ oddFree X, F n = 0 ∨ F n = 1) ∧ (∀ p ∈ oddFree X, p.Prime → F p = 1)

def approxError (X : ℝ) (c : ℕ → ℝ) (D : ℕ) (F : ℕ → ℝ) : ℝ :=
  log X / X * ∑ n ∈ oddFree X, |F n - divisorSum c D n|

def semiMass (X : ℝ) (F : ℕ → ℝ) : ℝ := log X / X * ∑ n ∈ semiFree X, F n

def bitDist (x : ℝ) : ℝ := min |x| |x - 1|

theorem mem_oddFree {X : ℝ} {m : ℕ} (hx : 0 < X) :
    m ∈ oddFree X ↔ X < m ∧ (m : ℝ) ≤ 2 * X ∧ Odd m ∧ Squarefree m := by
  rw [oddFree, mem_filter, mem_Ioc, Nat.floor_lt hx.le,
    Nat.le_floor_iff (show 0 ≤ 2 * X by positivity), and_assoc]

theorem mem_smallFree {X : ℝ} {m : ℕ} :
    m ∈ smallFree X ↔ 1 ≤ m ∧ (m : ℝ) ≤ √X ∧ Odd m ∧ Squarefree m := by
  rw [smallFree, mem_filter, mem_Icc, Nat.le_floor_iff (sqrt_nonneg _), and_assoc]

theorem bitDist_nonneg (x : ℝ) : 0 ≤ bitDist x := le_min (abs_nonneg _) (abs_nonneg _)

end
end Goldbach
