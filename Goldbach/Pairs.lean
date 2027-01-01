module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Weighted ordered pairs
All predicates use ordinary natural numbers and actual primality.
-/

@[expose] public section

open Finset Real
open scoped Classical
namespace Goldbach
noncomputable section

def primeLog (n : ℕ) : ℝ := if n.Prime then log n else 0

def ratio (z : ℕ × ℕ) : ℝ := (z.1 : ℝ) / (z.1 + (z.2 : ℝ))

/-- Ordered positive pairs of sum N with relatively prime components. -/
def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun z => z.1 + z.2 = N ∧ z.1.Coprime z.2)

def targets (X : ℕ) : Finset ℕ := (Ioc X (2 * X)).filter Even

def summand (w : ℝ → ℝ) (U V : ℕ → ℝ) (z : ℕ × ℕ) : ℝ :=
  w (ratio z) * U z.1 * V z.2

def corr (w : ℝ → ℝ) (U V : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ z ∈ pairs N, summand w U V z

def primeMass (w : ℝ → ℝ) (N : ℕ) : ℝ :=
  corr w primeLog primeLog N

def active (w : ℝ → ℝ) (U : ℕ → ℝ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (pairs N).filter fun z => summand w U U z ≠ 0

def cost (w : ℝ → ℝ) (U : ℕ → ℝ) (N : ℕ) : ℝ :=
  ((active w U N).card : ℝ)

def compositeOnly (U : ℕ → ℝ) : Prop :=
  ∀ n, U n ≠ 0 → 2 ≤ n ∧ ¬ n.Prime ∧ Squarefree n

theorem mem_pairs {N p q : ℕ} :
    (p, q) ∈ pairs N ↔ 1 ≤ p ∧ 1 ≤ q ∧ p + q = N ∧ p.Coprime q := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hp, _⟩, hq, _⟩, h⟩
    exact ⟨hp, hq, h⟩
  · rintro ⟨hp, hq, h, cop⟩
    exact ⟨⟨⟨hp, by omega⟩, hq, by omega⟩, h, cop⟩

theorem card_targets (X : ℕ) : (targets X).card ≤ X := by
  have h := card_filter_le (Ioc X (2 * X)) Even
  rw [Nat.card_Ioc] at h
  exact h.trans (by omega)

theorem primeLog_nonneg (p : ℕ) : 0 ≤ primeLog p := by
  by_cases hp : p.Prime
  · simp only [primeLog, hp, ↓reduceIte]
    exact log_nonneg (by exact_mod_cast hp.one_le)
  · simp [primeLog, hp]

theorem prime_summand_nonneg {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) (z : ℕ × ℕ) :
    0 ≤ summand w primeLog primeLog z :=
  mul_nonneg (mul_nonneg (hw _) (primeLog_nonneg _)) (primeLog_nonneg _)

theorem primeMass_pos_gives_pair {w : ℝ → ℝ} {N : ℕ} (h : 0 < primeMass w N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨⟨p,q⟩, hz, he⟩ :=
    exists_ne_zero_of_sum_ne_zero (s := pairs N) (f := summand w primeLog primeLog) h.ne'
  refine ⟨p, q, ?_, ?_, (mem_pairs.mp hz).2.2.1⟩
  · by_contra hp
    simp [summand, primeLog, hp] at he
  · by_contra hq
    simp [summand, primeLog, hq] at he

theorem corr_eq_sum_active (w : ℝ → ℝ) (U : ℕ → ℝ) (N : ℕ) :
    corr w U U N = ∑ z ∈ active w U N, summand w U U z := by
  unfold corr active
  rw [sum_filter]
  exact sum_congr rfl fun z _ => by simp

/-- Any bounded weight needs enough nonzero summands. -/
theorem corr_cost_bound {w : ℝ → ℝ} {U : ℕ → ℝ} {X N : ℕ} {B : ℝ}
    (hw : ∀ t, |w t| ≤ B) (hU : ∀ n, |U n| ≤ log n) (hN : N ≤ 2 * X) :
    |corr w U U N| ≤ cost w U N * (B * log (2 * X : ℝ) ^ 2) := by
  rw [corr_eq_sum_active]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∀ m : ℕ, 1 ≤ m → m ≤ N → |U m| ≤ log (2 * X : ℝ) := by
    intro m hm hn
    exact (hU m).trans (log_le_log (by exact_mod_cast (show 0 < m by omega))
      (by exact_mod_cast hn.trans hN))
  have hB := (abs_nonneg _).trans (hw 0)
  calc
    _ ≤ ∑ _z ∈ active w U N, (B * log (2 * X : ℝ) ^ 2) := by
        apply sum_le_sum
        rintro ⟨p,q⟩ hz
        obtain ⟨jp,jq,he,_⟩ := mem_pairs.mp (mem_filter.mp hz).1
        have hp := hle p jp (by omega)
        have hq := hle q jq (by omega)
        rw [summand, abs_mul, abs_mul, sq, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (hw _) hp (abs_nonneg _) hB)
          hq (abs_nonneg _) (mul_nonneg hB ((abs_nonneg _).trans hp))
    _ = _ := by rw [sum_const, nsmul_eq_mul, cost]

end
end Goldbach
