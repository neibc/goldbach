module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two-variable divisor tests on a fixed reflection

These statements only import Mathlib. The costs use an arbitrary real table whose top-left entry is one.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

abbrev PairIndex := ℕ × ℕ

def jointValue (K : Finset PairIndex) (c : PairIndex → ℝ) (x : PairIndex) : ℝ :=
  ∑ k ∈ K, if k.1 ∣ x.1 ∧ k.2 ∣ x.2 then c k else 0

def divisorMoment (S : Finset PairIndex) (w : PairIndex → ℝ) (k : PairIndex) : ℝ :=
  ∑ x ∈ S, if k.1 ∣ x.1 ∧ k.2 ∣ x.2 then w x else 0

/-- Removing a net mass t, preserving all nonconstant divisor sums. -/
def preservesMoments (S K : Finset PairIndex) (t : ℝ) (w : PairIndex → ℝ) : Prop :=
  (∀ x ∈ S, 0 ≤ w x) ∧ (∑ x ∈ S, w x) + t = S.card ∧
  ∀ k ∈ K, k ≠ (1,1) → divisorMoment S w k = divisorMoment S (fun _ => 1) k

def jointMomentsStatement : Prop :=
  ∀ S K : Finset PairIndex, (1,1) ∈ K → ∀ t : ℝ, 0 ≤ t →
    ((∀ c : PairIndex → ℝ, c (1,1) = 1 → (∀ x ∈ S, 0 ≤ jointValue K c x) →
        t ≤ ∑ x ∈ S, jointValue K c x) ↔
     ∃ w : PairIndex → ℝ, preservesMoments S K t w)

def jointMinimumStatement : Prop :=
  ∀ S K : Finset PairIndex, (1,1) ∈ K →
    ∃ c w : PairIndex → ℝ, c (1,1) = 1 ∧ (∀ x ∈ S, 0 ≤ jointValue K c x) ∧
      preservesMoments S K (∑ x ∈ S, jointValue K c x) w

def compositeCells (S : Finset PairIndex) :=
  S.filter (fun x => ¬x.1.Prime ∧ ¬x.2.Prime)

def primeCells (S : Finset PairIndex) :=
  S.filter (fun x => x.1.Prime ∧ x.2.Prime)

def jointEstimate (S K : Finset PairIndex) (c : PairIndex → ℝ) : ℝ :=
  ∑ x ∈ S, ((if x.2.Prime then jointValue K c (x.1,1) else 0) +
    (if x.1.Prime then jointValue K c (1,x.2) else 0) - jointValue K c x)

/-- Only the composite-composite cells must have nonnegative values. -/
def jointReflectionStatement : Prop :=
  ∀ (N : ℕ) (S K : Finset PairIndex), (1,1) ∈ K →
    (∀ x ∈ S, x.1 + x.2 = N ∧ 2 ≤ x.1 ∧ 2 ≤ x.2) →
    (∀ k ∈ K, 1 ≤ k.1 ∧ 1 ≤ k.2 ∧ ∀ x ∈ S, k.1 < x.1 ∧ k.2 < x.2) →
    ∀ c : PairIndex → ℝ, c (1,1) = 1 → (∀ x ∈ compositeCells S, 0 ≤ jointValue K c x) →
      jointEstimate S K c + (∑ x ∈ compositeCells S, jointValue K c x) =
        ((primeCells S).card:ℝ) ∧
      (0 < jointEstimate S K c → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N)

end
end Goldbach
