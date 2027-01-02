module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Log

/-!
# Testing only whether a column vanishes

The integer tests below use a single growth scale. No count of zero columns is required.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

def everyColumnHit (X m : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ X/m → Odd d → Squarefree d →
    ∃ t : ℕ, X < t ∧ t ≤ 2*X ∧ Odd t ∧ Squarefree t ∧ d ∣ t

def integerMargin (B n : ℕ) := n * (Nat.log B n + 1)^5

def leftEdge (B n : ℕ) :=
  let q := n^2 - integerMargin B n
  (q+1)^(q^2) / q^(q^2)

def rightEdge (B n : ℕ) :=
  let q := n^2 + integerMargin B n
  (q+1)^(q^2) / q^(q^2)

def singleTest (B : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → everyColumnHit (leftEdge B n) (n^2)

def twoRanges (B : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ X : ℕ, 1 ≤ X →
    (X ≤ leftEdge B n → everyColumnHit X (n^2)) ∧
    (rightEdge B n ≤ X → ¬ everyColumnHit X (n^2))

def singleTestStatement : Prop :=
  ∀ B : ℕ, 2 ≤ B → (singleTest B ↔ RiemannHypothesis)

def twoRangesStatement : Prop :=
  ∀ B : ℕ, 2 ≤ B → (twoRanges B ↔ RiemannHypothesis)

/-- A finite range of indices with no assumption on zeta.
For each such index the upper range of X is unbounded. -/
def finiteBinaryStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 21701388 → ∀ X : ℕ, 1 ≤ X →
    (X ≤ leftEdge 2 n → everyColumnHit X (n^2)) ∧
    (rightEdge 2 n ≤ X → ¬ everyColumnHit X (n^2))

end
end Goldbach
