module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Data.Nat.Squarefree

/-!
# Critical columns and the Riemann hypothesis

All statements here import Mathlib alone. The last test is a
sentence in natural numbers with finite sets of possible divisors.
For each fixed k the test must hold at every sufficiently large index.
-/

@[expose] public section

open Finset Real
open scoped Classical
namespace Goldbach
noncomputable section

def emptyColumnsAt (X C Y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X/Y⌋₊).filter fun d : ℕ =>
    Odd d ∧ Squarefree d ∧
    ¬∃ n : ℕ, X < (n : ℝ) ∧ (n : ℝ) ≤ C*X ∧ Odd n ∧ Squarefree n ∧ d ∣ n

/-- Square-root precision for the logarithmic count, with an additional
upper bound that detects eventual absence. -/
def criticalLawStatement : Prop :=
  ∀ C ε : ℝ, 1 < C → 0 < ε → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ X : ℝ, 0 < X → log X ≤ (C-1)*Y →
      let Z := emptyColumnsAt X C Y
      let w := log X - sInf ((fun u => Chebyshev.psi (C*u) - Chebyshev.psi u) ''
        Set.Ici Y) - √Y
      |log (1+(Z.card : ℝ)) - max w 0| ≤ ε*√Y ∧
      (Z.card : ℝ) ≤ exp (w + ε*√Y) ∧ (w < -(ε*√Y) → Z = ∅)

/-- Only dyadic samples whose exponents are squares. -/
def sparseBound (C b : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let Y := log 2/(C-1) * (n:ℝ)^2
    let Z := emptyColumnsAt (2^(n^2)) C Y
    log (1+(Z.card : ℝ)) ≤ K * Y^b

def sparseDeficitStatement : Prop :=
  ∀ C b : ℝ, 1 < C → 1/2 ≤ b → b < 1 →
    (sparseBound C b ↔ ∃ K : ℝ, 0 ≤ K ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      (C-1)*x - (Chebyshev.psi (C*x) - Chebyshev.psi x) ≤ K * x^b)

def sparseRHStatement : Prop :=
  ∀ C : ℝ, 1 < C → (∀ b : ℝ, 1/2 < b → b < 1 → sparseBound C b) → RiemannHypothesis

/-- No real logarithm, real exponent, or limiting operation occurs in
the arithmetic test. Both divisions are integer divisions. -/
def arithmeticTest : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let m := n^2
    let X := (m+1)^(m^2) / m^(m^2)
    let Z := (Icc 1 (X/m)).filter fun d : ℕ =>
      Odd d ∧ Squarefree d ∧
      ¬∃ t ∈ Ioc X (2*X), Odd t ∧ Squarefree t ∧ d ∣ t
    ∃ a : ℕ, 1 + Z.card ≤ 2^a ∧ a^k ≤ n^(k+1)

def arithmeticEquivalenceStatement : Prop :=
  arithmeticTest ↔ ∀ b : ℝ, 1/2 < b → b < 1 → sparseBound 2 b

def arithmeticRHStatement : Prop := arithmeticTest → RiemannHypothesis

/-- Power-loss version of the von Koch estimate with a common lower cutoff. -/
def vonKochPowerStatement : Prop :=
  RiemannHypothesis ↔ ∀ a : ℝ, 1/2 < a → a < 1 →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ K * x^a

def sparseIffRHStatement : Prop :=
  ∀ C : ℝ, 1 < C → ((∀ b : ℝ, 1/2 < b → b < 1 → sparseBound C b) ↔ RiemannHypothesis)

def arithmeticIffRHStatement : Prop := arithmeticTest ↔ RiemannHypothesis

/-- The count law holds simultaneously for every positive X. -/
def uniformLawStatement : Prop :=
  ∀ C ε : ℝ, 1 < C → 0 < ε → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ X : ℝ, 0 < X →
      let Z := emptyColumnsAt X C Y
      let w := log X - sInf ((fun u => Chebyshev.psi (C*u) - Chebyshev.psi u) ''
        Set.Ici Y) - √Y
      |log (1+(Z.card : ℝ)) - max w 0| ≤ ε*√Y ∧
      (Z.card : ℝ) ≤ exp (w + ε*√Y) ∧ (w < -(ε*√Y) → Z = ∅)

end
end Goldbach
