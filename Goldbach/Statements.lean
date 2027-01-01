module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Three statements with Mathlib imports only

These formulations use a real cutoff inside the actual divisor set,
explicit interval tests and ordinary quantifiers. They can be read and
elaborated without any code from the project. The bridges in a separate
module relate them to the internal definitions.
-/

@[expose] public section

open Finset Real
open scoped Classical
namespace Goldbach
noncomputable section

/-- Exact divisor sums on a dyadic interval, Theorem 2. -/
def rankStatement : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ c : ℕ → ℝ,
    (∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Odd n → Squarefree n →
      (∑ d ∈ n.divisors with (Nat.cast d : ℝ) ≤ X ^ γ, c d) = 0) →
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X ^ γ → Odd d → Squarefree d → c d = 0

/-- The cost of bounded divisor sums, Theorem 2 (uniform gap).
Products of distinct odd primes are counted once, via their product. -/
def gapStatement : Prop :=
  ∀ α M : ℝ, 0 < α → α < 1 / 2 → 0 < M → ∀ h : ℕ, 1 ≤ h →
    ∃ ε X₀ : ℝ, 0 < ε ∧ ∀ X : ℝ, X₀ ≤ X → ∀ F c : ℕ → ℝ,
    let S := (range (⌊2 * X⌋₊ + 1)).filter fun n : ℕ =>
      X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧ Odd n ∧ Squarefree n
    (∀ n ∈ S, 0 ≤ F n ∧ F n ≤ 1 ∧ (n.Prime → F n = 1)) →
    (log X / X) * (∑ n ∈ S with (∃ p q : ℕ,
      2 < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ n = p * q), F n) ≤ M →
    (log X / X) * (∑ n ∈ S, |F n - ∑ d ∈ n.divisors with (Nat.cast d : ℝ) ≤ X ^ α, c d|) < ε →
    ∀ A : Finset ℝ, A.Nonempty → A.card ≤ h →
      ε ≤ (log X / X) * (S.filter fun n => ∀ a ∈ A, ε ≤ |F n - a|).card

/-- Integer left inversion on any fixed multiplicative interval (X,C X].
The row combination for d is chosen before the column e is tested. -/
def integerInverseStatement : Prop :=
  ∀ γ C : ℝ, 0 < γ → γ < 1 → 1 < C → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    let S := (range (⌊C * X⌋₊ + 1)).filter fun n : ℕ =>
      X < (n : ℝ) ∧ (n : ℝ) ≤ C * X ∧ Odd n ∧ Squarefree n
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X ^ γ → Odd d → Squarefree d →
      ∃ c : ℕ → ℤ, ∀ e : ℕ, 1 ≤ e → (e : ℝ) ≤ X ^ γ → Odd e → Squarefree e →
        (∑ n ∈ S with e ∣ n, c n) = if d = e then 1 else 0

end
end Goldbach
