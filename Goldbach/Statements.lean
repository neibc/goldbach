module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Seven statements with Mathlib imports only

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

/-- The transition in the number of zero columns at a logarithmic cutoff.
A column d is counted exactly when it is odd, squarefree, in range and
there is no allowed row n divisible by d. Taking β = 0 detects the two
strict sides of the transition. No assertion of independence of the
nonzero columns is made. -/
def zeroColumnStatement : Prop :=
  ∀ C c : ℝ, 1 < C → 0 < c → ∀ β : ℝ, 0 ≤ β →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    let Z := (Icc 1 ⌊X / (c * log X)⌋₊).filter fun d : ℕ =>
      Odd d ∧ Squarefree d ∧
      ¬∃ n : ℕ, X < (n : ℝ) ∧ (n : ℝ) ≤ C * X ∧ Odd n ∧ Squarefree n ∧ d ∣ n
    (β < 1 - c * (C - 1) → X ^ β < (Z.card : ℝ)) ∧
    (1 - c * (C - 1) < β → (Z.card : ℝ) < X ^ β)

/-- A weakened form of Jia's published estimate for almost all short
intervals. No proof of this premise is supplied by this project. -/
def shortIntervalInput : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ θ : ℝ, 1/20 < θ ∧ θ < 1/20 + δ ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (((Ioo N (2*N)).filter fun n : ℕ =>
        ¬∃ p : ℕ, p.Prime ∧ n ≤ p ∧ (p : ℝ) ≤ n + (n : ℝ)^θ).card : ℝ)
          ≤ A * N / (log N)^2

/-- Conditional recovery near a linear cutoff. -/
def shortIntervalRecoveryStatement : Prop :=
  shortIntervalInput →
  ∀ C ε : ℝ, 1 < C → 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    let D := X / (log X)^(20/19 + ε)
    let S := (range (⌊C * X⌋₊ + 1)).filter fun n : ℕ =>
      X < (n : ℝ) ∧ (n : ℝ) ≤ C * X ∧ Odd n ∧ Squarefree n
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ D → Odd d → Squarefree d →
      ∃ c : ℕ → ℤ, ∀ e : ℕ, 1 ≤ e → (e : ℝ) ≤ D → Odd e → Squarefree e →
        (∑ n ∈ S with e ∣ n, c n) = if d = e then 1 else 0

/-- For the real cutoff D, discard at most L odd squarefree columns.
The same set of columns is used in every row of the left inverse. -/
def recoveryAfterRemoval (X C D L : ℝ) : Prop :=
  let S := (range (⌊C * X⌋₊ + 1)).filter fun n : ℕ =>
    X < (n : ℝ) ∧ (n : ℝ) ≤ C * X ∧ Odd n ∧ Squarefree n
  ∃ B : Finset ℕ, (∀ d ∈ B, 1 ≤ d ∧ (d : ℝ) ≤ D ∧ Odd d ∧ Squarefree d) ∧
    (B.card : ℝ) ≤ L ∧
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ D → Odd d → Squarefree d → d ∉ B →
      ∃ c : ℕ → ℤ, ∀ e : ℕ, 1 ≤ e → (e : ℝ) ≤ D → Odd e → Squarefree e → e ∉ B →
        (∑ n ∈ S with e ∣ n, c n) = if d = e then 1 else 0

/-- No short-interval assumption is needed for this estimate. -/
def almostInverseStatement : Prop :=
  ∀ C A : ℝ, 1 < C → 0 < A → ∃ Y₀ : ℝ, ∀ X D : ℝ, 1 ≤ D → D ≤ X → Y₀ ≤ X/D →
    recoveryAfterRemoval X C D (D / (X/D)^A)

/-- The stronger exceptional-column bound with the same external input
as in the first part of the recovery theorem. -/
def shortIntervalRemovalStatement : Prop :=
  shortIntervalInput →
  ∀ C ε : ℝ, 1 < C → 0 < ε → ∃ Y₀ : ℝ, ∀ X D : ℝ, 1 ≤ D → D ≤ X → Y₀ ≤ X/D →
    let Y := X/D
    recoveryAfterRemoval X C D (D * exp (-(Y^(19/20 - ε) * log Y)))

end
end Goldbach
