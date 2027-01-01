module

public import Goldbach.Cost

/-!
# A prime-containing set and a disjoint composite set

Here a color is an ordinary set of natural numbers. Its mass is log n on
the set and zero elsewhere. All analytic estimates are explicit hypotheses.
-/

@[expose] public section

open Finset Filter Real
open scoped Classical
namespace Goldbach
noncomputable section

def tint (A : Set ℕ) (n : ℕ) : ℝ := if n ∈ A then log n else 0

def primes : Set ℕ := {n | n.Prime}

/-- Both colors contain only squarefree composites. -/
structure Colors (A B : Set ℕ) : Prop where
  left : ∀ n ∈ A, 2 ≤ n ∧ ¬ n.Prime ∧ Squarefree n
  right : ∀ n ∈ B, 2 ≤ n ∧ ¬ n.Prime ∧ Squarefree n
  disjoint : Disjoint A B

def signed (A B : Set ℕ) := tint A - tint B

theorem prime_color (A B : Set ℕ) (h : Colors A B) :
    tint (primes ∪ B) = primeLog + tint B := by
  funext n
  by_cases hp : n.Prime
  · have hb : n ∉ B := fun hn => (h.right n hn).2.1 hp
    simp [primes, tint, primeLog, hp, hb]
  · simp [primes, tint, primeLog, hp]

theorem signed_values {A B : Set ℕ} (h : Colors A B) (n : ℕ) :
    signed A B n = 0 ∨ signed A B n = log n ∨ signed A B n = -log n := by
  have hd : n ∈ A → n ∉ B := fun ha => Set.disjoint_left.mp h.disjoint ha
  by_cases ha : n ∈ A
  · simp [signed, tint, ha, hd ha]
  · by_cases hb : n ∈ B <;> simp [signed, tint, ha, hb]

theorem signed_composite {A B : Set ℕ} (h : Colors A B) : compositeOnly (signed A B) := by
  intro n hn
  by_cases ha : n ∈ A
  · exact h.left n ha
  by_cases hb : n ∈ B
  · exact h.right n hb
  simp [signed, tint, ha, hb] at hn

theorem signed_bound {A B : Set ℕ} (h : Colors A B) (n : ℕ) : |signed A B n| ≤ log n := by
  have hn : 0 ≤ log n := (abs_nonneg _).trans (primeLog_bound n)
  rcases signed_values h n with hz | hz | hz <;> rw [hz] <;> simp [hn,abs_of_nonneg hn]

theorem tint_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ tint A n := by
  have hn : 0 ≤ log n := (abs_nonneg _).trans (primeLog_bound n)
  unfold tint
  split <;> simp [hn]

theorem tint_corr_nonneg {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) (A B : Set ℕ) (N : ℕ) :
    0 ≤ corr w (tint A) (tint B) N :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hw _) (tint_nonneg _ _)) (tint_nonneg _ _)

theorem corr_add_left (w : ℝ → ℝ) (f g h : ℕ → ℝ) (N : ℕ) :
    corr w (f + g) h N = corr w f h N + corr w g h N := by
  simp only [corr, summand, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem corr_add_right (w : ℝ → ℝ) (f g h : ℕ → ℝ) (N : ℕ) :
    corr w f (g + h) N = corr w f g N + corr w f h N := by
  simp only [corr, summand, Pi.add_apply, mul_add, sum_add_distrib]

theorem corr_sub_left (w : ℝ → ℝ) (f g h : ℕ → ℝ) (N : ℕ) :
    corr w (f - g) h N = corr w f h N - corr w g h N := by
  simp only [corr, summand, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

theorem corr_sub_right (w : ℝ → ℝ) (f g h : ℕ → ℝ) (N : ℕ) :
    corr w f (g - h) N = corr w f g N - corr w f h N := by
  simp only [corr, summand, Pi.sub_apply, mul_sub, sum_sub_distrib]


/-- Eight estimates, none of which has a prime against another prime. -/
structure Table (w : ℝ → ℝ) (T D : ℕ → ℝ) (N : ℕ) (k M E : ℝ) : Prop where
  tt : |corr w T T N - k ^ 2 * M| ≤ E
  td : |corr w T D N - k ^ 2 * M| ≤ E
  dt : |corr w D T N - k ^ 2 * M| ≤ E
  dd : |corr w D D N - k ^ 2 * M| ≤ E
  tp : |corr w T primeLog N - k * M| ≤ E
  pt : |corr w primeLog T N - k * M| ≤ E
  dp : |corr w D primeLog N - k * M| ≤ E
  pd : |corr w primeLog D N - k * M| ≤ E

/-- A discrepancy in the B,B cell is exactly the prime contribution up to 3E. -/
theorem residual_bound {w : ℝ → ℝ} {A B : Set ℕ} {N : ℕ} {k M E : ℝ}
    (h : Colors A B) (ht : Table w (tint (primes ∪ B)) (tint A) N k M E) :
    |corr w (tint B) (tint B) N - k * (k - 2) * M - primeMass w N| ≤ 3 * E := by
  rw [prime_color A B h] at ht
  have h₁ := abs_le.mp ht.tt
  have h₂ := abs_le.mp ht.tp
  have h₃ := abs_le.mp ht.pt
  simp only [corr_add_left, corr_add_right] at h₁ h₂ h₃
  unfold primeMass
  apply abs_le.mpr
  constructor <;> linarith

theorem mixed_bounds {w : ℝ → ℝ} {A B : Set ℕ} {N : ℕ} {k M E : ℝ}
    (h : Colors A B) (ht : Table w (tint (primes ∪ B)) (tint A) N k M E) :
    |corr w (tint A) (tint B) N - k * (k - 1) * M| ≤ 2 * E ∧
    |corr w (tint B) (tint A) N - k * (k - 1) * M| ≤ 2 * E := by
  rw [prime_color A B h] at ht
  have h₁ := abs_le.mp ht.dt
  have h₂ := abs_le.mp ht.td
  have h₃ := abs_le.mp ht.dp
  have h₄ := abs_le.mp ht.pd
  simp only [corr_add_left, corr_add_right] at h₁ h₂
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- The signed color correlation agrees with the prime mass up to 8E. -/
theorem transfer_bound {w : ℝ → ℝ} {A B : Set ℕ} {N : ℕ} {k M E : ℝ}
    (h : Colors A B) (ht : Table w (tint (primes ∪ B)) (tint A) N k M E) :
    |corr w (signed A B) (signed A B) N - primeMass w N| ≤ 8 * E := by
  have h₁ := abs_le.mp (residual_bound h ht)
  have h₂ := abs_le.mp (mixed_bounds h ht).1
  have h₃ := abs_le.mp (mixed_bounds h ht).2
  have h₄ := abs_le.mp ht.dd
  simp only [signed, corr_sub_left, corr_sub_right]
  apply abs_le.mpr
  constructor <;> linarith


/-- A sufficient pointwise criterion, with the error margin displayed. -/
theorem pair_of_excess {w : ℝ → ℝ} {A B : Set ℕ} {N : ℕ} {k M E : ℝ}
    (h : Colors A B) (ht : Table w (tint (primes ∪ B)) (tint A) N k M E)
    (gap : k * (k - 2) * M + 3 * E < corr w (tint B) (tint B) N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  apply primeMass_pos_gives_pair (w := w)
  linarith [(abs_le.mp (residual_bound h ht)).2]

/-- If the table were available below the threshold, nonnegativity alone would suffice. -/
theorem pair_below_threshold {w : ℝ → ℝ} {A B : Set ℕ} {N : ℕ} {k M E : ℝ}
    (hw : ∀ t, 0 ≤ w t) (h : Colors A B)
    (ht : Table w (tint (primes ∪ B)) (tint A) N k M E)
    (gap : 3 * E < k * (2 - k) * M) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  apply pair_of_excess h ht
  linarith [tint_corr_nonneg hw B B N]

/-- Uniform estimates at o(N) precision along the even numbers. -/
def Tracks (w : ℝ → ℝ) (A B : Set ℕ) (k : ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    Table w (tint (primes ∪ B)) (tint A) N k (M N) (ε * N)

theorem transfer_matches {w : ℝ → ℝ} {A B : Set ℕ} {k : ℝ} {M : ℕ → ℝ}
    (h : Colors A B) (ht : Tracks w A B k M) : Matches w (signed A B) := by
  intro ε he
  filter_upwards [ht (ε / 8) (by positivity)] with N hN
  intro hn
  exact (transfer_bound h (hN hn)).trans (le_of_eq (by ring))

theorem transferred_cost {w : ℝ → ℝ} {A B : Set ℕ} {k r D : ℝ} {M : ℕ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hb : ∀ t, |w t| ≤ D)
    (hc : ContinuousAt w r) (hr : 0 < r) (hhalf : r < 1 / 2) (hp : 0 < w r)
    (h : Colors A B) (ht : Tracks w A B k M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * X ^ 2 / log X ^ 2 ≤ totalCost w (signed A B) X := by
  obtain ⟨c,hc',hl⟩ := cost_lower_bound hw hb hc hr hhalf hp
  exact ⟨c, hc', hl _ (signed_bound h) (transfer_matches h ht)⟩

/-- This is conditional. Our construction only supplies much larger k. -/
theorem eventual_pairs_below_threshold {w : ℝ → ℝ} {A B : Set ℕ} {k d : ℝ} {M : ℕ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (h : Colors A B) (ht : Tracks w A B k M)
    (hk : 0 < k) (hk' : k < 2) (hd : 0 < d)
    (hm : ∀ᶠ N : ℕ in atTop, Even N → d * N ≤ M N) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  have hs := sub_pos.mpr hk'
  filter_upwards [ht (k * (2 - k) * d / 4) (by positivity), hm, eventually_gt_atTop 0]
    with N htN hmN hN
  intro hn
  apply pair_below_threshold hw h (htN hn)
  have hl := mul_le_mul_of_nonneg_left (hmN hn) (show 0 ≤ k * (2 - k) by positivity)
  have hp : 0 < k * (2 - k) * d * N := by positivity
  linarith

end
end Goldbach
