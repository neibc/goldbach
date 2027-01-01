module

public import Goldbach.Colors

/-!
# The pointwise inequality needs only three correlations

The two majorants may be different. No assumptions on auxiliary sets
or on their self-correlations are needed for this inequality.
-/

@[expose] public section

open Filter Finset Real
namespace Goldbach
noncomputable section

theorem prime_lower_of_majorants {w : ℝ → ℝ} {S T : ℕ → ℝ} (N : ℕ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ n, primeLog n ≤ S n) (ht : ∀ n, primeLog n ≤ T n) :
    corr w S primeLog N + corr w primeLog T N - corr w S T N ≤ primeMass w N := by
  have hn : 0 ≤ corr w (S - primeLog) (T - primeLog) N := by
    refine sum_nonneg ?_
    intro z _
    exact mul_nonneg (mul_nonneg (hw _) (sub_nonneg.mpr (hs _))) (sub_nonneg.mpr (ht _))
  simp only [corr_sub_left,corr_sub_right] at hn
  unfold primeMass
  linarith

/-- A sufficient test with one upper and two lower bounds. -/
theorem pair_of_three {w : ℝ → ℝ} {S T : ℕ → ℝ} {N : ℕ} {s t M E : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ n, primeLog n ≤ S n) (ht : ∀ n, primeLog n ≤ T n)
    (hst : corr w S T N ≤ s*t*M + E)
    (hsp : s*M - E ≤ corr w S primeLog N) (hpt : t*M - E ≤ corr w primeLog T N)
    (hgap : 3*E < (s + t - s*t) * M) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  apply primeMass_pos_gives_pair (w := w)
  linarith [prime_lower_of_majorants N hw hs ht]

/-- A conditional asymptotic criterion. The constructed covers do not
meet the strict inequality on the two intensities. -/
theorem eventual_pairs_of_three {w : ℝ → ℝ} {S T : ℕ → ℝ} {s t d : ℝ} {M : ℕ → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ n, primeLog n ≤ S n) (ht : ∀ n, primeLog n ≤ T n)
    (hgap : s*t < s + t) (hd : 0 < d)
    (hm : ∀ᶠ N : ℕ in atTop, Even N → d * N ≤ M N)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      corr w S T N ≤ s*t*M N + ε*N ∧ s*M N - ε*N ≤ corr w S primeLog N ∧
        t*M N - ε*N ≤ corr w primeLog T N) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  have hp := sub_pos.mpr hgap
  filter_upwards [eventually_gt_atTop 0,hm,h ((s+t-s*t)*d/4) (by positivity)]
    with N hN hm' hb
  intro hn
  obtain ⟨hst,hsp,hpt⟩ := hb hn
  apply pair_of_three hw hs ht hst hsp hpt
  have hlo := mul_le_mul_of_nonneg_left (hm' hn) hp.le
  have hpos : 0 < (s + t - s*t)*d*N := by positivity
  linarith only [hlo,hpos]

end
end Goldbach
