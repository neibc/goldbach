module

public import Goldbach.JointProbes
public import Goldbach.JointVector

/-!
# Omissions, clipping and absorption of the negative mass

These finite estimates track lost rows without bounding the original coefficients. In the application the incidence weight counts completions and the clip is applied before the height is chosen.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

theorem clipped_lift {K S D E : Finset PairIndex} (he : E ⊆ S) (c : PairIndex → ℝ)
    (g : ℝ → ℝ) (hg : ∀ y, 0 ≤ g y) {U R : ℝ} (hu : 0 ≤ U) (hr : 0 ≤ R)
    (m : PairIndex → PairIndex → ℝ) (w : PairIndex → ℝ)
    (hm : ∀ u ∈ D, ∀ x ∈ S, 0 ≤ m u x)
    (hl : ∀ u ∈ D, w u ≤ ∑ x ∈ S, m u x)
    (ho : ∀ x ∈ S, ∑ u ∈ D, m u x ≤ R)
    (hc : ∀ u ∈ D, ∀ x ∈ S, 0 < m u x → completesTable K u x) :
    ∑ u ∈ D, w u * min (g (jointValue K c u)) U ≤
      R * ((∑ x ∈ S \ E, g (jointValue K c x)) + E.card*U) := by
  let F (u : PairIndex) := min (g (jointValue K c u)) U
  have hF (u : PairIndex) : 0 ≤ F u := le_min (hg _) hu
  calc
    _ ≤ ∑ u ∈ D, ∑ x ∈ S, m u x * F x := by
      apply sum_le_sum
      intro u hd
      refine (mul_le_mul_of_nonneg_right (hl u hd) (hF u)).trans_eq ?_
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rcases (hm u hd x hx).eq_or_lt with h | h
      · rw [← h,zero_mul,zero_mul]
      simp only [F,joint_complete (hc u hd x hx h)]
    _ ≤ R * ∑ x ∈ S, F x := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun x hx => by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (ho x hx) (hF x)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hr
      rw [← sum_sdiff he]
      refine add_le_add (sum_le_sum fun _ _ => min_le_left _ _) ?_
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := E) (f := F) (g := fun _ => U) fun _ _ => min_le_right _ _)

theorem joint_clip_height {ι : Type} (D : Finset ι) (w P : ι → ℝ)
    (hw : ∀ u ∈ D, 0 ≤ w u) (n : ℕ) (hn : 0 < n) {U : ℝ} (hu : (2:ℝ)^n ≤ U) :
    ∃ j < n, (n:ℝ) * (2^j * ∑ u ∈ D with (2:ℝ)^j < |P u|, w u) ≤
      2 * ∑ u ∈ D, w u * min |P u| U := by
  have hp : 0 ≤ U := le_trans (by positivity) hu
  obtain ⟨j,hj,h⟩ := joint_height D w (fun u => min |P u| U) hw
    (fun _ _ => le_min (abs_nonneg _) hp) n hn
  have he : (2:ℝ)^j < U := (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hj).trans_le hu
  refine ⟨j,hj,?_⟩
  simpa only [lt_min_iff,he,and_true] using h

/-- The full algebraic cost of negative values can absorb the error on the probe. -/
theorem joint_absorb (p : JointProbe) {x y z v δ d R B : ℝ}
    (hd : 0 ≤ d) (hB : R ≤ B-1) (hs : v + (B-1)*d ≤ x+y-z+δ)
    (hx : x ≤ probeLeft p + δ) (hy : y ≤ probeRight p + δ) (hz : probeBoth p ≤ z + δ)
    (hn : negativeSlack p ≤ R*d + δ) :
    v + positiveSlack p ≤ probeLimit (p.m 1) (p.n 1) + 5*δ := by
  linarith only [mul_le_mul_of_nonneg_right hB hd,hs,hx,hy,hz,hn,probe_slack_exact p]

end
end Goldbach
