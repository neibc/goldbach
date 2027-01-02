module

public import Goldbach.ChebyshevWeight

/-!
# One-sided errors and zeros of the zeta function

A family of lower bounds on ψ implies Mathlib's RiemannHypothesis.
The bounds remain assumptions in this implication.
-/

@[expose] public section

open Complex Set
namespace Goldbach
noncomputable section

theorem psi_zero_region {b K : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hk : ∀ t : ℝ, 1 < t → t - Chebyshev.psi t ≤ K * t^b)
    (s : ℂ) (hs : riemannZeta s = 0) (hs₁ : s ≠ 1) : s.re ≤ b := by
  let S := {z : ℂ | regularZeta z = 0}
  have hS : IsClosed S := isClosed_eq regularZeta_diff.continuous continuous_const
  have h₀ : ∀ x : ℝ, 1 < x → (x:ℂ) ∉ S :=
    fun _ hx => regularZeta_ne_zero hx
  have hf := shiftedLog_positive hb hb' hk
  have hp := shiftedLog_residue regularZeta_diff regularZeta_one hb K
  apply landau_disc hb hS h₀
    (fun z hz hn => (shiftedLog_analytic regularZeta_diff hb K z hz hn).differentiableAt)
    (positiveMellin_alternating hf) hp s
  show regularZeta s = 0
  rw [regularZeta_eq hs₁,hs,mul_zero]

theorem RH_of_upper_half
    (h : ∀ s : ℂ, riemannZeta s = 0 → s ≠ 1 → s.re ≤ 1/2) :
    RiemannHypothesis := by
  intro s hs htr hn
  have hp : 0 < s.re := lt_of_not_ge fun hw =>
    htr ((riemannZeta_eq_zero_iff_of_re_nonpos hw).mp hs)
  have hne (n : ℕ) : s ≠ -n := by
    rintro rfl
    rw [neg_re,natCast_re] at hp
    linarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg _]
  have hz : riemannZeta (1-s) = 0 := by rw [riemannZeta_one_sub hne hn,hs,mul_zero]
  have h₁ : 1-s ≠ 1 := by
    intro he
    have h₀ := sub_eq_self.mp he
    simp [h₀] at hp
  have hu := h (1-s) hz h₁
  rw [sub_re,one_re] at hu
  exact le_antisymm (h s hs hn) (by linarith)

theorem RH_of_psi_lower
    (h : ∀ b : ℝ, 1/2 < b → b < 1 → ∃ K : ℝ,
      ∀ t : ℝ, 1 < t → t - Chebyshev.psi t ≤ K * t^b) : RiemannHypothesis := by
  apply RH_of_upper_half
  intro s hs hn
  by_contra! ht
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min ht (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨hbs,hb₁⟩ := lt_min_iff.mp hb'
  obtain ⟨K,hK⟩ := h b hb hb₁
  exact hbs.not_ge (psi_zero_region (by linarith) hb₁.le hK s hs hn)

end
end Goldbach
