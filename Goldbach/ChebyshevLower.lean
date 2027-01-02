module

public import Goldbach.LatticeCost
public import Goldbach.ZeroFree

/-!
# Iteration of a one-sided interval bound

The geometric sequence C^j covers the ray above the starting point.
An induction on j takes the error through these intervals.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem psi_lower_of_deficit {C b : ℝ} (hC : 1 < C) (hb : 0 < b)
    (hd : intervalDeficit C b) :
    ∃ B : ℝ, ∀ x : ℝ, 1 < x → x - Chebyshev.psi x ≤ B * x^b := by
  obtain ⟨K,hK,hk⟩ := hd
  obtain ⟨L,hL⟩ := hk.exists_forall_of_atTop
  let M := C * max L 1
  have hc := zero_lt_one.trans hC
  have hM : 1 < M := hC.trans_le (le_mul_of_one_le_right hc.le (le_max_right ..))
  have hM₀ := zero_lt_one.trans hM
  have hp := sub_pos.mpr (Real.one_lt_rpow hC hb)
  let B := M + K/(C^b-1)
  have hB : M ≤ B := le_add_of_nonneg_right (div_nonneg hK hp.le)
  have hBK : B + K ≤ B * C^b := by
    have hk' := (div_le_iff₀ hp).mp
      (show K/(C^b-1) ≤ B from le_add_of_nonneg_left hM₀.le)
    linarith
  have hsmall (x : ℝ) (hx : 1 < x) (hx' : x ≤ M) :
      x - Chebyshev.psi x ≤ B * x^b :=
    (sub_le_self _ (Chebyshev.psi_nonneg _)).trans ((hx'.trans hB).trans
      (le_mul_of_one_le_right (hM₀.le.trans hB) (Real.one_le_rpow hx.le hb.le)))
  have hs (n : ℕ) : ∀ x : ℝ, 1 < x → x ≤ M*C^n → x - Chebyshev.psi x ≤ B * x^b := by
    induction n with
    | zero =>
      intro x hx hx'
      exact hsmall x hx (by simpa using hx')
    | succ n ih =>
      intro x hx hxn
      rcases le_or_gt x M with h|h
      · exact hsmall x hx h
      have hy := (lt_div_iff₀' hc).mpr h
      have hy₁ := (le_max_right ..).trans_lt hy
      have hyL := (le_max_left ..).trans_lt hy
      have h₁ := hL (x/C) hyL.le
      have h₂ := ih (x/C) hy₁ (by
        rw [div_le_iff₀ hc, mul_assoc,← pow_succ]
        exact hxn)
      have he : C * (x/C) = x := mul_div_cancel₀ _ hc.ne'
      have he' : C^b * (x/C)^b = x^b := by
        rw [← Real.mul_rpow hc.le (zero_le_one.trans hy₁.le), he]
      rw [powerCost,he] at h₁
      have h₃ := mul_le_mul_of_nonneg_right hBK
        (Real.rpow_nonneg (zero_le_one.trans hy₁.le) b)
      rw [mul_assoc B,he'] at h₃
      linarith only [h₁,h₂,h₃,he]
  refine ⟨B,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hC).const_mul_atTop
    hM₀ |>.eventually (eventually_ge_atTop x)).exists
  exact hs n x hx hn

theorem RH_of_smallOn {C : ℝ} {ys : ℕ → ℝ} (hC : 1 < C)
    (h : ∀ b : ℝ, 1/2 < b → b < 1 → leftCoverage ys b ∧ smallOn C ys b) :
    RiemannHypothesis := by
  apply RH_of_psi_lower
  intro b hb hb'
  obtain ⟨hc,hs⟩ := h b hb hb'
  exact psi_lower_of_deficit hC (by linarith) (deficit_of_smallOn hC hb.le hb' hc hs)

end
end Goldbach
