module

public import Goldbach.FloorMellin
public import Goldbach.LogDerivativeDisc

/-!
# The zero-free region under RH

Use absolute convergence of the Möbius series at real part two
to fix a lower bound for the regularized zeta function there.
-/

@[expose] public section

open Complex Metric Set
namespace Goldbach
noncomputable section

theorem regularZeta_region (hrh : RiemannHypothesis) {s : ℂ} (hs : 1/2 < s.re) :
    regularZeta s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl|hn
  · rw [regularZeta_one]; exact one_ne_zero
  rw [regularZeta_eq hn]
  apply mul_ne_zero (sub_ne_zero.mpr hn)
  intro hz
  have h : ¬ ∃ n : ℕ, s = -2*(n+1) := by
    rintro ⟨n,rfl⟩
    norm_num [mul_re] at hs
    linarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg _]
  exact hs.ne' (hrh s hz h hn)

theorem regularZeta_center_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ c : ℂ, c.re = 2 → 1 ≤ K * ‖regularZeta c‖ := by
  let m : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  let K := ∑' n, ‖LSeries.term m 2 n‖
  refine ⟨max K 1,le_max_right ..,?_⟩
  intro c hc
  have h : 1 < c.re := by linarith
  have h₁ : c ≠ 1 := by rintro rfl; norm_num at hc
  have hz : riemannZeta c * LSeries m c = 1 := by
    rw [← LSeries_one_eq_riemannZeta h]
    exact LSeries_one_mul_Lseries_moebius h
  have hm : LSeriesSummable m c := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h
  have ht : ‖LSeries m c‖ ≤ max K 1 := by
    apply le_trans _ (le_max_left ..)
    unfold LSeries
    have he : (fun n => ‖LSeries.term m c n‖) = (fun n => ‖LSeries.term m 2 n‖) := by
      ext n
      norm_num [LSeries.norm_term_eq,hc]
    exact (norm_tsum_le_tsum_norm (summable_norm_iff.mpr hm)).trans_eq (congrArg tsum he)
  have hlow : 1 ≤ ‖c-1‖ := by
    have hr := re_le_norm (c-1)
    rwa [sub_re,hc,one_re,show (2:ℝ)-1=1 by norm_num] at hr
  rw [regularZeta_eq h₁,norm_mul]
  calc
    (1:ℝ) = ‖LSeries m c‖ * ‖riemannZeta c‖ := by rw [mul_comm,← norm_mul,hz,norm_one]
    _ ≤ max K 1 * (‖c-1‖ * ‖riemannZeta c‖) :=
      mul_le_mul ht (le_mul_of_one_le_left (norm_nonneg _) hlow) (norm_nonneg _)
        (zero_le_one.trans (le_max_right ..))


theorem halfplane_center_add {c w : ℂ} (hc : c.re = 2) (hw : ‖w‖ < 3/2) :
    1/2 < (w+c).re := by
  rw [add_re,hc]
  linarith [(abs_le.mp (abs_re_le_norm w)).1]

theorem translatedZeta_bound {c w : ℂ} (hc : c.re = 2) (hw : ‖w‖ < 3/2) :
    ‖regularZeta (w+c)‖ ≤ 44 * (1+|c.im|)^2 := by
  have hcn : ‖c‖ ≤ 2+|c.im| := by
    have hh := norm_le_abs_re_add_abs_im c
    rw [hc,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
    exact hh
  have hh : 1 ≤ 1+|c.im| := le_add_of_nonneg_right (abs_nonneg _)
  have h₁ : ‖w+c‖ ≤ 4*(1+|c.im|) := by linarith [norm_add_le w c]
  have h₂ : ‖w+c‖+1 ≤ 5*(1+|c.im|) := by linarith
  apply (regularZeta_growth (halfplane_center_add hc hw).le).trans
  have hm := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  nlinarith [sq_nonneg |c.im|,abs_nonneg c.im]

theorem translated_logDeriv (f : ℂ → ℂ) (c z : ℂ) :
    logDeriv (fun w => f (w+c)) z = logDeriv f (z+c) := by
  rw [logDeriv_apply,logDeriv_apply,deriv_comp_add_const]

theorem regularZeta_log_uniform (hrh : RiemannHypothesis) :
    ∃ A : ℝ, 1 < A ∧ ∀ b : ℝ, 1/2 < b → ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 →
      ‖logDeriv regularZeta s‖ ≤ 12 / (b-1/2)^2 * Real.log (A * (1+|s.im|)^2) := by
  obtain ⟨K,hK,hk⟩ := regularZeta_center_bound
  have hA : 1 < 44*K := by linarith
  refine ⟨44*K,hA,?_⟩
  intro b hb s hs hs'
  let δ := (b-1/2)/2
  have hδ : 0 < δ := by unfold δ; linarith
  let z : ℂ := ((s.re - 2 : ℝ) : ℂ)
  let c := s-z
  have hc : c.re = 2 := by simp [c,z]
  have hi : c.im = s.im := by simp [c,z]
  have he : z+c = s := by simp [c]
  have hz : ‖z‖ + 2*δ ≤ 3/2 := by
    unfold z δ
    rw [norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : s.re-2 ≤ 0)]
    linarith
  let T := 1+|s.im|
  have ht : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have hm : 0 < Real.log (44*K*T^2) := Real.log_pos
    (lt_of_lt_of_le hA (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht)))
  have hd : DifferentiableOn ℂ (fun w => regularZeta (w+c)) (ball 0 (3/2)) :=
    (regularZeta_diff.comp (differentiable_id.add_const c)).differentiableOn
  have hn (w : ℂ) (hw : w ∈ ball (0:ℂ) (3/2)) : regularZeta (w+c) ≠ 0 :=
    regularZeta_region hrh (halfplane_center_add hc (mem_ball_zero_iff.mp hw))
  have hu (w : ℂ) (hw : w ∈ ball (0:ℂ) (3/2)) :
      ‖regularZeta (w+c)‖ ≤ Real.exp (Real.log (44*K*T^2)) * ‖regularZeta (0+c)‖ := by
    have h := translatedZeta_bound hc (mem_ball_zero_iff.mp hw)
    rw [hi] at h
    have hkp : 0 < K := by linarith
    rw [Real.exp_log (by positivity),zero_add]
    apply h.trans
    change 44*T^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left (hk c hc) (by positivity : 0 ≤ 44*T^2)]
  have h := logDeriv_disc_bound hm hδ hz hd hn hu
  rw [translated_logDeriv,he] at h
  apply h.trans_eq
  unfold T δ
  have hβ := sub_pos.mpr hb
  field_simp
  ring

theorem regularZeta_log_bound (hrh : RiemannHypothesis) {b : ℝ} (hb : 1/2 < b) :
    ∃ A : ℝ, 1 < A ∧ ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 →
      ‖logDeriv regularZeta s‖ ≤ C * Real.log (A * (1+|s.im|)^2) := by
  obtain ⟨A,ha,h⟩ := regularZeta_log_uniform hrh
  have hd := sub_pos.mpr hb
  exact ⟨A,ha,_,by positivity,h b hb⟩

end
end Goldbach
