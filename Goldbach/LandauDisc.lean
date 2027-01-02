module

public import Mathlib.Analysis.Complex.Positivity

/-!
# A disc argument for one-sided estimates

If Taylor coefficients alternate at c, the values inside the
convergence disc are dominated by the value at the corresponding
point on the real ray to the left. At a nearest pole, this conflicts
with nonpositive real residues on that ray.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexOrder
namespace Goldbach
noncomputable section

theorem alternating_disc {F : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ F (ball c R)) (h : ∀ n : ℕ, 0 ≤ (-1)^n * iteratedDeriv n F c)
    (hz : z ∈ ball c R) :
    ‖F z‖ ≤ (F (c - (dist z c : ℂ))).re := by
  have hp := dist_nonneg (x := z) (y := c)
  have hx : c - (dist z c : ℂ) ∈ ball c R := by
    rw [mem_ball,dist_eq,sub_right_comm,sub_self,zero_sub,norm_neg,Complex.norm_of_nonneg hp]
    exact mem_ball.mp hz
  have hs := hasSum_taylorSeries_on_ball hf hz
  have ht := hasSum_re (hasSum_taylorSeries_on_ball hf hx)
  refine le_of_tendsto_of_tendsto hs.tendsto_sum_nat.norm ht.tendsto_sum_nat ?_
  apply Eventually.of_forall
  intro m
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro n _
  have he : ‖iteratedDeriv n F c‖ = ((-1)^n * iteratedDeriv n F c).re := by
    let v := (-1)^n * iteratedDeriv n F c
    have hpv : 0 ≤ v := h n
    have he' : ‖v‖ = v.re := by
      have heq : v = (v.re : ℂ) := eq_re_of_ofReal_le hpv
      calc
        _ = ‖(v.re : ℂ)‖ := congrArg norm heq
        _ = v.re := Complex.norm_of_nonneg (nonneg_iff.mp hpv).1
    simpa [v] using he'
  have heq : c - (dist z c : ℂ) - c = -(dist z c : ℂ) := by ring
  rw [heq,neg_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_pow,he]
  rw [show (-1:ℂ)^n * (dist z c : ℂ)^n * iteratedDeriv n F c =
      (dist z c : ℂ)^n * ((-1)^n * iteratedDeriv n F c) by ring]
  rw [← ofReal_natCast,← ofReal_inv,← ofReal_pow,dist_eq]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,le_refl]

def radial (c z : ℂ) (t : ℝ) : ℂ := c + t * (z-c)

theorem radial_dist {c z : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    dist (radial c z t) c = t * dist z c := by
  rw [radial,dist_eq,add_sub_cancel_left,norm_mul,Complex.norm_of_nonneg ht,dist_eq]

theorem radial_limit {c z : ℂ} (h : z ≠ c) :
    Tendsto (radial c z) (𝓝[<] 1) (𝓝[≠] z) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hh : Continuous (radial c z) := by unfold radial; fun_prop
    simpa [radial] using (hh.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t < 1 at ht
  change radial c z t ≠ z
  intro he
  have hm : ((t:ℂ)-1)*(z-c) = 0 := by
    unfold radial at he
    linear_combination he
  have : (t : ℂ) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr h))
  exact ht.ne (by exact_mod_cast this)

theorem radial_pole {F : ℂ → ℂ} {c z w : ℂ} (h : z ≠ c)
    (hw : Tendsto (fun s => (s-z) * F s) (𝓝[≠] z) (𝓝 w)) :
    Tendsto (fun t : ℝ => (↑(1-t) : ℂ) * F (radial c z t)) (𝓝[<] 1)
      (𝓝 (w/(c-z))) := by
  refine ((hw.comp (radial_limit h)).div_const (c-z)).congr' ?_
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_apply,ofReal_sub,ofReal_one]
  rw [div_eq_iff (sub_ne_zero.mpr h.symm)]
  unfold radial
  ring

theorem residue_majorant {F : ℂ → ℂ} {c z w a : ℂ} (h : z ≠ c)
    (hf : DifferentiableOn ℂ F (ball c (dist z c)))
    (halt : ∀ n : ℕ, 0 ≤ (-1)^n * iteratedDeriv n F c)
    (hw : Tendsto (fun s => (s-z) * F s) (𝓝[≠] z) (𝓝 w))
    (ha : Tendsto (fun s => (s-(c - (dist z c : ℂ))) * F s)
      (𝓝[≠] (c - (dist z c : ℂ))) (𝓝 a)) :
    ‖w/(c-z)‖ ≤ (a/(dist z c : ℂ)).re := by
  have hr : 0 < dist z c := dist_pos.mpr h
  have hc : c - (dist z c : ℂ) ≠ c := by
    intro he
    exact (ofReal_ne_zero.mpr hr.ne') (by linear_combination -he)
  have hm := radial_pole hc ha
  rw [sub_sub_cancel] at hm
  refine le_of_tendsto_of_tendsto (radial_pole h hw).norm
    ((continuous_re.tendsto _).comp hm) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hx : radial c z t ∈ ball c (dist z c) := by
    rw [mem_ball,radial_dist ht.1.le]
    exact mul_lt_of_lt_one_left hr ht.2
  have he : c - (dist (radial c z t) c : ℂ) = radial c (c-(dist z c : ℂ)) t := by
    rw [radial_dist ht.1.le,ofReal_mul,radial]
    ring
  have hbound := alternating_disc hf halt hx
  rw [he] at hbound
  simp only [Function.comp_apply,norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
    re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr ht.2.le)

theorem right_disc {b : ℝ} {z : ℂ} (h : b < z.re) :
    ∃ c : ℝ, 1 < c ∧ dist z (c : ℂ) < c-b := by
  obtain ⟨c,hc⟩ := exists_gt (max (max 1 b) ((z.re^2+z.im^2)/(2*(z.re-b))))
  obtain ⟨hc',hh⟩ := max_lt_iff.mp hc
  obtain ⟨hc₁,hc₂⟩ := max_lt_iff.mp hc'
  refine ⟨c,hc₁,?_⟩
  rw [Complex.dist_eq_re_im,ofReal_re,ofReal_im,Real.sqrt_lt' (sub_pos.mpr hc₂)]
  have hp : 0 < 2*(z.re-b) := by linarith
  nlinarith [(div_lt_iff₀ hp).mp hh,sq_nonneg b]

theorem disc_re_lower {b c R : ℝ} (hR : R < c-b) {z : ℂ}
    (hz : z ∈ ball (c : ℂ) R) : b < z.re := by
  have h := (abs_re_le_norm (z-c)).trans_lt (show ‖z-c‖ < R by
    rwa [← dist_eq])
  rw [sub_re,ofReal_re] at h
  linarith [(abs_lt.mp h).1]

/-- A one-sided pole obstruction. The possible residue at a positive
real point x is -m/x, where m is nonnegative. At an actual pole, m
is strictly positive, including if the pole is on the real axis. -/
theorem landau_disc {b : ℝ} {S : Set ℂ} {F : ℂ → ℂ} (hb : 0 ≤ b)
    (hS : IsClosed S) (hh : ∀ c : ℝ, 1 < c → (c : ℂ) ∉ S)
    (hol : ∀ s : ℂ, b < s.re → s ∉ S → DifferentiableAt ℂ F s)
    (halt : ∀ c : ℝ, 1 < c → ∀ n : ℕ, 0 ≤ (-1)^n * iteratedDeriv n F (c : ℂ))
    (hp : ∀ z : ℂ, b < z.re → ∃ m : ℕ, (z ∈ S → 0 < m) ∧
      Tendsto (fun s => (s-z) * F s) (𝓝[≠] z) (𝓝 (-(m : ℂ)/z))) :
    ∀ z ∈ S, z.re ≤ b := by
  intro z hz
  by_contra! h
  obtain ⟨c,hc,hzc⟩ := right_disc h
  obtain ⟨w,hw,hd⟩ := hS.exists_infDist_eq_dist ⟨z,hz⟩ (c : ℂ)
  rw [dist_comm] at hd
  have hn : w ≠ c := fun he => hh c hc (he ▸ hw)
  have hR : dist w (c : ℂ) < c-b := by
    rw [← hd]
    rw [dist_comm] at hzc
    exact (infDist_le_dist_of_mem hz).trans_lt hzc
  have hf : DifferentiableOn ℂ F (ball (c : ℂ) (dist w (c : ℂ))) := by
    intro s hs
    refine (hol s (disc_re_lower hR hs) ?_).differentiableWithinAt
    intro h'
    have hk := infDist_le_dist_of_mem (x := (c : ℂ)) h'
    rw [hd,dist_comm (c : ℂ)] at hk
    exact (mem_ball.mp hs).not_ge hk
  have hwr : b < w.re := by
    have ha := abs_re_le_norm (w-c)
    rw [sub_re,ofReal_re, ← dist_eq] at ha
    linarith [(abs_le.mp ha).1]
  obtain ⟨m,hm,hm'⟩ := hp w hwr
  have hr : 0 < dist w (c : ℂ) := dist_pos.mpr hn
  have hy : b < c - dist w (c : ℂ) := by linarith
  obtain ⟨k,_,hk⟩ := hp ((c : ℂ) - (dist w (c : ℂ) : ℂ)) (by simpa using hy)
  have hf' := residue_majorant hn hf (halt c hc) hm' hk
  have hw₀ : w ≠ 0 := by
    intro hw'
    simp only [hw',zero_re] at hwr
    linarith
  have hpos : 0 < ‖(-(m : ℂ)/w)/((c : ℂ)-w)‖ := norm_pos_iff.mpr
    (div_ne_zero (div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (hm hw).ne')) hw₀)
      (sub_ne_zero.mpr hn.symm))
  have hbad := hpos.trans_le hf'
  rw [← ofReal_sub,← ofReal_natCast,← ofReal_neg,← ofReal_div,← ofReal_div,ofReal_re] at hbad
  have hyy := hb.trans_lt hy
  exact hbad.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hyy.le) hr.le)

end
end Goldbach
