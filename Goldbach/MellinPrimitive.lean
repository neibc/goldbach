module

public import Goldbach.VerticalKernel

/-!
# Mellin transform of an integral with moving upper endpoint

We give the product-integrability argument explicitly for a bounded measurable integrand.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
namespace Goldbach
noncomputable section

def mellinTriangle (p : ℝ → ℝ) (s : ℂ) (x u : ℝ) : ℂ :=
  (Iic x).indicator (fun t => (x:ℂ)^(-s-1) * (p t:ℂ)) u

theorem mellinTriangle_meas {p : ℝ → ℝ} (hp : Measurable p) (s : ℂ) :
    Measurable (Function.uncurry (mellinTriangle p s)) := by
  have he : Function.uncurry (mellinTriangle p s) =
      {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => (z.1:ℂ)^(-s-1) * (p z.2:ℂ)) := by
    ext ⟨x,u⟩
    simp [mellinTriangle,indicator]
  rw [he]
  exact Measurable.indicator (by fun_prop) (measurableSet_le measurable_snd measurable_fst)

theorem mellinTriangle_norm {p : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ u : ℝ, 1 < u → ‖p u‖ ≤ C) (s : ℂ) {x : ℝ} (hx : 1 < x) :
    ‖∫ u in Ioi (1:ℝ), ‖mellinTriangle p s x u‖‖ ≤ C * x^(-s.re) := by
  have hx₀ := zero_lt_one.trans hx
  have he : (fun u => ‖mellinTriangle p s x u‖) =
      (Iic x).indicator (fun t => ‖(x:ℂ)^(-s-1) * (p t:ℂ)‖) := by
    funext u
    by_cases hu : u ∈ Iic x <;> simp [mellinTriangle,hu]
  rw [he,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic]
  apply (norm_setIntegral_le_of_norm_le_const (C := x^(-s.re-1)*C)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) ?_).trans
  · rw [Real.volume_real_Ioc,max_eq_left (by linarith),Real.rpow_sub_one hx₀.ne']
    calc
      _ ≤ x^(-s.re)/x*C*x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp
  intro t ht
  rw [norm_norm,norm_mul,norm_real,norm_cpow_eq_rpow_re_of_pos hx₀,sub_re,neg_re,one_re]
  exact mul_le_mul_of_nonneg_left (h t ht.1) (by positivity)

theorem bounded_integrableOn_Ioc {p : ℝ → ℝ} {C : ℝ} (hp : Measurable p)
    (h : ∀ u : ℝ, 1 < u → ‖p u‖ ≤ C) (x : ℝ) :
    IntegrableOn p (Ioc 1 x) := by
  apply Integrable.mono' (integrableOn_const (C := C) (s := Ioc (1:ℝ) x)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hp.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact h t ht.1

theorem mellinTriangle_integrable {p : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hp : Measurable p) (h : ∀ u : ℝ, 1 < u → ‖p u‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) :
    Integrable (Function.uncurry (mellinTriangle p s))
      ((volume.restrict (Ioi (1:ℝ))).prod (volume.restrict (Ioi 1))) := by
  have hm := mellinTriangle_meas hp s
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · refine Eventually.of_forall fun x => ?_
    change Integrable ((Iic x).indicator (fun u => (x:ℂ)^(-s-1) * (p u:ℂ))) _
    rw [integrable_indicator_iff measurableSet_Iic,IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
    exact (Integrable.ofReal (bounded_integrableOn_Ioc hp h x)).const_mul _
  have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one
  apply (Integrable.const_mul hi C).mono' hm.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mellinTriangle_norm hc h s hx


def mellinPrimitive (p : ℝ → ℝ) (x : ℝ) : ℂ := ↑(∫ u in Ioc 1 x, p u)

theorem mellinTriangle_inner (p : ℝ → ℝ) (s : ℂ) (x : ℝ) :
    (∫ u in Ioi (1:ℝ), mellinTriangle p s x u) =
      (x:ℂ)^(-s-1) * mellinPrimitive p x := by
  unfold mellinTriangle mellinPrimitive
  rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,integral_const_mul,
    integral_complex_ofReal]

theorem mellinPrimitive_supported (p : ℝ → ℝ) :
    (Ioi (1:ℝ)).indicator (mellinPrimitive p) = mellinPrimitive p := by
  funext x
  by_cases hx : x ∈ Ioi (1:ℝ)
  · exact indicator_of_mem hx _
  rw [indicator_of_notMem hx, mellinPrimitive,Ioc_eq_empty_of_le (not_lt.mp hx)]
  simp

theorem mellinPrimitive_convergent {p : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hp : Measurable p) (h : ∀ u : ℝ, 1 < u → ‖p u‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (mellinPrimitive p) (-s) := by
  have hi := (mellinTriangle_integrable hc hp h hs).integral_prod_left
  change Integrable (fun x => ∫ u in Ioi (1:ℝ), mellinTriangle p s x u) _ at hi
  simp_rw [mellinTriangle_inner] at hi
  rw [MellinConvergent,← mellinPrimitive_supported p]
  simp_rw [smul_eq_mul,← Set.indicator_mul_right _ (fun x : ℝ => (x:ℂ)^(-s-1))
    (mellinPrimitive p)]
  rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  exact hi

theorem mellinTriangle_outer (p : ℝ → ℝ) {s : ℂ} (hs : 1 < s.re)
    {u : ℝ} (hu : 1 < u) :
    (∫ x in Ioi (1:ℝ), mellinTriangle p s x u) =
      ((u:ℂ)^(-s-1) * (u * (p u:ℂ))) / s := by
  have hu₀ := zero_lt_one.trans hu
  have he : (fun x => mellinTriangle p s x u) =
      (Ici u).indicator (fun x => (x:ℂ)^(-s-1) * (p u:ℂ)) := by
    funext x
    simp [mellinTriangle,indicator]
  have he' : Ici u ⊆ Ioi (1:ℝ) := fun _ hx => hu.trans_le hx
  rw [he,setIntegral_indicator measurableSet_Ici,inter_eq_right.mpr he',integral_Ici_eq_integral_Ioi,
    integral_mul_const,integral_Ioi_cpow_of_lt (by simp; linarith) hu₀,
    sub_add_cancel,neg_div_neg_eq,cpow_sub _ _ (ofReal_ne_zero.mpr hu₀.ne'),cpow_one]
  have hu' := ofReal_ne_zero.mpr hu₀.ne'
  rw [← mul_assoc,div_mul_cancel₀ _ hu']
  ring

theorem mellinPrimitive_eq {p : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hp : Measurable p) (h : ∀ u : ℝ, 1 < u → ‖p u‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) :
    mellin (mellinPrimitive p) (-s) = rightMellin (fun u => u * (p u:ℂ)) s / s := by
  have he := integral_integral_swap (f := mellinTriangle p s)
    (mellinTriangle_integrable hc hp h hs)
  simp_rw [mellinTriangle_inner] at he
  rw [← mellinPrimitive_supported p,← rightMellin_eq,rightMellin,he,
    rightMellin,← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hu => mellinTriangle_outer p hs hu


theorem mellinPrimitive_sub {p : ℝ → ℝ} {C : ℝ} (hp : Measurable p)
    (h : ∀ u : ℝ, 1 < u → ‖p u‖ ≤ C) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    mellinPrimitive p y - mellinPrimitive p x = ((∫ u in Ioc x y, p u) : ℝ) := by
  have he : Ioc 1 y \ Ioc 1 x = Ioc x y := by
    ext u
    simp only [Set.mem_sdiff,mem_Ioc]
    constructor
    · rintro ⟨⟨hu,huy⟩,hn⟩
      exact ⟨lt_of_not_ge (fun h' => hn ⟨hu,h'⟩),huy⟩
    · exact fun hu => ⟨⟨hx.trans_lt hu.1,hu.2⟩,fun h' => hu.1.not_ge h'.2⟩
  unfold mellinPrimitive
  rw [← ofReal_sub,← setIntegral_sdiff measurableSet_Ioc (bounded_integrableOn_Ioc hp h y)
    (Ioc_subset_Ioc_right hxy),he]

theorem mellinPrimitive_dist {p : ℝ → ℝ} {C : ℝ} (hp : Measurable p)
    (h : ∀ u : ℝ, 1 < u → ‖p u‖ ≤ C) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    dist (mellinPrimitive p y) (mellinPrimitive p x) ≤ C * dist y x := by
  rw [dist_eq_norm,mellinPrimitive_sub hp h hx hxy,norm_real,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  have h' := norm_setIntegral_le_of_norm_le_const (f := p) (s := Ioc x y)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    (fun u hu => h u (hx.trans_lt hu.1))
  rwa [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hxy)] at h'

theorem mellinPrimitive_continuousAt {p : ℝ → ℝ} {C : ℝ} (hp : Measurable p)
    (h : ∀ u : ℝ, 1 < u → ‖p u‖ ≤ C) {x : ℝ} (hx : 1 < x) :
    ContinuousAt (mellinPrimitive p) x := by
  apply continuousAt_of_locally_lipschitz (sub_pos.mpr hx) C
  intro y hy
  rcases le_total x y with hxy | hyx
  · exact mellinPrimitive_dist hp h hx.le hxy
  rw [dist_comm,dist_comm y]
  rw [Real.dist_eq,abs_lt] at hy
  exact mellinPrimitive_dist hp h (by linarith [hy.1]) hyx

end
end Goldbach
