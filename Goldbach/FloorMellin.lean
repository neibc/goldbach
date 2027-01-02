module

public import Goldbach.ChebyshevWeight
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The Mellin transform of the floor error

A bounded error supported on (1,∞) has a holomorphic Mellin
transform in the open right half-plane. We apply this to the floor
function, then use partial summation on the initial half-plane.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory Asymptotics
open scoped Real
namespace Goldbach
noncomputable section

def rightMellin (f : ℝ → ℂ) (s : ℂ) :=
  ∫ x in Ioi (1:ℝ), (x:ℂ)^(-s-1) * f x

theorem rightMellin_eq (f : ℝ → ℂ) (s : ℂ) :
    rightMellin f s = mellin ((Ioi 1).indicator f) (-s) := by
  rw [mellin]
  simp_rw [smul_eq_mul,← Set.indicator_mul_right _ (fun x : ℝ => (x:ℂ)^(-s-1)) f]
  rw [setIntegral_indicator measurableSet_Ioi,Set.inter_eq_right.mpr
    (Set.Ioi_subset_Ioi zero_le_one),rightMellin]

theorem bounded_rightMellin {f : ℝ → ℂ} (hf : Measurable f) (h : ∀ x : ℝ, 1 < x → ‖f x‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (rightMellin f) s := by
  let g := (Ioi (1:ℝ)).indicator f
  have hg : ∀ x : ℝ, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ Ioi (1:ℝ)
    · exact (congrArg norm (indicator_of_mem hx f)).trans_le (h x hx)
    simp [g,hx]
  have hmeas : Measurable g := hf.indicator measurableSet_Ioi
  have hl : LocallyIntegrableOn g (Ioi 0) :=
    ((continuousOn_const (c := (1:ℝ))).locallyIntegrableOn measurableSet_Ioi).mono
      hmeas.aestronglyMeasurable (.of_forall fun x => by simpa using hg x)
  have ht : g =O[atTop] fun x => x^(-(0:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact .of_forall fun x => by simpa using hg x
  have h₀ : g =O[𝓝[>] 0] fun x => x^(-(-s.re-1)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    simp [g,not_lt_of_ge hx.2.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hl ht
    (by simpa using hs) h₀ (by simp)
  rw [show rightMellin f = mellin g ∘ Neg.neg from funext (rightMellin_eq f)]
  exact hd.comp s differentiableAt_id.neg

def floorError (x : ℝ) : ℂ := (⌊x⌋₊ : ℂ) - x

theorem floorError_meas : Measurable floorError := by
  exact ((measurable_of_countable (fun n : ℕ => (n:ℂ))).comp
    measurable_id.nat_floor).sub measurable_ofReal

theorem floorError_bound (x : ℝ) (hx : 1 < x) : ‖floorError x‖ ≤ 1 := by
  rw [floorError,← ofReal_natCast,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Nat.floor_le (zero_le_one.trans hx.le),Nat.lt_floor_add_one x]


theorem rightMellin_bound {f : ℝ → ℂ} (hf : Measurable f)
    (h : ∀ x : ℝ, 1 < x → ‖f x‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(-s-1) * f x) (Ioi 1) ∧
      ‖rightMellin f s‖ ≤ 1/s.re := by
  have hp : -s.re-1 < -1 := by linarith
  have hi := integrableOn_Ioi_rpow_of_lt hp zero_lt_one
  have hd : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 1), ‖(x:ℂ)^(-s-1) * f x‖ ≤ x^(-s.re-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx),
      sub_re,neg_re,one_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hx).le) _)
      (h x hx)
  constructor
  · exact Integrable.mono' hi (by fun_prop) hd
  apply (norm_integral_le_of_norm_le hi hd).trans_eq
  rw [integral_Ioi_rpow_of_lt hp zero_lt_one,Real.one_rpow,sub_add_cancel,neg_div_neg_eq]

theorem linear_rightMellin {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(-s-1) * x) (Ioi 1) ∧
      rightMellin (fun x : ℝ => x) s = 1/(s-1) := by
  have he : EqOn (fun x : ℝ => (x:ℂ)^(-s))
      (fun x : ℝ => (x:ℂ)^(-s-1) * x) (Ioi 1) := by
    intro x hx
    have hx₀ := ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    dsimp only
    rw [← sub_add_cancel (-s) 1,cpow_add _ _ hx₀,cpow_one,sub_add_cancel]
  have hp : (-s).re < -1 := by simpa using hs
  refine ⟨(integrableOn_Ioi_cpow_of_lt hp zero_lt_one).congr_fun he measurableSet_Ioi,?_⟩
  rw [rightMellin,← setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_cpow_of_lt hp zero_lt_one,ofReal_one,one_cpow,
    show -s+1 = -(s-1) by ring,neg_div_neg_eq]

theorem zeta_floor {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * rightMellin (fun x => (⌊x⌋₊ : ℂ)) s := by
  have ho : (fun n : ℕ => ∑ _ ∈ Finset.Icc 1 n, (1:ℝ)) =O[atTop]
      fun n => (n:ℝ)^(1:ℝ) := by
    apply Asymptotics.isBigO_of_le
    intro n
    simp [Nat.card_Icc]
  have hh := LSeries_eq_mul_integral_of_nonneg (fun _ => (1:ℝ)) zero_le_one hs ho
    (fun _ => zero_le_one)
  simp only [ofReal_one,Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,
    nsmul_eq_mul,mul_one] at hh
  rw [← LSeries_one_eq_riemannZeta hs]
  change LSeries (fun _ => (1:ℂ)) s = _
  rw [hh,rightMellin]
  simp only [neg_add_rev,sub_eq_add_neg,add_comm (-1:ℂ)]
  apply congrArg (s * ·)
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => mul_comm _ _


theorem regularZeta_floor_right {s : ℂ} (hs : 1 < s.re) :
    regularZeta s = s + s * (s-1) * rightMellin floorError s := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  have hi := (rightMellin_bound floorError_meas floorError_bound (zero_lt_one.trans hs)).1
  obtain ⟨hl,he⟩ := linear_rightMellin hs
  have hu : rightMellin (fun x => (⌊x⌋₊ : ℂ)) s =
      rightMellin floorError s + rightMellin (fun x : ℝ => x) s := by
    unfold rightMellin
    rw [← integral_add hi hl]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only [floorError]
    ring
  rw [regularZeta_eq hn,zeta_floor hs,hu,he]
  field_simp
  ring

theorem regularZeta_floor {s : ℂ} (hs : 0 < s.re) :
    regularZeta s = s + s * (s-1) * rightMellin floorError s := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hg : DifferentiableOn ℂ (fun s : ℂ => s + s * (s-1) * rightMellin floorError s) U := by
    have hd : DifferentiableOn ℂ (rightMellin floorError) U :=
      fun _ hs => (bounded_rightMellin floorError_meas floorError_bound hs).differentiableWithinAt
    fun_prop
  have hf : AnalyticOnNhd ℂ regularZeta U := fun z _ => regularZeta_diff.analyticAt z
  have ht : (2:ℂ) ∈ U := by show 0 < (2:ℂ).re; norm_num
  refine hf.eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (convex_halfSpace_re_gt 0).isPreconnected ht ?_ hs
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [ho.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)] with z hz
  exact regularZeta_floor_right hz

theorem regularZeta_growth {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖regularZeta s‖ ≤ ‖s‖ + ‖s‖ * (‖s‖+1) * 2 := by
  have hp : 0 < s.re := by linarith
  have h := (rightMellin_bound floorError_meas floorError_bound hp).2
  have hu := h.trans ((div_le_iff₀ hp).mpr (show (1:ℝ) ≤ 2*s.re by linarith))
  rw [regularZeta_floor hp]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  gcongr
  simpa using norm_sub_le s 1

end
end Goldbach
