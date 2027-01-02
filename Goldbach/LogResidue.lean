module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The residue of the logarithmic derivative

We allow multiple zeros of an entire function. A shift of its
logarithmic derivative will realize the Mellin transform needed below.
-/

@[expose] public section

open Complex Filter Set Topology
namespace Goldbach
noncomputable section

theorem logDeriv_affine (s z : ℂ) :
    logDeriv (fun u => u-z) s = 1 / (s-z) := by
  rw [logDeriv_apply,((hasDerivAt_id' s).sub_const z).deriv]

theorem entire_log_residue {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf₁ : f 1 = 1)
    (z : ℂ) : ∃ m : ℕ, (f z = 0 → 0 < m) ∧
      Tendsto (fun s => (s-z) * logDeriv f s) (𝓝[≠] z) (𝓝 (m : ℂ)) := by
  have hn : ¬ ∀ᶠ u in 𝓝 z, f u = 0 := by
    intro h
    have ha : AnalyticOnNhd ℂ f univ := fun s _ => hf.analyticAt s
    have he := ha.eq_of_eventuallyEq
      (g := fun _ => 0) analyticOnNhd_const h
    simp [he] at hf₁
  obtain ⟨m,g,hg,hg₀,he⟩ := (hf.analyticAt z).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have heq : f =ᶠ[𝓝 z] (fun s => (s-z)^m) * g := he
  refine ⟨m,?_,?_⟩
  · intro hf₀
    by_contra! h
    have ht := heq.eq_of_nhds
    simp [hf₀, Nat.eq_zero_of_le_zero h,Ne.symm hg₀] at ht
  have hc : ContinuousAt (logDeriv g) z := hg.deriv.continuousAt.div hg.continuousAt hg₀
  have hl : ContinuousAt (fun s => (m : ℂ) + (s-z) * logDeriv g s) z :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hc)
  have hl' := hl.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  simp only [sub_self,zero_mul,add_zero] at hl'
  refine hl'.congr' ?_
  filter_upwards [(logDeriv_congr_nhds heq).filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg₀).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with s hs hgs hga hne
  have hs₀ : s-z ≠ 0 := sub_ne_zero.mpr hne
  have hd := ((hasDerivAt_id' s).sub_const z).differentiableAt
  rw [hs,logDeriv_mul (f := fun s => (s-z)^m) (g := g) s (pow_ne_zero m hs₀) hgs (hd.pow m) hga.differentiableAt,
    logDeriv_fun_pow hd,logDeriv_affine]
  field_simp


def shiftedLog (f : ℂ → ℂ) (b K : ℝ) (s : ℂ) :=
  -logDeriv f s / s - 1/s + K / (s-b)

theorem pos_re_ne_zero {b : ℝ} {s : ℂ} (hb : 0 ≤ b) (hs : b < s.re) :
    s ≠ 0 ∧ s-(b:ℂ) ≠ 0 := by
  constructor
  · rintro rfl; simpa using hb.trans_lt hs
  · apply sub_ne_zero.mpr
    rintro rfl; simp at hs

theorem shiftedLog_analytic {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b : ℝ}
    (hb : 0 ≤ b) (K : ℝ) (s : ℂ) (hs : b < s.re) (hn : f s ≠ 0) :
    AnalyticAt ℂ (shiftedLog f b K) s := by
  obtain ⟨h₀,h₁⟩ := pos_re_ne_zero hb hs
  have ha := hf.analyticAt s
  have hl : AnalyticAt ℂ (logDeriv f) s := ha.deriv.div ha hn
  have hi : AnalyticAt ℂ (fun t => t) s := analyticAt_id
  have hc (a : ℂ) : AnalyticAt ℂ (fun _ => a) s := analyticAt_const
  have ht : AnalyticAt ℂ (fun t : ℂ => t-b) s := hi.sub (hc b)
  exact ((hl.neg.div hi h₀).sub ((hc 1).div hi h₀)).add ((hc K).div ht h₁)

theorem shiftedLog_residue {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf₁ : f 1 = 1)
    {b : ℝ} (hb : 0 ≤ b) (K : ℝ) (z : ℂ) (hz : b < z.re) :
    ∃ m : ℕ, (f z = 0 → 0 < m) ∧
      Tendsto (fun s => (s-z) * shiftedLog f b K s) (𝓝[≠] z) (𝓝 (-(m : ℂ)/z)) := by
  obtain ⟨h₀,h₁⟩ := pos_re_ne_zero hb hz
  obtain ⟨m,hm,ht⟩ := entire_log_residue hf hf₁ z
  refine ⟨m,hm,?_⟩
  have h : Tendsto (fun s => s) (𝓝[≠] z) (𝓝 z) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h' := ((ht.neg.div h h₀).sub ((h.sub_const z).div h h₀)).add
    (((h.sub_const z).mul_const (K:ℂ)).div (h.sub_const (b:ℂ)) h₁)
  simp only [sub_self,zero_div,zero_mul,sub_zero,add_zero] at h'
  refine h'.congr' (.of_forall fun s => ?_)
  simp only [Pi.div_apply,shiftedLog]
  ring

end
end Goldbach
