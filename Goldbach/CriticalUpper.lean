module

public import Goldbach.FarDivisors

/-!
# An upper bound at the square-root scale

The ordinary prime number theorem suffices to force the same
composite-blocking term as in the construction of missing columns.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem near_forced_divisors {C r ε : ℝ} {k : ℕ} (hC : 1 < C) (hr : 1 < r)
    (hk : √C-ε < √C/r - √C/r^(k+1)) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℝ, 0 < X →
      ∀ d ∈ zeroColumns X (C*X) (X/t^2), X/d ≤ C/r^2*t^2 → 0 < d ∧ (d : ℝ) ≤ X ∧
        ∃ m ∈ forcedCodes C r t k, m ∣ d ∧
          minPrimeCost C (t^2) + (√C-ε)*t ≤ log m := by
  have hc := zero_lt_one.trans hC
  have ha := sqrt_pos.mpr hc
  have hpow := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  filter_upwards [eventually_gt_atTop 0, hpow.eventually (eventually_ge_atTop 2),
    bands_bounded ha hr k,
    pair_weight ha hr hk] with t ht ht' hb hw
  intro X hx d hd hhi
  obtain ⟨hp,hdx,hlo,_,hdv⟩ := silent_cost hC hx ht' hd
  have hhi' : X/d ≤ C*t^2 :=
    hhi.trans (mul_le_mul_of_nonneg_right (div_le_self hc.le (one_le_pow₀ hr.le)) (sq_nonneg _))
  obtain ⟨_,_,ho,hs,_⟩ := mem_zeroColumns.mp hd
  have he : (√C)^2 = C := sq_sqrt hc.le
  obtain ⟨J,hJ,hJ'⟩ := band_choice ha hr ht hp ho hs (by rwa [he]) hlo (by rwa [he]) hb
  exact ⟨hp,hdx,encode_forced hC ht hp hlo hhi' (fun _ h => mem_chosen_bounds hb h)
    (hw J) hJ hJ' hdv⟩

theorem critical_few {C ε : ℝ} (hC : 1 < C) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℝ, 0 < X →
      ((zeroColumns X (C*X) (X/t^2)).card : ℝ) ≤
      exp (log X - minPrimeCost C (t^2) - (√C-ε)*t) := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨r,hr,hr',k,hk⟩ := pair_parameters (show 1 < √C from
    Real.lt_sqrt_of_sq_lt (by simpa using hC)) hd
  have hc := zero_lt_one.trans hC
  have hr₀ := zero_lt_one.trans hr
  have hr₂ : 1 < C/r^2 := by
    rw [one_lt_div (by positivity : 0 < r^2)]
    nlinarith [sq_sqrt hc.le]
  filter_upwards [near_forced_divisors hC hr hk,
    forcedCodes_card (C := C) (r := r) hd k,far_columns hC hr₂ (√C-2*δ),
    (tendsto_id.const_mul_atTop hd).eventually (eventually_ge_atTop (log 2))]
    with t ht hcodes hfar ht₂
  intro X hx
  let Z := zeroColumns X (C*X) (X/t^2)
  let p (d : ℕ) := X/d ≤ C/r^2*t^2
  have h₁ : ((Z.filter p).card : ℝ) ≤
      exp (log X - minPrimeCost C (t^2) - (√C-2*δ)*t) := by
    have hm := cover_count (S := Z.filter p)
      (fun d hd' => ht X hx d (mem_filter.mp hd').1 (mem_filter.mp hd').2)
    apply hm.trans
    refine (mul_le_mul_of_nonneg_right hcodes (exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  have h₂ := hfar X hx (Z.filter fun d => ¬p d)
    (fun _ h => ⟨(mem_filter.mp h).1,(not_le.mp (mem_filter.mp h).2).le⟩)
  rw [← card_filter_add_card_filter_not (s := Z) p,Nat.cast_add]
  apply (add_le_add h₁ h₂).trans
  rw [← two_mul,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_add,Real.exp_le_exp,
    Real.exp_log (by norm_num : (0:ℝ)<2)]
  change log 2 ≤ δ*t at ht₂
  unfold δ at ht₂ ⊢
  linarith only [ht₂]

theorem critical_empty {C ε : ℝ} (hC : 1 < C) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℝ, 0 < X →
      log X - minPrimeCost C (t^2) < (√C-ε)*t →
      zeroColumns X (C*X) (X/t^2) = ∅ := by
  filter_upwards [critical_few hC he] with t ht
  intro X hx h
  have hc := (ht X hx).trans_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr h))
  have hn : (zeroColumns X (C*X) (X/t^2)).card < 1 := by exact_mod_cast hc
  exact Finset.card_eq_zero.mp (by omega)

end
end Goldbach
