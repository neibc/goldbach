module

public import Goldbach.ColumnCodes

/-!
# An upper bound at the square-root scale

The ordinary prime number theorem suffices to force the same
composite-blocking term as in the construction of missing columns.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem forced_divisors {C r ε : ℝ} {k : ℕ} (hC : 1 < C) (hr : 1 < r)
    (hr' : r < √C) (hk : √C-ε < √C/r - √C/r^(k+1)) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℝ, 0 < X → log X ≤ (C-1)*t^2 →
      ∀ d ∈ zeroColumns X (C*X) (X/t^2), 0 < d ∧ (d : ℝ) ≤ X ∧
        ∃ m ∈ forcedCodes C r t k, m ∣ d ∧
          minPrimeCost C (t^2) + (√C-ε)*t ≤ log m := by
  have hc := zero_lt_one.trans hC
  have ha := sqrt_pos.mpr hc
  have hr₀ := zero_lt_one.trans hr
  have hr₂ : 1 < C/r^2 := by
    rw [one_lt_div (by positivity : 0 < r^2)]
    nlinarith [sq_sqrt hc.le]
  have hpow := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  filter_upwards [eventually_gt_atTop 0, hpow.eventually (eventually_ge_atTop 2),
    hpow.eventually (intervalPrimeCost_window hC hr₂),bands_bounded ha hr k,
    pair_weight ha hr hk] with t ht ht' hwin hb hw
  intro X hx hX d hd
  obtain ⟨hp,hdx,hlo,hp',hdv⟩ := silent_cost hC hx ht' hd
  have hhi : X/d ≤ C/r^2*t^2 := by
    have h := hwin (X/d) hlo (hp'.trans hX)
    change X/d+1 ≤ C/r^2*t^2 at h
    linarith
  have hhi' : X/d ≤ C*t^2 :=
    hhi.trans (mul_le_mul_of_nonneg_right (div_le_self hc.le (one_le_pow₀ hr.le)) (sq_nonneg _))
  obtain ⟨_,_,ho,hs,hz⟩ := mem_zeroColumns.mp hd
  have he : (√C)^2 = C := sq_sqrt hc.le
  obtain ⟨J,hJ,hJ'⟩ := band_choice ha hr ht hp ho hs (by rwa [he]) hlo (by rwa [he]) hb
  exact ⟨hp,hdx,encode_forced hC ht hp hlo hhi' (fun _ h => mem_chosen_bounds hb h)
    (hw J) hJ hJ' hdv⟩

theorem critical_few {C ε : ℝ} (hC : 1 < C) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℝ, 0 < X → log X ≤ (C-1)*t^2 →
      ((zeroColumns X (C*X) (X/t^2)).card : ℝ) ≤
      exp (log X - minPrimeCost C (t^2) - (√C-ε)*t) := by
  obtain ⟨r,hr,hr',k,hk⟩ := pair_parameters (show 1 < √C by exact Real.lt_sqrt_of_sq_lt (by simpa using hC)) (half_pos he)
  filter_upwards [forced_divisors hC hr hr' hk,
    forcedCodes_card (C := C) (r := r) (half_pos he) k] with t ht hcodes
  intro X hx hX
  apply (cover_count (ht X hx hX)).trans
  refine (mul_le_mul_of_nonneg_right hcodes (exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem critical_empty {C ε : ℝ} (hC : 1 < C) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℝ, 0 < X → log X ≤ (C-1)*t^2 →
      log X - minPrimeCost C (t^2) < (√C-ε)*t →
      zeroColumns X (C*X) (X/t^2) = ∅ := by
  filter_upwards [critical_few hC he] with t ht
  intro X hx hX h
  have hc := (ht X hx hX).trans_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr h))
  have hn : (zeroColumns X (C*X) (X/t^2)).card < 1 := by exact_mod_cast hc
  exact Finset.card_eq_zero.mp (by omega)

end
end Goldbach
