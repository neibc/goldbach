module

public import Goldbach.NearMinimum
public import Goldbach.OddCofactor

/-!
# Controlling all distant multipliers in one count

Fixed-width bins share a forced prime product. Its exponential growth pays for the bin index.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem far_parameters {C K : ℝ} (hC : 1 < C) (hK : 1 < K) :
    ∃ a L B : ℝ, 0 < a ∧ 1 < L ∧ 0 < B ∧ a*B = log 2 ∧ C-1 < a*K ∧ a < C-L := by
  have hd := sub_pos.mpr hC
  have h₀ := zero_lt_one.trans hK
  obtain ⟨a,ha,ha'⟩ := exists_between (div_lt_self hd hK)
  have hp := (div_pos hd h₀).trans ha
  obtain ⟨L,hL,hL'⟩ := exists_between (show 1 < C-a by linarith)
  refine ⟨a,L,log 2 / a,hp,hL,div_pos (log_pos (by norm_num)) hp,?_,
    (div_lt_iff₀ h₀).mp ha,by linarith⟩
  exact mul_div_cancel₀ _ hp.ne'

def farBin (U B u : ℝ) : ℕ := ⌊(u-U)/B⌋₊

def farProduct (C L U B : ℝ) (j : ℕ) : ℕ :=
  ∏ p ∈ primeSlice (L*(U+B*j)) (C*(U+B*j)), p

theorem farBin_cover {L U B u : ℝ} (hL : 1 < L) (hB : 0 < B)
    (hU : U+B ≤ L*U) (hu : U ≤ u) :
    U + B*farBin U B u ≤ u ∧ u ≤ L*(U+B*farBin U B u) := by
  have hl := (le_div_iff₀ hB).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hu) hB.le))
  have hr := (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one ((u-U)/B))
  unfold farBin
  have he := le_mul_of_one_le_left (by positivity : 0 ≤ B*(⌊(u-U)/B⌋₊:ℝ)) hL.le
  constructor <;> linarith only [hl,hr,he,hU]

theorem farProduct_dvd {C L U B u : ℝ} (hC : 1 < C) (hL : 1 < L) (hB : 0 < B)
    (hU : U+B ≤ L*U) (hu : U ≤ u) :
    farProduct C L U B (farBin U B u) ∣ ∏ p ∈ primeSlice u (C*u), p := by
  obtain ⟨h₁,h₂⟩ := farBin_cover hL hB hU hu
  unfold farProduct
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨h,hl,hr⟩ := mem_primeSlice.mp hp
  exact mem_primeSlice.mpr ⟨h,h₂.trans_lt hl,hr.trans
    (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hC.le))⟩

theorem farProduct_cost {C L a B : ℝ} (hL : 1 < L) (ha : 0 < a) (hB : 0 < B)
    (he : a*B = log 2) (ha' : a < C-L) :
    ∀ᶠ U : ℝ in atTop, ∀ j : ℕ, a*U + (j:ℝ)*log 2 ≤ log (farProduct C L U B j) := by
  have hC : 0 < C := by linarith
  obtain ⟨M,hM⟩ := ((theta_band_limit hC (zero_lt_one.trans hL)).eventually
    (lt_mem_nhds ha')).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with U hU hu
  intro j
  let v := U+B*j
  have hv : 0 < v := by unfold v; positivity
  have hv' : M ≤ v := hU.trans (le_add_of_nonneg_right (by positivity))
  have h := (lt_div_iff₀ hv).mp (hM v hv')
  have hc : L*v ≤ C*v := mul_le_mul_of_nonneg_right (by linarith) hv.le
  rw [farProduct,log_prime_product (fun _ h => (mem_primeSlice.mp h).1),primeSlice_log hc,← he]
  apply le_trans _ h.le
  unfold v
  exact le_of_eq (by ring)


theorem far_columns {C K : ℝ} (hC : 1 < C) (hK : 1 < K) (γ : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ X : ℝ, 0 < X → ∀ S : Finset ℕ,
      (∀ d ∈ S, d ∈ zeroColumns X (C*X) (X/t^2) ∧ K*t^2 ≤ X/d) →
      (S.card : ℝ) ≤ exp (log X - minPrimeCost C (t^2) - γ*t) := by
  obtain ⟨a,L,B,ha,hL,hB,he,hk,hcost⟩ := far_parameters hC hK
  have hp := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  have ht := hp.const_mul_atTop (zero_lt_one.trans hK)
  filter_upwards [cost_budget (γ := γ) hC ha hk,hp.eventually (eventually_ge_atTop 2),
    ht.eventually (farProduct_cost hL ha hB he hcost),
    ht.eventually (eventually_ge_atTop (B/(L-1)))] with t h₁ ht₂ h₂ h₃
  let U := K*t^2
  have hv : U+B ≤ L*U := by
    have h := (div_le_iff₀ (sub_pos.mpr hL)).mp (show B/(L-1) ≤ U from h₃)
    linarith
  intro X hx S hs
  apply le_trans _ (show exp (log X-a*U) ≤ exp (log X - minPrimeCost C (t^2) - γ*t) from
    Real.exp_le_exp.mpr (by unfold U; linarith))
  apply cofactor_count (farProduct C L U B) (fun d => farBin U B (X/d))
  intro d hd
  obtain ⟨hmem,hhi⟩ := hs d hd
  obtain ⟨hd₀,hdx,_,_,hdv⟩ := silent_cost hC hx ht₂ hmem
  exact ⟨hd₀,hdx,(mem_zeroColumns.mp hmem).2.2.1,
    (farProduct_dvd hC hL hB hv hhi).trans hdv,h₂ _⟩

end
end Goldbach
