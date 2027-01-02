module

public import Goldbach.ZeroColumns

/-!
# An upper bound on the number of zero columns

For d indexing a zero column write i = ceil(X/d). The primes in
(i,v*i] for a fixed v slightly below C divide d. Record i and the
remaining quotient. This is an injection and i is at most logarithmic.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem theta_slice_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ => (Chebyshev.theta (t*x) - Chebyshev.theta x) / x)
      atTop (𝓝 (t-1)) := by
  have h := Chebyshev.tendsto_theta_div_atTop
  simpa only [sub_div, one_mul] using (scale_ratio_limit ht h).sub h

def forcedProduct (v : ℝ) (i : ℕ) : ℕ :=
  ∏ p ∈ primeSlice (i : ℝ) (v*i), p

theorem forcedProduct_pos (v : ℝ) (i : ℕ) : 0 < forcedProduct v i :=
  prod_pos fun _ hp => (mem_primeSlice.mp hp).1.pos

theorem forcedProduct_log {v : ℝ} (hv : 1 < v) (i : ℕ) :
    log (forcedProduct v i) = Chebyshev.theta (v*i) - Chebyshev.theta i := by
  unfold forcedProduct
  rw [log_prime_product (fun p hp => (mem_primeSlice.mp hp).1)]
  exact primeSlice_log (le_mul_of_one_le_left (Nat.cast_nonneg _) hv.le)

/-- Rounding the multiplier up loses only a fixed amount of room. -/
theorem forcedProduct_eventually {v C a : ℝ}
    (hv : 1 < v) (hvC : v < C) (ha : a < v - 1) :
    ∀ᶠ u : ℝ in atTop, 2 ≤ (⌈u⌉₊ : ℝ) ∧
      v * (⌈u⌉₊ : ℝ) ≤ C * u ∧
      a * (⌈u⌉₊ : ℝ) ≤ log (forcedProduct v ⌈u⌉₊) := by
  have hv₀ := zero_lt_one.trans hv
  obtain ⟨M,hM⟩ :=
    ((theta_slice_limit hv₀).eventually (lt_mem_nhds ha)).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 2,
    eventually_ge_atTop (v/(C-v))] with u hu hu₂ hu'
  have h := Nat.le_ceil u
  refine ⟨hu₂.trans h,?_,?_⟩
  · have h₁ := (div_le_iff₀ (sub_pos.mpr hvC)).mp hu'
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by linarith : 0 ≤ u)).le hv₀.le
    linarith
  · rw [forcedProduct_log hv]
    have h₁ := hM _ (hu.trans h)
    exact ((lt_div_iff₀ (by linarith : 0 < (⌈u⌉₊ : ℝ))).mp h₁).le

theorem forcedProduct_dvd {X C v : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (ho : Odd d) (hs : Squarefree d) (hz : silent X (C*X) d)
    (hu : 2 ≤ (⌈X/d⌉₊ : ℝ)) (hv : v * (⌈X/d⌉₊ : ℝ) ≤ C * (X/d)) :
    forcedProduct v ⌈X/d⌉₊ ∣ d := by
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  apply silent_forces_primes hd ho hs hz hu
  · rw [mul_comm]
    exact (div_le_iff₀ hd₀).mp (Nat.le_ceil _)
  · rw [← mul_div_assoc] at hv
    rw [mul_comm]
    exact (le_div_iff₀ hd₀).mp hv

/-- Encoding by an index and a quotient. -/
theorem divisor_quotient_count {S : Finset ℕ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (i f : ℕ → ℕ) (h : ∀ d ∈ S, 1 ≤ i d ∧ (i d : ℝ) ≤ r ∧
      f (i d) ∣ d ∧ 1 ≤ d / f (i d) ∧ ((d / f (i d) : ℕ) : ℝ) ≤ s) :
    (S.card : ℝ) ≤ r * s := by
  let T := Icc 1 ⌊r⌋₊ ×ˢ Icc 1 ⌊s⌋₊
  have hcard : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun d => (i d,d / f (i d)))
    · intro d hd
      obtain ⟨hi,hi',_,hq,hq'⟩ := h d hd
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hi,Nat.le_floor hi'⟩,mem_Icc.mpr ⟨hq,Nat.le_floor hq'⟩⟩
    · intro d hd e he hh
      obtain ⟨hi,hq⟩ := Prod.mk.inj hh
      calc
        d = d / f (i d) * f (i d) := (Nat.div_mul_cancel (h d hd).2.2.1).symm
        _ = e / f (i e) * f (i e) := congrArg₂ (· * ·) hq (congrArg f hi)
        _ = e := Nat.div_mul_cancel (h e he).2.2.1
  simp only [T,card_product,Nat.card_Icc,Nat.add_sub_cancel] at hcard
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (Nat.floor_le hr) (Nat.floor_le hs) (Nat.cast_nonneg _) hr

/-- Counting the choices of integer ceiling and quotient gives the desired
power with a logarithmic factor. -/
theorem zeroColumns_count {C c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (haC : a < C - 1) :
    ∀ᶠ X : ℝ in atTop,
      ((zeroColumns X (C*X) (X/(c*log X))).card : ℝ) ≤
        (log X / a) * X ^ (1-a*c) := by
  obtain ⟨v,hv,hvC⟩ := exists_between (show a+1 < C by linarith)
  obtain ⟨M,hM⟩ := (forcedProduct_eventually (a := a)
    (show 1 < v by linarith) hvC (by linarith)).exists_forall_of_atTop
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_log_atTop.const_mul_atTop hc).eventually (eventually_ge_atTop (max M 1))]
    with X hX hY
  have hx := zero_lt_one.trans hX
  have hY' : max M 1 ≤ c * log X := hY
  obtain ⟨hM',hY₁⟩ := max_le_iff.mp hY'
  have hY₀ := zero_lt_one.trans_le hY₁
  apply divisor_quotient_count (div_nonneg (log_nonneg hX.le) ha.le)
    (rpow_nonneg hx.le _) (fun d => ⌈X/d⌉₊) (forcedProduct v)
  intro d hd
  obtain ⟨hd,hd',ho,hs,hz⟩ := mem_zeroColumns.mp hd
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdx := hd'.trans (div_le_self hx.le hY₁)
  have hdu : c * log X ≤ X / d :=
    (le_div_iff₀ hd₀).mpr (by rw [mul_comm]; exact (le_div_iff₀ hY₀).mp hd')
  obtain ⟨hu,hv',hl⟩ := hM _ (hM'.trans hdu)
  let i := ⌈X/d⌉₊
  let p := forcedProduct v i
  have hdiv : p ∣ d := forcedProduct_dvd hd ho hs hz hu hv'
  have hp := forcedProduct_pos v i
  have hpd : p ≤ d := Nat.le_of_dvd hd hdiv
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpx : (p : ℝ) ≤ X := (Nat.cast_le.mpr hpd).trans hdx
  have himax : (i : ℝ) ≤ log X / a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact hl.trans (log_le_log hp₀ hpx)
  have hmin : X ^ (a*c) ≤ (p : ℝ) := by
    rw [Real.rpow_def_of_pos hx, ← log_le_log_iff (exp_pos _) hp₀, log_exp]
    calc
      log X * (a*c) = a * (c * log X) := by ring
      _ ≤ a * (i : ℝ) := mul_le_mul_of_nonneg_left (hdu.trans (Nat.le_ceil _)) ha.le
      _ ≤ log p := hl
  have hi : 1 ≤ i := by
    have : (1 : ℝ) ≤ i := hY₁.trans (hdu.trans (Nat.le_ceil _))
    exact_mod_cast this
  refine ⟨hi,himax,hdiv,Nat.div_pos hpd hp,?_⟩
  change ((d / p : ℕ) : ℝ) ≤ X ^ (1-a*c)
  rw [Real.rpow_sub hx,Real.rpow_one]
  apply le_trans _ (div_le_div_of_nonneg_left hx.le (Real.rpow_pos_of_pos hx _) hmin)
  rw [le_div_iff₀ hp₀, ← Nat.cast_mul, Nat.div_mul_cancel hdiv]
  exact hdx

theorem log_mul_small {k t : ℝ} (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, k * log X < X ^ t := by
  have h := ((isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero.const_mul k)
  filter_upwards [h.eventually (gt_mem_nhds (show k*0 < 1 by simp)),
    eventually_gt_atTop 0] with X hX hx
  change k * (log X / X ^ t) < 1 at hX
  rwa [← mul_div_assoc, div_lt_iff₀ (Real.rpow_pos_of_pos hx _), one_mul] at hX

/-- First-order upper exponent. It may be negative, in which case there
are eventually no zero columns at all. -/
theorem zeroColumns_upper {C c β : ℝ} (hC : 1 < C) (hc : 0 < c)
    (hβ : 1 - c*(C-1) < β) :
    ∀ᶠ X : ℝ in atTop, ((zeroColumns X (C*X) (X/(c*log X))).card : ℝ) < X ^ β := by
  have ho : max 0 ((1-β)/c) < C-1 := by
    rw [max_lt_iff,div_lt_iff₀ hc]
    constructor <;> linarith
  obtain ⟨a,ha,haC⟩ := exists_between ho
  obtain ⟨ha,ha'⟩ := max_lt_iff.mp ha
  have hb : 0 < β-(1-a*c) := by linarith [(div_lt_iff₀ hc).mp ha']
  filter_upwards [zeroColumns_count hc ha haC, log_mul_small (k := 1/a) hb,
    eventually_gt_atTop 0] with X hcount hlog hx
  refine hcount.trans_lt ?_
  have he : log X / a < X ^ (β-(1-a*c)) := by
    convert hlog using 1
    ring
  have h := mul_lt_mul_of_pos_right he (Real.rpow_pos_of_pos hx (1-a*c))
  rwa [← Real.rpow_add hx, sub_add_cancel] at h

/-- The upper side of the zero-column transition. This does not assert
full column rank. -/
theorem zeroColumns_eventually_empty {C c : ℝ} (hC : 1 < C) (hc : 0 < c)
    (h : 1 < c*(C-1)) :
    ∀ᶠ X : ℝ in atTop, zeroColumns X (C*X) (X/(c*log X)) = ∅ := by
  filter_upwards [zeroColumns_upper (β := 0) hC hc (by linarith)] with X hX
  rw [Real.rpow_zero] at hX
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hX)))

end
end Goldbach
