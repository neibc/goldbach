module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Reciprocal prime mass in a band of powers

Each full dyadic interval (y, 2y] in (A, B] contributes at least
1 / (4 log B) once A is large. The resulting bound for A = X^u
and B = X^v depends only on u/v. The onset can depend on both exponents.
-/

@[expose] public section

open Finset Filter Real
namespace Goldbach
noncomputable section

/-- Primes in the half-open band (X^u, X^v]. -/
def primeBand (X u v : ℝ) : Finset ℕ :=
  ⌊X ^ v⌋₊.primesLE \ ⌊X ^ u⌋₊.primesLE

theorem mem_primeBand {X u v : ℝ} {p : ℕ} (hx : 1 < X) :
    p ∈ primeBand X u v ↔ p.Prime ∧ X ^ u < (p : ℝ) ∧ (p : ℝ) ≤ X ^ v := by
  have hx0 := zero_le_one.trans hx.le
  rw [primeBand, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE,
    Nat.le_floor_iff (Real.rpow_nonneg hx0 v), Nat.le_floor_iff (Real.rpow_nonneg hx0 u)]
  constructor
  · rintro ⟨⟨h, hp⟩, hn⟩
    exact ⟨hp, lt_of_not_ge fun hu => hn ⟨hu, hp⟩, h⟩
  · rintro ⟨hp, hu, hv⟩
    exact ⟨⟨hv, hp⟩, fun h => hu.not_ge h.1⟩

/-- A uniform dyadic lower bound at all sufficiently large real scales. -/
theorem theta_dyadic_lower :
    ∀ᶠ y : ℝ in atTop, y / 2 ≤ Chebyshev.theta (2 * y) - Chebyshev.theta y := by
  have ht := Chebyshev.tendsto_theta_div_atTop
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    (ht.eventually_const_lt (show (7 : ℝ) / 8 < 1 by norm_num))
  filter_upwards [eventually_ge_atTop Y, eventually_gt_atTop 0,
    ht.eventually_lt_const (show (1 : ℝ) < 5 / 4 by norm_num)] with y hy hpos hle
  have h₁ := (lt_div_iff₀ (show 0 < 2 * y by positivity)).mp (hY (2 * y) (by linarith))
  have h₂ := (div_lt_iff₀ hpos).mp hle
  linarith only [h₁, h₂]

/-- Sum over primes at most x, including the upper endpoint. -/
def primeRecipTo (x : ℝ) : ℝ := ∑ p ∈ ⌊x⌋₊.primesLE, (1 : ℝ) / p

theorem primeRecipTo_mono : Monotone primeRecipTo := by
  intro x y hxy
  exact sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hxy))
    (fun _ _ _ => by positivity)

/-- Compare every logarithmic prime weight in the interval with its reciprocal weight. -/
theorem primeRecip_dyadic_step {y B : ℝ} (hy : 0 < y) (hB : 1 < B) (hyB : 2 * y ≤ B)
    (hθ : y / 2 ≤ Chebyshev.theta (2 * y) - Chebyshev.theta y) :
    1 ≤ 4 * log B * (primeRecipTo (2 * y) - primeRecipTo y) := by
  have hs : ⌊y⌋₊.primesLE ⊆ ⌊2 * y⌋₊.primesLE :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have h : y / 2 ≤ 2 * y * log B * (primeRecipTo (2 * y) - primeRecipTo y) := by
    refine hθ.trans ?_
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
      primeRecipTo, primeRecipTo, ← sum_sdiff_eq_sub hs, ← sum_sdiff_eq_sub hs, mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpy, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
    have hple := (Nat.le_floor_iff (show 0 ≤ 2 * y by positivity)).mp hpy
    rw [mul_one_div, le_div_iff₀ hp0]
    exact (mul_le_mul (log_le_log hp0 (hple.trans hyB)) hple hp0.le
      (log_nonneg hB.le)).trans_eq (mul_comm _ _)
  apply (mul_le_mul_iff_left₀ hy).mp
  linarith only [h]

/-- Telescope the disjoint dyadic intervals starting at A. -/
theorem primeRecip_dyadic_count {A B : ℝ} (ha : 0 < A) (hb : 1 < B)
    (hθ : ∀ y : ℝ, A ≤ y → y / 2 ≤ Chebyshev.theta (2 * y) - Chebyshev.theta y)
    (n : ℕ) (hn : A * 2 ^ n ≤ B) :
    (n : ℝ) ≤ 4 * log B * (primeRecipTo (A * 2 ^ n) - primeRecipTo A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hge : A ≤ A * 2 ^ n := le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
    have hpos := ha.trans_le hge
    have he : A * 2 ^ (n + 1) = 2 * (A * 2 ^ n) := by
      rw [pow_succ]
      ring
    rw [he] at hn ⊢
    rw [Nat.cast_succ]
    have hs := primeRecip_dyadic_step hpos hb hn (hθ _ hge)
    have hi := ih (by linarith only [hn, hpos])
    linarith only [hs, hi]

/-- Once the logarithmic width allows at least two dyadic intervals,
the full intervals account for at least half of that width. -/
theorem primeRecip_interval {A B : ℝ} (ha : 0 < A) (hb : 1 < B)
    (hθ : ∀ y : ℝ, A ≤ y → y / 2 ≤ Chebyshev.theta (2 * y) - Chebyshev.theta y)
    (hwidth : 2 * log 2 ≤ log B - log A) :
    log B - log A ≤ 8 * log 2 * log B * (primeRecipTo B - primeRecipTo A) := by
  have h2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  let q := (log B - log A) / log 2
  let n := ⌊q⌋₊
  have hq : 2 ≤ q := (le_div_iff₀ h2).mpr hwidth
  have hn : (n : ℝ) ≤ q := Nat.floor_le (by linarith only [hq])
  have hlow : q ≤ 2 * n := by
    have hf : q < (n : ℝ) + 1 := Nat.lt_floor_add_one q
    linarith only [hq, hf]
  have hupper := (le_div_iff₀ h2).mp hn
  have hfit : A * 2 ^ n ≤ B := by
    apply (log_le_log_iff (by positivity) (zero_lt_one.trans hb)).mp
    rw [log_mul ha.ne' (by positivity), log_pow]
    linarith only [hupper]
  have hsum := primeRecip_dyadic_count ha hb hθ n hfit
  have hbound := hsum.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (primeRecipTo_mono hfit) (le_refl (primeRecipTo A)))
    (mul_nonneg (by norm_num) (log_nonneg hb.le)))
  have hp := mul_le_mul_of_nonneg_right hbound h2.le
  have hlen := (div_le_iff₀ h2).mp hlow
  linarith only [hp, hlen]

/-- Reciprocal prime mass for two fixed positive exponents. -/
theorem prime_band_fixed {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∀ᶠ X : ℝ in atTop,
      (v - u) / (8 * log 2 * v) ≤ ∑ p ∈ primeBand X u v, (1 : ℝ) / p := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp theta_dyadic_lower
  have h2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hv := hu.trans huv
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop hu).eventually (eventually_ge_atTop Y),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * log 2 / (v - u)))]
    with X hx hy hlog
  have hx0 := zero_lt_one.trans hx
  have hw : 2 * log 2 ≤ log (X ^ v) - log (X ^ u) := by
    rw [log_rpow hx0, log_rpow hx0]
    linarith only [(div_le_iff₀ (sub_pos.mpr huv)).mp hlog]
  have h := primeRecip_interval (Real.rpow_pos_of_pos hx0 u) (one_lt_rpow hx hv)
    (fun y hxy => hY y (hy.trans hxy)) hw
  rw [log_rpow hx0, log_rpow hx0] at h
  have hs : ⌊X ^ u⌋₊.primesLE ⊆ ⌊X ^ v⌋₊.primesLE :=
    Nat.primesLE_mono (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le huv.le))
  rw [primeBand, sum_sdiff_eq_sub hs]
  apply (div_le_iff₀ (by positivity : 0 < 8 * log 2 * v)).mpr
  apply (mul_le_mul_iff_left₀ (log_pos hx)).mp
  unfold primeRecipTo at h
  linarith only [h]

/-- The positive lower bound is independent of l. The threshold on X may depend on l. -/
theorem prime_band_mass {α : ℝ} (ha : 0 < α) (hb : α < 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℕ, 0 < l → ∀ᶠ X : ℝ in atTop,
      δ ≤ ∑ p ∈ primeBand X (α / (l : ℝ)) ((1 / 2 : ℝ) / l), (1 : ℝ) / p := by
  have h2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  refine ⟨(1 / 2 - α) / (8 * log 2 * (1 / 2)),
    div_pos (sub_pos.mpr hb) (by positivity), ?_⟩
  intro l hl
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have he : (1 / 2 - α) / (8 * log 2 * (1 / 2)) =
      (1 / 2 / l - α / l) / (8 * log 2 * (1 / 2 / l)) := by
    field_simp
  rw [he]
  exact prime_band_fixed (div_pos ha hl') (div_lt_div_of_pos_right hb hl')

end
end Goldbach
