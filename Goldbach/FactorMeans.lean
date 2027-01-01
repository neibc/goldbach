module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Conditioning a finite divisor sum on one coordinate

The two coefficient arrays may have different cutoffs. Everything below is finite.
The normalization targets and their errors are inputs to the last estimates.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

/-- Positive divisors under a cutoff, subject only to a coprimality test. -/
def coprimeRange (D h : ℕ) : Finset ℕ := (Icc 1 D).filter (fun d => d.Coprime h)

def factorMean (D h : ℕ) (w : ℕ → ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ coprimeRange D h, F d / (w d : ℝ)

def ordinaryMean (D h : ℕ) (F : ℕ → ℝ) : ℝ := factorMean D h id F

def totientMean (D h : ℕ) (F : ℕ → ℝ) : ℝ := factorMean D h Nat.totient F

def reducedDensity (n : ℕ) : ℝ := (n.totient : ℝ) / n

def totientRatio (n : ℕ) : ℝ := (n : ℝ) / n.totient

def compatibleDivisors (D E N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 D) ×ˢ (Icc 1 E)).filter (fun z => (z.1 * z.2).Coprime N ∧ z.1.Coprime z.2)

/-- The density term at a fixed pair of arguments. -/
def pairMean (D E N : ℕ) (F G : ℕ → ℝ) : ℝ :=
  reducedDensity N * ∑ z ∈ compatibleDivisors D E N, F z.1 * G z.2 / ((z.1 : ℝ) * z.2)

theorem compatible_of_reflection {n m d e N : ℕ} (hs : n + m = N)
    (h : n.Coprime N) (hd : d ∣ n) (he : e ∣ m) :
    (d * e).Coprime N ∧ d.Coprime e := by
  have hnm : n.Coprime m := Nat.coprime_add_self_right.mp (by rwa [add_comm, hs])
  have hm : m.Coprime N := by rw [← hs, Nat.coprime_add_self_right]; exact hnm.symm
  exact ⟨Nat.coprime_mul_iff_left.mpr ⟨h.of_dvd_left hd, hm.of_dvd_left he⟩,
    (hnm.of_dvd_left hd).of_dvd_right he⟩

/-- One residue class for the two divisor conditions and the inclusion-exclusion divisor. -/
theorem compatible_crt {N d e r : ℕ} (hd : 0 < d) (he : 0 < e) (hr : 0 < r)
    (hrN : r ∣ N) (hN : (d * e).Coprime N) (hde : d.Coprime e) :
    ∃ z < d * e * r, ∀ n ≤ N,
      (d ∣ n ∧ e ∣ N - n ∧ r ∣ n) ↔ Nat.ModEq (d * e * r) n z := by
  obtain ⟨hdN, heN⟩ := Nat.coprime_mul_iff_left.mp hN
  have hdr := hdN.of_dvd_right hrN
  have h : (d * r).Coprime e :=
    Nat.coprime_mul_iff_left.mpr ⟨hde, (heN.of_dvd_right hrN).symm⟩
  rw [mul_right_comm d e r]
  refine ⟨Nat.chineseRemainder h 0 N,
    Nat.chineseRemainder_lt_mul h 0 N (mul_pos hd hr).ne' he.ne', ?_⟩
  intro n hn
  rw [← Nat.modEq_iff_dvd' hn, ← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  constructor
  · rintro ⟨hn₁, hn₂, hn₃⟩
    exact Nat.chineseRemainder_modEq_unique h
      ((Nat.modEq_and_modEq_iff_modEq_mul hdr).mp ⟨hn₁, hn₃⟩) hn₂
  · intro hz
    obtain ⟨h₁, h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul h).mpr hz
    obtain ⟨h₃, h₄⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hdr).mpr
      (h₁.trans (Nat.chineseRemainder h 0 N).property.1)
    exact ⟨h₃, h₂.trans (Nat.chineseRemainder h 0 N).property.2, h₄⟩

/-- The density factor from inclusion-exclusion is exactly the reduced residue density. -/
theorem moebius_density (N : ℕ) :
    ∑ r ∈ N.divisors, (ArithmeticFunction.moebius r : ℝ) / r = reducedDensity N := by
  by_cases hN : N = 0
  · simp [hN, reducedDensity]
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (n.totient : ℝ)) (g := fun n => (n : ℝ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n) N (Nat.pos_of_ne_zero hN)
  rw [Nat.sum_divisorsAntidiagonal (fun x y => (ArithmeticFunction.moebius x : ℝ) * y)] at h
  rw [reducedDensity, ← h, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [Nat.cast_div_charZero (Nat.mem_divisors.mp hr).1]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp

/-- Interval discrepancy for a single residue class. -/
theorem residue_count_error {a b q : ℕ} (hab : a ≤ b) (hq : 0 < q) (z : ℕ) :
    |(((Ico a b).filter (fun n => Nat.ModEq q n z)).card : ℝ) -
      ((b : ℝ) - a) / q| ≤ 1 := by
  let x : ℚ := ((a : ℚ) - z) / q
  let y : ℚ := ((b : ℚ) - z) / q
  have hxy : x ≤ y := div_le_div_of_nonneg_right
    (sub_le_sub_right (show (a : ℚ) ≤ b by exact_mod_cast hab) _) (by positivity)
  have h := Nat.Ico_filter_modEq_card a b hq z
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hxy))] at h
  have hc : (((Ico a b).filter (fun n => Nat.ModEq q n z)).card : ℚ) =
      (⌈y⌉ : ℚ) - ⌈x⌉ := by exact_mod_cast h
  have hcount : |(((Ico a b).filter (fun n => Nat.ModEq q n z)).card : ℚ) -
      ((b : ℚ) - a) / q| ≤ 1 := by
    rw [hc, show ((b : ℚ) - a) / q = y - x by unfold x y; ring]
    exact abs_le.mpr ⟨by linarith [Int.le_ceil y, Int.ceil_lt_add_one x],
      by linarith [Int.le_ceil x, Int.ceil_lt_add_one y]⟩
  have hcount' := (Rat.cast_le (K := ℝ)).mpr hcount
  push_cast at hcount'
  exact hcount'

/-- Inclusion-exclusion on the first coordinate. -/
theorem coprime_moebius {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (if n.Coprime N then (1 : ℝ) else 0) =
      ∑ r ∈ N.divisors, if r ∣ n then (ArithmeticFunction.moebius r : ℝ) else 0 := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k => if k = 1 then (1 : ℝ) else 0) (g := fun _ => (1 : ℝ))).mp
    (fun k hk => by simp [Nat.mem_divisors, hk.ne']) _ (Nat.gcd_pos_of_pos_right n hN)
  rw [Nat.sum_divisorsAntidiagonal (fun x _ => (ArithmeticFunction.moebius x : ℝ) * 1)] at h
  have he : N.divisors.filter (fun r => r ∣ n) = (n.gcd N).divisors := by
    ext r
    simp [Nat.mem_divisors, hN.ne', (Nat.gcd_pos_of_pos_right n hN).ne',
      Nat.dvd_gcd_iff, and_comm]
  rw [← sum_filter, he]
  simpa [Nat.Coprime] using h.symm

/-- Count the two divisibility conditions on a half-open integer interval. -/
def pairCount (a b N d e : ℕ) : ℝ :=
  (((Ico a b).filter (fun n => d ∣ n ∧ e ∣ N - n ∧ n.Coprime N)).card : ℝ)

theorem pairCount_inclusion {N : ℕ} (hN : 0 < N) (a b d e : ℕ) :
    pairCount a b N d e = ∑ r ∈ N.divisors, (ArithmeticFunction.moebius r : ℝ) *
      (((Ico a b).filter (fun n => d ∣ n ∧ e ∣ N - n ∧ r ∣ n)).card : ℝ) := by
  unfold pairCount
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm (s := N.divisors)]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : d ∣ n
  · by_cases he : e ∣ N - n
    · simpa [hd, he] using coprime_moebius hN n
    · simp [he]
  · simp [hd]

/-- Uniform interval error after inclusion-exclusion, before varying any coefficients. -/
theorem pairCount_error {N a b d e : ℕ} (hN : 0 < N) (hab : a ≤ b) (hb : b ≤ N + 1)
    (hd : 0 < d) (he : 0 < e) (hc : (d * e).Coprime N) (hde : d.Coprime e) :
    |pairCount a b N d e - reducedDensity N * (((b : ℝ) - a) / ((d : ℝ) * e))| ≤
      (N.divisors.card : ℝ) := by
  rw [pairCount_inclusion hN, ← moebius_density, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hcard : (N.divisors.card : ℝ) = ∑ _ ∈ N.divisors, (1 : ℝ) := by simp
  rw [hcard]
  refine sum_le_sum fun r hr => ?_
  have hr' := Nat.pos_of_mem_divisors hr
  obtain ⟨z, _, hz⟩ := compatible_crt hd he hr' (Nat.mem_divisors.mp hr).1 hc hde
  have hset : (Ico a b).filter (fun n => d ∣ n ∧ e ∣ N - n ∧ r ∣ n) =
      (Ico a b).filter (fun n => Nat.ModEq (d * e * r) n z) := by
    refine filter_congr fun n hn => hz n ?_
    have := (mem_Ico.mp hn).2
    omega
  rw [hset, show (ArithmeticFunction.moebius r : ℝ) / r * (((b : ℝ) - a) / ((d : ℝ) * e)) =
    (ArithmeticFunction.moebius r : ℝ) * (((b : ℝ) - a) / ((d * e * r : ℕ) : ℝ)) by
      push_cast; ring, ← mul_sub, abs_mul]
  have hμ : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 :=
    by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
  exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans
    (residue_count_error hab (mul_pos (mul_pos hd he) hr') z)

/-- Endpoint charge and variation on the integer points from a through b, inclusive. -/
def endpointVariation (a b : ℕ) (w : ℕ → ℝ) : ℝ :=
  |w b| + ∑ n ∈ Ico a b, |w n - w (n + 1)|

/-- Finite summation by parts, with no evaluation beyond the specified interval. -/
theorem weighted_interval_error {a b : ℕ} {f : ℕ → ℝ} {C : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Ico a (b + 1), |∑ n ∈ Ico a (u + 1), f n| ≤ C) (w : ℕ → ℝ) :
    |∑ n ∈ Ico a (b + 1), w n * f n| ≤ endpointVariation a b w * C := by
  let P (u : ℕ) := ∑ n ∈ Ico a u, f n
  have hs : ∑ n ∈ Ico a (b + 1), w n * f n = w b * P (b + 1) +
      ∑ n ∈ Ico a b, (w n - w (n + 1)) * P (n + 1) := by
    have tel : ∑ n ∈ Ico a b, w n * f n =
        ∑ n ∈ Ico a b, ((w (n + 1) * P (n + 1) - w n * P n) +
          (w n - w (n + 1)) * P (n + 1)) := by
      refine sum_congr rfl fun n hn => ?_
      rw [show P (n + 1) = P n + f n from sum_Ico_succ_top (mem_Ico.mp hn).1 f]
      ring
    rw [sum_Ico_succ_top hab, tel, sum_add_distrib,
      sum_Ico_sub (fun n => w n * P n) hab,
      show P (b + 1) = P b + f b from sum_Ico_succ_top hab f,
      show P a = 0 by simp [P]]
    ring
  rw [hs, endpointVariation, add_mul, sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h b (mem_Ico.mpr ⟨hab, by omega⟩)) (abs_nonneg _)
  · refine sum_le_sum fun n hn => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (h n (Ico_subset_Ico le_rfl (Nat.le_succ b) hn)) (abs_nonneg _)

/-- The centered indicator for a single compatible divisor pair. -/
def pairRemainder (N d e n : ℕ) : ℝ :=
  (if d ∣ n ∧ e ∣ N - n ∧ n.Coprime N then 1 else 0) -
    reducedDensity N / ((d : ℝ) * e)

theorem weighted_pair_error {N a b d e : ℕ} (hN : 0 < N) (hab : a ≤ b) (hb : b ≤ N)
    (hd : 0 < d) (he : 0 < e) (hc : (d * e).Coprime N) (hde : d.Coprime e)
    (w : ℕ → ℝ) :
    |∑ n ∈ Ico a (b + 1), w n * pairRemainder N d e n| ≤
      endpointVariation a b w * N.divisors.card := by
  refine weighted_interval_error hab (fun u hu => ?_) w
  obtain ⟨hu₁, hu₂⟩ := mem_Ico.mp hu
  have hau : a ≤ u + 1 := by omega
  unfold pairRemainder
  rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hau]
  have h := pairCount_error hN hau (by omega) hd he hc hde
  unfold pairCount at h
  convert h using 3
  ring

theorem endpointVariation_step {a b : ℕ} (hab : a < b) (w : ℕ → ℝ) :
    endpointVariation a b w = |w a - w (a + 1)| + endpointVariation (a + 1) b w := by
  unfold endpointVariation
  rw [sum_eq_sum_Ico_succ_bot hab, add_left_comm]

theorem endpointVariation_bound {a b : ℕ} (hab : a ≤ b) (w : ℕ → ℝ) :
    |w a| ≤ endpointVariation a b w := by
  induction hab using Nat.decreasingInduction with
  | self => simp [endpointVariation]
  | of_succ a ha ih =>
    rw [endpointVariation_step ha]
    linarith [abs_sub_abs_le_abs_sub (w a) (w (a + 1))]

/-- The endpoint-plus-variation norm is submultiplicative, with constant one. -/
theorem endpointVariation_mul {a b : ℕ} (hab : a ≤ b) (u v : ℕ → ℝ) :
    endpointVariation a b (fun n => u n * v n) ≤
      endpointVariation a b u * endpointVariation a b v := by
  induction hab using Nat.decreasingInduction with
  | self => simp [endpointVariation, abs_mul]
  | of_succ a ha ih =>
    rw [endpointVariation_step ha, endpointVariation_step ha u]
    calc
      _ ≤ |u a - u (a + 1)| * |v a| + |u (a + 1)| * |v a - v (a + 1)| +
          endpointVariation (a + 1) b u * endpointVariation (a + 1) b v := by
        refine add_le_add ?_ ih
        rw [← abs_mul, ← abs_mul]
        convert abs_add_le ((u a - u (a + 1)) * v a) (u (a + 1) * (v a - v (a + 1))) using 2
        ring
      _ ≤ |u a - u (a + 1)| * endpointVariation a b v +
            endpointVariation (a + 1) b u * |v a - v (a + 1)| +
            endpointVariation (a + 1) b u * endpointVariation (a + 1) b v :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (endpointVariation_bound ha.le v) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (endpointVariation_bound ha u) (abs_nonneg _))) le_rfl
      _ = _ := by rw [endpointVariation_step ha v]; ring

/-- Condition on the second divisor. The inner ordinary mean carries both exclusions. -/
theorem pairMean_condition (D E N : ℕ) (F G : ℕ → ℝ) :
    pairMean D E N F G = reducedDensity N *
      ∑ e ∈ coprimeRange E N, G e / e * ordinaryMean D (N * e) F := by
  unfold pairMean compatibleDivisors ordinaryMean factorMean coprimeRange
  rw [sum_filter, sum_product, sum_comm, sum_filter]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.Coprime N
  · rw [ite_eq_left h, sum_filter, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    change (if (d * e).Coprime N ∧ d.Coprime e then F d * G e / ((d : ℝ) * e) else 0) = _
    have key : (d * e).Coprime N ∧ d.Coprime e ↔ d.Coprime (N * e) := by
      rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
      exact ⟨fun H => ⟨H.1.1, H.2⟩, fun H => ⟨⟨H.1, h⟩, H.2⟩⟩
    simp only [key, id_eq]
    split
    · rw [div_mul_div_comm, mul_comm (G e), mul_comm (e : ℝ)]
    · simp
  · simp [Nat.coprime_mul_iff_left, h]

/-- Symmetry interchanges the two possible orders of conditioning. -/
theorem pairMean_swap (D E N : ℕ) (F G : ℕ → ℝ) :
    pairMean D E N F G = pairMean E D N G F := by
  unfold pairMean compatibleDivisors
  rw [sum_filter, sum_filter, sum_product, sum_product, sum_comm]
  congr 1
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  simp only [mul_comm d e, Nat.coprime_comm (m := d) (n := e),
    mul_comm (F d), mul_comm (d : ℝ)]

theorem reducedDensity_nonneg (N : ℕ) : 0 ≤ reducedDensity N := by
  unfold reducedDensity
  positivity

/-- This cancellation applies to the row with multiplier e as well. -/
theorem reducedDensity_mul_ratio {N e : ℕ} (hN : 0 < N) (he : e.Coprime N) :
    reducedDensity N * totientRatio (N * e) = totientRatio e := by
  unfold reducedDensity totientRatio
  rw [Nat.totient_mul he.symm, Nat.cast_mul, Nat.cast_mul]
  have hφ : 0 < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN
  field_simp

theorem condition_totient {N : ℕ} (hN : 0 < N) (E : ℕ) (G : ℕ → ℝ) (s : ℝ) :
    reducedDensity N * (∑ e ∈ coprimeRange E N, G e / e * (s * totientRatio (N * e))) =
      s * totientMean E N G := by
  unfold totientMean factorMean
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨he₁, he₂⟩ := mem_filter.mp he
  have he' : 0 < e := (mem_Icc.mp he₁).1
  calc
    _ = s * (G e / e) * (reducedDensity N * totientRatio (N * e)) := by ring
    _ = s * (G e / e) * totientRatio e := by rw [reducedDensity_mul_ratio hN he₂]
    _ = _ := by unfold totientRatio; field_simp

/-- The two residuals enter separately. The identity also holds for signed coefficients. -/
theorem pairMean_residual {N : ℕ} (hN : 0 < N) (D E : ℕ) (F G : ℕ → ℝ) (s t σ : ℝ) :
    pairMean D E N F G - s * t * σ =
      reducedDensity N * (∑ e ∈ coprimeRange E N, G e / e *
        (ordinaryMean D (N * e) F - s * totientRatio (N * e))) +
      s * (totientMean E N G - t * σ) := by
  rw [pairMean_condition]
  simp_rw [mul_sub, sum_sub_distrib]
  rw [mul_sub, condition_totient hN]
  ring

/-- Errors can depend on the conditioning divisor. No asymptotic input is implicit. -/
theorem pairMean_error {D E N : ℕ} {F G : ℕ → ℝ} {s t σ : ℝ}
    {δ : ℕ → ℝ} {Δ : ℝ} (hN : 0 < N)
    (hF : ∀ e ∈ coprimeRange E N,
      |ordinaryMean D (N * e) F - s * totientRatio (N * e)| ≤ δ e)
    (hG : |totientMean E N G - t * σ| ≤ Δ) :
    |pairMean D E N F G - s * t * σ| ≤
      reducedDensity N * (∑ e ∈ coprimeRange E N, |G e / e| * δ e) + |s| * Δ := by
  rw [pairMean_residual hN]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (reducedDensity_nonneg N), abs_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (reducedDensity_nonneg N))
    (mul_le_mul_of_nonneg_left hG (abs_nonneg _))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hF e he) (abs_nonneg _)

/-- A divisor sum evaluated at a positive argument in its own block. -/
def localDivisorSum (D n : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 D with d ∣ n, F d

/-- Under reflection the compatibility test costs nothing on the coprime terms. -/
theorem pair_remainder_identity {N n : ℕ} (hn : n ≤ N) (D E : ℕ) (F G : ℕ → ℝ) :
    (if n.Coprime N then localDivisorSum D n F * localDivisorSum E (N - n) G else 0) -
      pairMean D E N F G =
    ∑ z ∈ compatibleDivisors D E N, F z.1 * G z.2 * pairRemainder N z.1 z.2 n := by
  unfold pairRemainder pairMean
  simp_rw [mul_sub, sum_sub_distrib]
  congr 1
  · unfold localDivisorSum compatibleDivisors
    rw [sum_filter, sum_filter, sum_filter, sum_product, sum_mul]
    simp_rw [mul_sum]
    by_cases hnN : n.Coprime N
    · rw [ite_eq_left hnN]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      by_cases hd : d ∣ n
      · by_cases he : e ∣ N - n
        · have h := compatible_of_reflection (Nat.add_sub_of_le hn) hnN hd he
          simp [hd, he]
          rw [ite_eq_left h, ite_eq_left hnN]
        · simp [he]
      · simp [hd]
    · simp [hnN]
  · rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    ring

/-- The discrete pair sum for two coefficient arrays varying with their own arguments. -/
def reflectedBlockSum (a b N D E : ℕ) (F G : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ Ico a (b + 1), if n.Coprime N then
    localDivisorSum D n (F n) * localDivisorSum E (N - n) (G (N - n)) else 0

/-- The CRT and summation by parts error, with arbitrary varying coefficients. -/
theorem reflectedBlockSum_error {N a b : ℕ} (hN : 0 < N) (hab : a ≤ b) (hb : b ≤ N)
    (D E : ℕ) (F G : ℕ → ℕ → ℝ) :
    |reflectedBlockSum a b N D E F G -
      ∑ n ∈ Ico a (b + 1), pairMean D E N (F n) (G (N - n))| ≤
    (∑ z ∈ compatibleDivisors D E N, endpointVariation a b
      (fun n => F n z.1 * G (N - n) z.2)) * N.divisors.card := by
  unfold reflectedBlockSum
  rw [← sum_sub_distrib]
  have hsum := sum_congr (s₁ := Ico a (b + 1)) rfl (fun n hn =>
    pair_remainder_identity (N := N) (n := n) (by have := (mem_Ico.mp hn).2; omega)
      D E (F n) (G (N - n)))
  rw [hsum, sum_comm, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
  obtain ⟨hz₁, hc, hde⟩ := mem_filter.mp hz
  obtain ⟨hd, he⟩ := mem_product.mp hz₁
  exact weighted_pair_error hN hab hb (mem_Icc.mp hd).1 (mem_Icc.mp he).1 hc hde _

/-- A pointwise ordinary-mean input and a totient-mean input suffice for a whole block.
The right side separates the progression-counting and normalization errors. -/
theorem reflectedBlockSum_estimate {N a b D E : ℕ} {F G : ℕ → ℕ → ℝ}
    {s t σ : ℝ} {δ : ℕ → ℕ → ℝ} {Δ : ℕ → ℝ}
    (hN : 0 < N) (hab : a ≤ b) (hb : b ≤ N)
    (hF : ∀ n ∈ Ico a (b + 1), ∀ e ∈ coprimeRange E N,
      |ordinaryMean D (N * e) (F n) - s * totientRatio (N * e)| ≤ δ n e)
    (hG : ∀ n ∈ Ico a (b + 1), |totientMean E N (G (N - n)) - t * σ| ≤ Δ n) :
    |reflectedBlockSum a b N D E F G - ((b + 1 - a : ℕ) : ℝ) * (s * t * σ)| ≤
    (∑ z ∈ compatibleDivisors D E N,
      endpointVariation a b (fun n => F n z.1) *
      endpointVariation a b (fun n => G (N - n) z.2)) * N.divisors.card +
    ∑ n ∈ Ico a (b + 1), (reducedDensity N *
      (∑ e ∈ coprimeRange E N, |G (N - n) e / e| * δ n e) + |s| * Δ n) := by
  apply (abs_sub_le _ (∑ n ∈ Ico a (b + 1), pairMean D E N (F n) (G (N - n))) _).trans
  refine add_le_add ((reflectedBlockSum_error hN hab hb D E F G).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_right (sum_le_sum fun z _ =>
      endpointVariation_mul hab (fun n => F n z.1) (fun n => G (N - n) z.2)) (by positivity)
  · rw [← Nat.card_Ico a (b + 1), ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn =>
      pairMean_error hN (hF n hn) (hG n hn))

end
end Goldbach
