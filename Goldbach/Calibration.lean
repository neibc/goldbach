module

public import Goldbach.Packing
public import Goldbach.FactorMeans

/-!
# Finite calibration of the two fractional colors

The Boolean index is true for the prime-containing color and false for any
one of the pure colors. The block means use the actual short coefficients.
The two estimates for the base means at a general modulus are explicit
hypotheses. This file makes no assertion about their asymptotic accuracy.
-/

@[expose] public section

open Finset Real
namespace Goldbach
noncomputable section

/-- Data for a single block. The room inequalities are imposed separately. -/
structure SieveBlock where
  c : ℝ
  Y : ℝ
  k : ℝ
  s : ℕ
  hc : 0 < c
  hc1 : c ≤ 1
  hY : 1 < Y
  hk : 0 < k

def blockLimit (B : SieveBlock) : ℕ := ⌊B.Y ^ B.c⌋₊

def blockMean (B : SieveBlock) (i : ℕ) : ℝ :=
  ordinaryMean (blockLimit B) 1 (chebShortBeta B.c B.Y i)

/-- Room at a real argument. The algebra needs no lower block cutoff besides one. -/
def blockRoom (B : SieveBlock) (x : ℝ) : Prop :=
  1 < x ∧ x ≤ B.Y ∧ blockMean B 0 * log x < B.k ∧ 2 * B.k < blockMean B B.s * log x

def colorMix (r : Bool) (u v L k a b : ℝ) : ℝ :=
  if r then primeMix u v L k a b else pureMix u v a b

def colorIntensity (r : Bool) (k : ℝ) : ℝ := if r then k else 1

def colorCost (r : Bool) (k : ℝ) : ℝ := if r then 1 else 2 / k

/-- The actual divisor coefficients as functions of the real block argument. -/
def blockCoeff (B : SieveBlock) (r : Bool) (x : ℝ) (d : ℕ) : ℝ :=
  colorMix r (chebShortBeta B.c B.Y 0 d) (chebShortBeta B.c B.Y B.s d)
    (log x) B.k (blockMean B 0) (blockMean B B.s)

/-- Fractional logarithmic weight before excluding nonsquarefree composites. -/
def blockWeight (B : SieveBlock) (r : Bool) (n : ℕ) : ℝ :=
  colorMix r (chebShort B.c B.Y 0 n) (chebShort B.c B.Y B.s n)
    (log n) B.k (blockMean B 0) (blockMean B B.s)

/-- Product probability for selecting exactly S from P with independent probabilities v. -/
def selectionWeight (P S : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  (∏ p ∈ S, v p) * ∏ p ∈ P \ S, (1 - v p)

theorem selection_subset {P R : Finset ℕ} (hR : R ⊆ P) (v : ℕ → ℝ) :
    (∑ S ∈ P.powerset, if R ⊆ S then selectionWeight P S v else 0) = ∏ p ∈ R, v p := by
  let g := fun p => if p ∈ R then 0 else 1 - v p
  calc
    _ = ∑ S ∈ P.powerset, (∏ p ∈ S, v p) * ∏ p ∈ P \ S, g p := by
      refine sum_congr rfl fun S _ => ?_
      by_cases hs : R ⊆ S
      · rw [ite_eq_left hs, selectionWeight]
        congr 1
        exact prod_congr rfl fun p hp => by
          have h : p ∉ R := fun hr => (mem_sdiff.mp hp).2 (hs hr)
          simp [g, h]
      · obtain ⟨p, hp, hp'⟩ := not_subset.mp hs
        rw [ite_eq_right hs, prod_eq_zero (mem_sdiff.mpr ⟨hR hp, hp'⟩) (by simp [g, hp]), mul_zero]
    _ = ∏ p ∈ P, (v p + g p) := (prod_add v g P).symm
    _ = ∏ p ∈ R, (v p + g p) := (prod_subset hR (fun p _ hp => by simp [g, hp])).symm
    _ = _ := prod_congr rfl fun p hp => by simp [g, hp]

theorem selection_total (P : Finset ℕ) (v : ℕ → ℝ) :
    ∑ S ∈ P.powerset, selectionWeight P S v = 1 := by
  simpa using selection_subset (empty_subset P) v

/-- The two choices of denominator are id and Nat.totient. -/
def primeProbability (h : ℕ) (w : ℕ → ℕ) (p : ℕ) : ℝ :=
  if p.Coprime h then 1 / (w p : ℝ) else 0

theorem primeProbability_range (h : ℕ) {w : ℕ → ℕ} (hw : w = id ∨ w = Nat.totient)
    {p : ℕ} (hp : p.Prime) : 0 ≤ primeProbability h w p ∧ primeProbability h w p ≤ 1 := by
  have hwp : 0 < w p := by
    rcases hw with rfl | rfl
    · exact hp.pos
    · exact Nat.totient_pos.mpr hp.pos
  unfold primeProbability
  split
  · exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by
      rw [one_mul]
      exact_mod_cast hwp)⟩
  · simp

theorem primeProbability_product (h : ℕ) {w : ℕ → ℕ} (hw : w = id ∨ w = Nat.totient)
    {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, primeProbability h w p =
      if d.Coprime h then 1 / (w d : ℝ) else 0 := by
  have hprod := Nat.prod_primeFactors_of_squarefree hd
  have hcop : d.Coprime h ↔ ∀ p ∈ d.primeFactors, p.Coprime h := by
    simpa only [id_eq, hprod] using
      (Nat.coprime_prod_left_iff (t := d.primeFactors) (s := id) (x := h))
  by_cases hc : d.Coprime h
  · rw [ite_eq_left hc]
    have hwd : ∏ p ∈ d.primeFactors, w p = w d := by
      rcases hw with rfl | rfl
      · exact hprod
      · rw [Nat.totient_eq_div_primeFactors_mul d, hprod,
          Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul]
        exact prod_congr rfl fun p hp => Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)
    calc
      _ = ∏ p ∈ d.primeFactors, 1 / (w p : ℝ) :=
        prod_congr rfl fun p hp => ite_eq_left (hcop.mp hc p hp)
      _ = _ := by rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, hwd]
  · rw [ite_eq_right hc]
    have hbad := mt hcop.mpr hc
    push Not at hbad
    obtain ⟨p, hp, hph⟩ := hbad
    exact prod_eq_zero hp (ite_eq_right hph)

def modelPrimes (B : SieveBlock) (i : ℕ) : Finset ℕ :=
  (Icc 2 ⌊chebCut B.c B.Y i⌋₊).filter Nat.Prime

theorem modelPrimes_support (B : SieveBlock) (i : ℕ) {d : ℕ}
    (hd : chebShortBeta B.c B.Y i d ≠ 0) :
    d ∈ Icc 1 (blockLimit B) ∧ Squarefree d ∧ d.primeFactors ⊆ modelPrimes B i := by
  obtain ⟨hle, hsq, hp⟩ := (cheb_short_expansion B.hc B.hc1 B.hY.le i).2.2.2 d hd
  refine ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, Nat.le_floor hle⟩, hsq, ?_⟩
  intro p hpd
  have hp' := Nat.prime_of_mem_primeFactors hpd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,
    Nat.le_floor (hp p hp' (Nat.dvd_of_mem_primeFactors hpd))⟩, hp'⟩

theorem modelPrimes_weight (B : SieveBlock) (i h : ℕ)
    {w : ℕ → ℕ} (hw : w = id ∨ w = Nat.totient) {S : Finset ℕ}
    (hS : S ∈ (modelPrimes B i).powerset) :
    0 ≤ selectionWeight (modelPrimes B i) S (primeProbability h w) := by
  have hp : ∀ p ∈ modelPrimes B i, 0 ≤ primeProbability h w p ∧ primeProbability h w p ≤ 1 :=
    fun _ hm => primeProbability_range h hw (mem_filter.mp hm).2
  exact mul_nonneg (prod_nonneg fun _ hs => (hp _ (mem_powerset.mp hS hs)).1)
    (prod_nonneg fun _ hs => sub_nonneg.mpr (hp _ (mem_sdiff.mp hs).1).2)

/-- The short polynomial on the selected squarefree product, written as a sum of
events indexed by its nonzero divisor coefficients. -/
theorem modelPrimes_expansion (B : SieveBlock) (i : ℕ) {S : Finset ℕ}
    (hS : S ∈ (modelPrimes B i).powerset) :
    chebShort B.c B.Y i (∏ p ∈ S, p) =
      ∑ d ∈ Icc 1 (blockLimit B), if d.primeFactors ⊆ S then chebShortBeta B.c B.Y i d else 0 := by
  have hp : ∀ p ∈ S, p.Prime := fun p h => (mem_filter.mp (mem_powerset.mp hS h)).2
  have hn : ∏ p ∈ S, p ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero
  have hpf := Nat.primeFactors_prod hp
  rw [(cheb_short_expansion B.hc B.hc1 B.hY.le i).1 _ hn, ← sum_filter]
  let T := (Icc 1 (blockLimit B)).filter (fun d => d.primeFactors ⊆ S)
  let U := (∏ p ∈ S, p).divisors
  calc
    _ = ∑ d ∈ U ∩ T, chebShortBeta B.c B.Y i d := by
      symm
      refine sum_subset inter_subset_left (fun d hd hdt => ?_)
      by_contra h
      have hsub := Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn
      rw [hpf] at hsub
      exact hdt (mem_inter.mpr ⟨hd, mem_filter.mpr ⟨(modelPrimes_support B i h).1, hsub⟩⟩)
    _ = _ := by
      refine sum_subset inter_subset_right (fun d hd hdt => ?_)
      by_contra h
      have hsub := prod_dvd_prod_of_subset _ _ (fun p => p) (mem_filter.mp hd).2
      rw [Nat.prod_primeFactors_of_squarefree (modelPrimes_support B i h).2.1] at hsub
      exact hdt (mem_inter.mpr ⟨Nat.mem_divisors.mpr ⟨hsub, hn⟩, hd⟩)

/-- Exact finite expectation identities for both denominator choices and every h.
Taking h = 1 with the ordinary denominator recovers the unrestricted block mean. -/
theorem chebShort_expectation (B : SieveBlock) (i h : ℕ)
    {w : ℕ → ℕ} (hw : w = id ∨ w = Nat.totient) :
    (∑ S ∈ (modelPrimes B i).powerset, selectionWeight (modelPrimes B i) S
      (primeProbability h w) * chebShort B.c B.Y i (∏ p ∈ S, p)) =
      factorMean (blockLimit B) h w (chebShortBeta B.c B.Y i) := by
  let P := modelPrimes B i
  let v := primeProbability h w
  let β := chebShortBeta B.c B.Y i
  calc
    _ = ∑ S ∈ P.powerset, ∑ d ∈ Icc 1 (blockLimit B),
        (if d.primeFactors ⊆ S then selectionWeight P S v else 0) * β d := by
      refine sum_congr rfl fun S hs => ?_
      rw [modelPrimes_expansion B i hs, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : d.primeFactors ⊆ S <;> simp [P, v, β, hd]
    _ = _ := by
      rw [sum_comm, factorMean, coprimeRange, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_mul]
      by_cases hd : β d = 0
      · change _ = if d.Coprime h then β d / (w d : ℝ) else 0
        simp [hd]
      · obtain ⟨_, hsq, hsub⟩ := modelPrimes_support B i hd
        rw [selection_subset hsub, primeProbability_product h hw hsq]
        change _ = if d.Coprime h then β d / (w d : ℝ) else 0
        split <;> ring

/-- The probability bound used in the band estimates. For the totient
denominator the even modulus removes the prime two. -/
theorem primeProbability_half {h p : ℕ} (hp : p.Prime)
    {w : ℕ → ℕ} (hw : w = id ∨ (w = Nat.totient ∧ 2 ∣ h)) :
    primeProbability h w p ≤ 1 / 2 := by
  unfold primeProbability
  split
  next hph =>
    have hwp : 2 ≤ w p := by
      rcases hw with rfl | ⟨rfl, he⟩
      · exact hp.two_le
      · have h₂ : p ≠ 2 := by
          intro h
          subst p
          have hbad : Nat.Coprime 2 2 := hph.of_dvd_right he
          norm_num [Nat.Coprime] at hbad
        rw [Nat.totient_prime hp]
        have := hp.two_le
        omega
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hwp)
  next => norm_num

/-- The empty selection alone gives the finite Euler product lower bound. -/
theorem chebShort_mean_lower (B : SieveBlock) (i h : ℕ)
    {w : ℕ → ℕ} (hw : w = id ∨ w = Nat.totient) :
    ∏ p ∈ modelPrimes B i, (1 - primeProbability h w p) ≤
      factorMean (blockLimit B) h w (chebShortBeta B.c B.Y i) := by
  rw [← chebShort_expectation B i h hw]
  have h₁ := cheb_short_rough B.hc B.hc1 B.hY.le (n := 1) (i := i) (by simp)
  have he : ∏ p ∈ modelPrimes B i, (1 - primeProbability h w p) =
      selectionWeight (modelPrimes B i) ∅ (primeProbability h w) *
        chebShort B.c B.Y i (∏ p ∈ (∅ : Finset ℕ), p) := by simp [selectionWeight, h₁]
  rw [he]
  refine single_le_sum (f := fun S : Finset ℕ =>
    selectionWeight (modelPrimes B i) S (primeProbability h w) *
      chebShort B.c B.Y i (∏ p ∈ S, p)) ?_ (mem_powerset.mpr (empty_subset _))
  intro S hs
  refine mul_nonneg (modelPrimes_weight B i h hw hs) ?_
  unfold chebShort
  exact prod_nonneg fun _ _ => cheb_poly_nonneg _ _ _

theorem blockMean_pos (B : SieveBlock) (i : ℕ) : 0 < blockMean B i := by
  refine lt_of_lt_of_le ?_ (chebShort_mean_lower B i 1 (w := id) (Or.inl rfl))
  refine prod_pos fun p hp => sub_pos.mpr ?_
  exact (primeProbability_half (h := 1) (w := id) (mem_filter.mp hp).2
    (Or.inl rfl)).trans_lt (by norm_num)

theorem sum_colorMix (S : Finset ℕ) (r : Bool) (u v : ℕ → ℝ) (L k a b : ℝ) :
    ∑ d ∈ S, colorMix r (u d) (v d) L k a b =
      colorMix r (∑ d ∈ S, u d) (∑ d ∈ S, v d) L k a b := by
  cases r <;> simp [colorMix, primeMix, pureMix, div_eq_mul_inv,
    sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib]

theorem div_colorMix (r : Bool) (u v L k a b w : ℝ) :
    colorMix r u v L k a b / w = colorMix r (u / w) (v / w) L k a b := by
  cases r <;> simp [colorMix, primeMix, pureMix, div_eq_mul_inv] <;> ring

theorem blockCoeff_support (B : SieveBlock) (r : Bool) (x : ℝ) {d : ℕ}
    (hd : blockCoeff B r x d ≠ 0) : d ∈ Icc 1 (blockLimit B) ∧ Squarefree d := by
  have hs : ∃ i, chebShortBeta B.c B.Y i d ≠ 0 := by
    by_contra! h
    apply hd
    simp [blockCoeff, colorMix, primeMix, pureMix, h]
  obtain ⟨i, hi⟩ := hs
  obtain ⟨hle, hsq, _⟩ := (cheb_short_expansion B.hc B.hc1 B.hY.le i).2.2.2 d hi
  exact ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, Nat.le_floor hle⟩, hsq⟩

theorem blockCoeff_one (B : SieveBlock) (r : Bool) (x : ℝ) :
    blockCoeff B r x 1 = if r then log x else 0 := by
  simp [blockCoeff, colorMix, primeMix, pureMix,
    (cheb_short_expansion B.hc B.hc1 B.hY.le 0).2.1,
    (cheb_short_expansion B.hc B.hc1 B.hY.le B.s).2.1]

theorem blockWeight_divisors (B : SieveBlock) (r : Bool) {n : ℕ} (hn : n ≠ 0) :
    blockWeight B r n = ∑ d ∈ n.divisors, blockCoeff B r n d := by
  unfold blockWeight blockCoeff
  rw [sum_colorMix, (cheb_short_expansion B.hc B.hc1 B.hY.le 0).1 n hn,
    (cheb_short_expansion B.hc B.hc1 B.hY.le B.s).1 n hn]

/-- The same identity with the common cutoff used in the CRT calculation. -/
theorem blockWeight_expansion (B : SieveBlock) (r : Bool) {n : ℕ} (hn : n ≠ 0) :
    blockWeight B r n = localDivisorSum (blockLimit B) n (blockCoeff B r n) := by
  rw [blockWeight_divisors B r hn]
  symm
  refine sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn⟩) ?_
  intro d hd h
  by_contra h'
  exact h (mem_filter.mpr ⟨(blockCoeff_support B r n h').1, (Nat.mem_divisors.mp hd).1⟩)

theorem blockWeight_packed (B : SieveBlock) {n : ℕ} (hr : blockRoom B n) :
    0 ≤ blockWeight B true n ∧ 0 ≤ blockWeight B false n ∧
    blockWeight B true n + B.k * blockWeight B false n ≤ log n := by
  have hn : 1 < n := by exact_mod_cast hr.1
  exact packed_sieve B.hc B.hc1 B.hY B.s hn hr.2.1 B.hk hr.2.2.1 hr.2.2.2

theorem blockWeight_prime (B : SieveBlock) (r : Bool) {p : ℕ} (hp : p.Prime)
    (h₀ : chebCut B.c B.Y 0 < p) :
    blockWeight B r p = if r then log p else 0 := by
  have hs := (cheb_cut_antitone B.hc B.hc1 B.hY.le (Nat.zero_le B.s)).trans_lt h₀
  simp [blockWeight, colorMix, primeMix, pureMix,
    cheb_short_prime B.hc B.hc1 B.hY.le _ hp, h₀, hs]

/-- Calibration at Y gives room on the whole dyadic block once Y is at least four. -/
theorem blockRoom_dyadic {B : SieveBlock} {x : ℝ} (hY : 4 ≤ B.Y)
    (h₀ : blockMean B 0 * log B.Y < B.k)
    (hs : 4 * B.k < blockMean B B.s * log B.Y)
    (hlo : B.Y / 2 < x) (hhi : x ≤ B.Y) : blockRoom B x := by
  have hx : 1 < x := by linarith
  have hlog : log B.Y ≤ 2 * log x := by
    have hxy : B.Y ≤ x ^ 2 := by nlinarith
    have h := log_le_log (by linarith : 0 < B.Y) hxy
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  refine ⟨hx, hhi, lt_of_le_of_lt ?_ h₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) hhi) (blockMean_pos B 0).le
  · linarith [mul_le_mul_of_nonneg_left hlog (blockMean_pos B B.s).le]

/-- All primes in a sufficiently large dyadic block lie above the first cutoff. -/
theorem blockWeight_prime_dyadic (B : SieveBlock) (r : Bool) {p : ℕ}
    (hY : 4 ≤ B.Y) (hp : p.Prime) (hlo : B.Y / 2 < p) :
    blockWeight B r p = if r then log p else 0 := by
  apply blockWeight_prime B r hp
  have hscale : 2 ≤ chebScale B.c 0 := by
    have h := cheb_scale_size B.hc B.hc1 0
    norm_num at h
    linarith
  have hcut : chebCut B.c B.Y 0 ≤ Real.sqrt B.Y := by
    rw [chebCut, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le B.hY.le
      (one_div_le_one_div_of_le (by norm_num) hscale)
  have hmid : Real.sqrt B.Y ≤ B.Y / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  exact (hcut.trans hmid).trans_lt hlo

/-- Both means commute with exactly the same linear mixing operation. -/
theorem blockCoeff_mean (B : SieveBlock) (r : Bool) (x : ℝ) (h : ℕ) (w : ℕ → ℕ) :
    factorMean (blockLimit B) h w (blockCoeff B r x) =
      colorMix r (factorMean (blockLimit B) h w (chebShortBeta B.c B.Y 0))
        (factorMean (blockLimit B) h w (chebShortBeta B.c B.Y B.s))
        (log x) B.k (blockMean B 0) (blockMean B B.s) := by
  unfold factorMean blockCoeff
  simp_rw [div_colorMix, sum_colorMix]

theorem colorMix_exact (r : Bool) (L k a b H : ℝ) (hab : a ≠ b) :
    colorMix r (a * H) (b * H) L k a b = colorIntensity r k * H := by
  have h : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  cases r <;> simp [colorMix, primeMix, pureMix, colorIntensity] <;> field_simp; ring

theorem blockRoom_gap {B : SieveBlock} {x : ℝ} (hr : blockRoom B x) :
    blockMean B 0 < blockMean B B.s := by
  exact lt_of_mul_lt_mul_right (by linarith [B.hk, hr.2.2.1, hr.2.2.2]) (log_pos hr.1).le

/-- The unrestricted ordinary means are exactly k and one, with no error term. -/
theorem blockCoeff_normalized (B : SieveBlock) (r : Bool) (x : ℝ)
    (hab : blockMean B 0 ≠ blockMean B B.s) :
    ordinaryMean (blockLimit B) 1 (blockCoeff B r x) = colorIntensity r B.k := by
  rw [ordinaryMean, blockCoeff_mean]
  simpa only [mul_one, blockMean, ordinaryMean] using colorMix_exact r (log x) B.k _ _ 1 hab

/-- The room inequalities control the absolute coefficients of the mixing map. -/
theorem colorMix_bound (r : Bool) {u v L k a b E : ℝ}
    (hL : 0 < L) (hk : 0 < k) (ha : a * L < k) (hb : 2 * k < b * L)
    (hu : |u| ≤ E) (hv : |v| ≤ E) :
    |colorMix r u v L k a b| ≤ colorCost r k * L * E := by
  have hab : 0 < b - a := sub_pos.mpr (lt_of_mul_lt_mul_right (by linarith) hL.le)
  have hE := (abs_nonneg u).trans hu
  cases r
  · simp only [colorMix, colorCost, Bool.false_eq_true, ↓reduceIte, pureMix]
    rw [abs_div, abs_of_pos hab, div_le_iff₀ hab]
    calc
      _ ≤ E + E := (abs_sub _ _).trans (add_le_add hv hu)
      _ ≤ _ := by
        have hgap : k ≤ L * (b - a) := by linarith
        have h := mul_le_mul_of_nonneg_right hgap hE
        field_simp
        linarith
  · simp only [colorMix, colorCost, ↓reduceIte, one_mul, primeMix]
    let q := (k - a * L) / (b - a)
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ha.le) hab.le
    have hq' : q ≤ L := (div_le_iff₀ hab).mpr (by linarith)
    rw [show L * u + (k - a * L) / (b - a) * (v - u) = (L - q) * u + q * v by
      unfold q; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq'), abs_of_nonneg hq]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hq'))
      (mul_le_mul_of_nonneg_left hv hq)).trans (by ring_nf; exact le_rfl)

theorem colorMix_residual (r : Bool) (u v L k a b H : ℝ) (hab : a ≠ b) :
    colorMix r u v L k a b - colorIntensity r k * H =
      colorMix r (u - a * H) (v - b * H) L k a b := by
  rw [← colorMix_exact r L k a b H hab]
  cases r <;> simp [colorMix, primeMix, pureMix] <;> ring

theorem blockCoeff_bound {B : SieveBlock} (r : Bool) {x : ℝ} (hr : blockRoom B x) (d : ℕ) :
    |blockCoeff B r x d| ≤ colorCost r B.k * log x * d.divisors.card := by
  exact colorMix_bound r (log_pos hr.1) B.hk hr.2.2.1 hr.2.2.2
    ((cheb_short_expansion B.hc B.hc1 B.hY.le 0).2.2.1 d)
    ((cheb_short_expansion B.hc B.hc1 B.hY.le B.s).2.2.1 d)

/-- A bound on the two base means at one modulus. The same statement works for
the ordinary and the totient denominator. -/
def baseMeanError (B : SieveBlock) (h : ℕ) (w : ℕ → ℕ) (H E : ℝ) : Prop :=
  ∀ i ∈ ({0, B.s} : Finset ℕ),
    |factorMean (blockLimit B) h w (chebShortBeta B.c B.Y i) - blockMean B i * H| ≤ E

theorem blockCoeff_error {B : SieveBlock} (r : Bool) {x H E : ℝ} {h : ℕ} {w : ℕ → ℕ}
    (hr : blockRoom B x) (hm : baseMeanError B h w H E) :
    |factorMean (blockLimit B) h w (blockCoeff B r x) - colorIntensity r B.k * H| ≤
      colorCost r B.k * log x * E := by
  rw [blockCoeff_mean, colorMix_residual _ _ _ _ _ _ _ _ (blockRoom_gap hr).ne]
  exact colorMix_bound r (log_pos hr.1) B.hk hr.2.2.1 hr.2.2.2
    (hm 0 (by simp)) (hm B.s (by simp))

/-- Explicit loss in passing from the two ordinary base means to the normalized mean. -/
theorem blockCoeff_ordinary {B : SieveBlock} (r : Bool) {x E : ℝ} {h : ℕ}
    (hr : blockRoom B x) (hm : baseMeanError B h id (totientRatio h) E) :
    |ordinaryMean (blockLimit B) h (blockCoeff B r x) -
      colorIntensity r B.k * totientRatio h| ≤ colorCost r B.k * log x * E :=
  blockCoeff_error r hr hm

/-- The singular-series target σ is an input. Its arithmetic interpretation in
the application is restricted to even h. -/
theorem blockCoeff_totient {B : SieveBlock} (r : Bool) {x σ E : ℝ} {h : ℕ}
    (hr : blockRoom B x) (hm : baseMeanError B h Nat.totient σ E) :
    |totientMean (blockLimit B) h (blockCoeff B r x) -
      colorIntensity r B.k * σ| ≤ colorCost r B.k * log x * E :=
  blockCoeff_error r hr hm

/-- The pair main term conditioned on the second divisor, with raw base-mean errors. -/
theorem blockCoeff_pair {B C : SieveBlock} (r q : Bool) {x y σ Δ : ℝ}
    {N : ℕ} {δ : ℕ → ℝ} (hN : 0 < N) (hx : blockRoom B x) (hy : blockRoom C y)
    (hF : ∀ e ∈ coprimeRange (blockLimit C) N,
      baseMeanError B (N * e) id (totientRatio (N * e)) (δ e))
    (hG : baseMeanError C N Nat.totient σ Δ) :
    |pairMean (blockLimit B) (blockLimit C) N (blockCoeff B r x) (blockCoeff C q y) -
      colorIntensity r B.k * colorIntensity q C.k * σ| ≤
    reducedDensity N * (∑ e ∈ coprimeRange (blockLimit C) N,
      |blockCoeff C q y e / e| * (colorCost r B.k * log x * δ e)) +
      |colorIntensity r B.k| * (colorCost q C.k * log y * Δ) := by
  exact pairMean_error hN (fun e he => blockCoeff_ordinary r hx (hF e he))
    (blockCoeff_totient q hy hG)

/-- Each coefficient is affine in log x, including when the pure color is chosen. -/
theorem blockCoeff_affine (B : SieveBlock) (r : Bool) (d : ℕ) :
    ∃ A K : ℝ, ∀ x : ℝ, blockCoeff B r x d = A * log x + K := by
  let u := chebShortBeta B.c B.Y 0 d
  let v := chebShortBeta B.c B.Y B.s d
  let a := blockMean B 0
  let b := blockMean B B.s
  cases r
  · refine ⟨0, pureMix u v a b, fun x => ?_⟩
    simp [blockCoeff, colorMix, u, v, a, b]
  · refine ⟨u - a / (b - a) * (v - u), B.k / (b - a) * (v - u), fun x => ?_⟩
    change primeMix u v (log x) B.k a b = _
    unfold primeMix
    ring

theorem monotone_variation {a b : ℕ} (hab : a ≤ b) (L : ℕ → ℝ)
    (h : (∀ n ∈ Ico a b, L n ≤ L (n + 1)) ∨ (∀ n ∈ Ico a b, L (n + 1) ≤ L n)) :
    ∑ n ∈ Ico a b, |L n - L (n + 1)| = |L a - L b| := by
  rcases h with h | h
  · have heq : ∑ n ∈ Ico a b, |L n - L (n + 1)| = L b - L a := by
      rw [← sum_Ico_sub L hab]
      exact sum_congr rfl fun n hn =>
        (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr (h n hn)))
    rw [heq, abs_sub_comm, abs_of_nonneg]
    rw [← heq]
    exact sum_nonneg fun _ _ => abs_nonneg _
  · have heq : ∑ n ∈ Ico a b, |L n - L (n + 1)| = L a - L b := by
      rw [← neg_sub (L b), ← sum_Ico_sub L hab, ← sum_neg_distrib]
      exact sum_congr rfl fun n hn => by
        rw [neg_sub, abs_of_nonneg (sub_nonneg.mpr (h n hn))]
    rw [heq, abs_of_nonneg]
    rw [← heq]
    exact sum_nonneg fun _ _ => abs_nonneg _

/-- A uniform coefficient bound throughout a block, including the reflected block. -/
def blockMajorant (B : SieveBlock) (r : Bool) (d : ℕ) : ℝ :=
  colorCost r B.k * log B.Y * d.divisors.card

theorem blockCoeff_majorant {B : SieveBlock} (r : Bool) {x : ℝ}
    (hr : blockRoom B x) (d : ℕ) : |blockCoeff B r x d| ≤ blockMajorant B r d := by
  refine (blockCoeff_bound r hr d).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log (by linarith [hr.1]) hr.2.1) ?_) (by positivity))
  have hk := B.hk
  cases r <;> simp [colorCost]; positivity

/-- The endpoint-plus-variation charge is at most three times the uniform majorant. -/
theorem blockCoeff_variation {B : SieveBlock} (r : Bool) (d : ℕ)
    {a b : ℕ} (hab : a ≤ b) {x : ℕ → ℝ} (ha : blockRoom B (x a)) (hb : blockRoom B (x b))
    (h : (∀ n ∈ Ico a b, log (x n) ≤ log (x (n + 1))) ∨
         (∀ n ∈ Ico a b, log (x (n + 1)) ≤ log (x n))) :
    endpointVariation a b (fun n => blockCoeff B r (x n) d) ≤ 3 * blockMajorant B r d := by
  let w := fun n => blockCoeff B r (x n) d
  obtain ⟨A, K, hA⟩ := blockCoeff_affine B r d
  have hd : ∀ i j, |w i - w j| = |A| * |log (x i) - log (x j)| := by
    intro i j
    unfold w
    rw [hA, hA, ← abs_mul]
    ring_nf
  have hv : ∑ n ∈ Ico a b, |w n - w (n + 1)| = |w a - w b| := by
    simp_rw [hd, ← mul_sum]
    rw [monotone_variation hab (fun n => log (x n)) h]
  change |w b| + (∑ n ∈ Ico a b, |w n - w (n + 1)|) ≤ _
  rw [hv]
  have hwa : |w a| ≤ blockMajorant B r d := blockCoeff_majorant r ha d
  have hwb : |w b| ≤ blockMajorant B r d := blockCoeff_majorant r hb d
  linarith [abs_sub (w a) (w b)]

/-- Common logarithmic loss for a whole block. -/
def blockLoss (B : SieveBlock) (r : Bool) : ℝ := colorCost r B.k * log B.Y

theorem blockLoss_bound {B : SieveBlock} (r : Bool) {x : ℝ} (hr : blockRoom B x) :
    colorCost r B.k * log x ≤ blockLoss B r := by
  apply mul_le_mul_of_nonneg_left (log_le_log (by linarith [hr.1]) hr.2.1)
  have hk := B.hk
  cases r <;> simp [colorCost]; positivity

theorem baseMeanError_nonneg {B : SieveBlock} {h : ℕ} {w : ℕ → ℕ} {H E : ℝ}
    (hm : baseMeanError B h w H E) : 0 ≤ E :=
  (abs_nonneg _).trans (hm 0 (by simp))

/-- The progression discrepancy depends only on the divisor bounds of the two blocks. -/
def blockCrtError (B C : SieveBlock) (r q : Bool) (N : ℕ) : ℝ :=
  (∑ z ∈ compatibleDivisors (blockLimit B) (blockLimit C) N,
    9 * blockMajorant B r z.1 * blockMajorant C q z.2) * N.divisors.card

/-- An upper bound on the normalization error at each argument of the interval. -/
def blockMeanLoss (B C : SieveBlock) (r q : Bool) (N : ℕ) (δ : ℕ → ℝ) (Δ : ℝ) : ℝ :=
  reducedDensity N * (∑ e ∈ coprimeRange (blockLimit C) N,
    (blockMajorant C q e / e) * (blockLoss B r * δ e)) +
  |colorIntensity r B.k| * (blockLoss C q * Δ)

theorem blockMeanLoss_bound {B C : SieveBlock} (r q : Bool) {x y σ Δ : ℝ}
    {N : ℕ} {δ : ℕ → ℝ} (hN : 0 < N) (hx : blockRoom B x) (hy : blockRoom C y)
    (hF : ∀ e ∈ coprimeRange (blockLimit C) N,
      baseMeanError B (N * e) id (totientRatio (N * e)) (δ e))
    (hG : baseMeanError C N Nat.totient σ Δ) :
    |pairMean (blockLimit B) (blockLimit C) N (blockCoeff B r x) (blockCoeff C q y) -
      colorIntensity r B.k * colorIntensity q C.k * σ| ≤ blockMeanLoss B C r q N δ Δ := by
  refine (blockCoeff_pair r q hN hx hy hF hG).trans (add_le_add
    (mul_le_mul_of_nonneg_left (sum_le_sum fun e he => ?_) (reducedDensity_nonneg N))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (blockLoss_bound q hy) (baseMeanError_nonneg hG))
      (abs_nonneg _)))
  have h₁ : |blockCoeff C q y e / e| ≤ blockMajorant C q e / e := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (blockCoeff_majorant q hy e) (by positivity)
  have h₂ := blockCoeff_ordinary r hx (hF e he)
  exact mul_le_mul h₁
    (mul_le_mul_of_nonneg_right (blockLoss_bound r hx) (baseMeanError_nonneg (hF e he)))
    ((abs_nonneg _).trans h₂) ((abs_nonneg _).trans h₁)

/-- Reflected correlation of the two raw logarithmic weights, on a closed integer interval. -/
def rawBlockPair (B C : SieveBlock) (r q : Bool) (a b N : ℕ) : ℝ :=
  ∑ n ∈ Ico a (b + 1), if n.Coprime N then
    blockWeight B r n * blockWeight C q (N - n) else 0

theorem rawBlockPair_expansion {B C : SieveBlock} (r q : Bool) {a b N : ℕ}
    (hx : ∀ n ∈ Ico a (b + 1), blockRoom B n)
    (hy : ∀ n ∈ Ico a (b + 1), blockRoom C (N - n : ℕ)) :
    rawBlockPair B C r q a b N =
      reflectedBlockSum a b N (blockLimit B) (blockLimit C)
        (fun n => blockCoeff B r n) (fun m => blockCoeff C q m) := by
  unfold rawBlockPair reflectedBlockSum
  refine sum_congr rfl fun n hn => ?_
  have hn' : 1 < n := by exact_mod_cast (hx n hn).1
  have hm' : 1 < N - n := by exact_mod_cast (hy n hn).1
  rw [blockWeight_expansion B r (show n ≠ 0 by omega),
    blockWeight_expansion C q (show N - n ≠ 0 by omega)]

/-- A discrete version of the conditioning step, with no regularity hypotheses on
the varying weights beyond those already proved for the short coefficients. -/
theorem rawBlockPair_crt {B C : SieveBlock} (r q : Bool) {a b N : ℕ}
    (hN : 0 < N) (hab : a ≤ b) (hb : b ≤ N)
    (hx : ∀ n ∈ Ico a (b + 1), blockRoom B n)
    (hy : ∀ n ∈ Ico a (b + 1), blockRoom C (N - n : ℕ)) :
    |rawBlockPair B C r q a b N - ∑ n ∈ Ico a (b + 1),
      pairMean (blockLimit B) (blockLimit C) N (blockCoeff B r n)
        (blockCoeff C q (N - n : ℕ))| ≤ blockCrtError B C r q N := by
  rw [rawBlockPair_expansion r q hx hy]
  have ha' : a ∈ Ico a (b + 1) := mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hb' : b ∈ Ico a (b + 1) := mem_Ico.mpr ⟨hab, by omega⟩
  refine (reflectedBlockSum_error hN hab hb (blockLimit B) (blockLimit C)
    (fun n => blockCoeff B r n) (fun m => blockCoeff C q m)).trans
    (mul_le_mul_of_nonneg_right (sum_le_sum fun z _ => ?_) (by positivity))
  let u (n : ℕ) := blockCoeff B r n z.1
  let v (n : ℕ) := blockCoeff C q (N - n : ℕ) z.2
  have hu : endpointVariation a b u ≤ 3 * blockMajorant B r z.1 := by
    apply blockCoeff_variation r z.1 hab (x := fun n => n) (hx a ha') (hx b hb')
    left
    intro n hn
    have h := (hx n (Ico_subset_Ico le_rfl (Nat.le_succ b) hn)).1
    exact log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
  have hv : endpointVariation a b v ≤ 3 * blockMajorant C q z.2 := by
    apply blockCoeff_variation q z.2 hab (x := fun n => (N - n : ℕ)) (hy a ha') (hy b hb')
    right
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
    have h := (hy (n + 1) (mem_Ico.mpr ⟨by omega, by omega⟩)).1
    exact log_le_log (by linarith) (by exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ n) N)
  refine (endpointVariation_mul hab u v).trans ?_
  have hu' := (abs_nonneg _).trans (endpointVariation_bound hab u)
  have hv' := (abs_nonneg _).trans (endpointVariation_bound hab v)
  exact (mul_le_mul hu hv hv' (hu'.trans hu)).trans (by ring_nf; exact le_rfl)

/-- The full finite estimate for all four color pairs, including the diagonal.
The only mean assumptions concern β at the indices zero and s in each block.
Each cutoff and each calibration can be chosen independently. -/
theorem rawBlockPair_estimate {B C : SieveBlock} (r q : Bool) {a b N : ℕ}
    {σ Δ : ℝ} {δ : ℕ → ℝ} (hN : 0 < N) (hab : a ≤ b) (hb : b ≤ N)
    (hx : ∀ n ∈ Ico a (b + 1), blockRoom B n)
    (hy : ∀ n ∈ Ico a (b + 1), blockRoom C (N - n : ℕ))
    (hF : ∀ e ∈ coprimeRange (blockLimit C) N,
      baseMeanError B (N * e) id (totientRatio (N * e)) (δ e))
    (hG : baseMeanError C N Nat.totient σ Δ) :
    |rawBlockPair B C r q a b N -
      ((b + 1 - a : ℕ) : ℝ) * (colorIntensity r B.k * colorIntensity q C.k * σ)| ≤
      blockCrtError B C r q N + ((b + 1 - a : ℕ) : ℝ) * blockMeanLoss B C r q N δ Δ := by
  apply (abs_sub_le _ (∑ n ∈ Ico a (b + 1),
    pairMean (blockLimit B) (blockLimit C) N (blockCoeff B r n)
      (blockCoeff C q (N - n : ℕ))) _).trans
  refine add_le_add (rawBlockPair_crt r q hN hab hb hx hy) ?_
  simp only [← Nat.card_Ico a (b + 1), ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn =>
    blockMeanLoss_bound r q hN (hx n hn) (hy n hn) hF hG)

end
end Goldbach
