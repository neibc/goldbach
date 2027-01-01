module

public import Goldbach.Calibration
public import Goldbach.DivisorCube

/-!
# The finite joint mean of two squarefree divisor sums

Select two subsets of a finite set of primes independently. Each prime
coprime to N is selected on each side with probability 1 / (p - 1).
Restricting to disjoint subsets reproduces the compatibility factor of
the Chinese remainder theorem. No distributional assumption on integers
or convergence of an infinite product is used.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

/-- Write a product of two local alternatives as a product over the selected
set and its relative complement. -/
theorem joint_choice_prod {P U : Finset ℕ} (hu : U ⊆ P) (a b : ℕ → ℝ) :
    (∏ p ∈ P, if p ∈ U then a p else b p) = (∏ p ∈ U, a p) * ∏ p ∈ P \ U, b p := by
  have hc : P.filter (fun p => p ∉ U) = P \ U := by ext p; simp
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hu, hc]

theorem joint_sum_choice (P : Finset ℕ) (f : ℕ → Bool → ℝ) :
    (∑ U ∈ P.powerset, ∏ p ∈ P, f p (decide (p ∈ U))) =
      ∏ p ∈ P, (f p true + f p false) := by
  rw [prod_add]
  refine sum_congr rfl fun U hu => ?_
  rw [← joint_choice_prod (mem_powerset.mp hu) (fun p => f p true) (fun p => f p false)]
  exact prod_congr rfl fun p _ => by by_cases h : p ∈ U <;> simp [h]

/-- Sum independently over two copies of the Boolean cube. -/
theorem joint_sum_choices (P : Finset ℕ) (f : ℕ → Bool → Bool → ℝ) :
    (∑ U ∈ P.powerset, ∑ V ∈ P.powerset, ∏ p ∈ P,
      f p (decide (p ∈ U)) (decide (p ∈ V))) =
    ∏ p ∈ P, ((f p true true + f p true false) + (f p false true + f p false false)) := by
  rw [← joint_sum_choice P (fun p x => f p x true + f p x false)]
  exact sum_congr rfl fun U _ => joint_sum_choice P (fun p => f p (decide (p ∈ U)))

/-- The weight of one coordinate, requiring A on the left, B on the right
and forbidding simultaneous selection. -/
def jointCell (v : ℕ → ℝ) (A B : Finset ℕ) (p : ℕ) (x y : Bool) : ℝ :=
  if (p ∈ A → x = true) ∧ (p ∈ B → y = true) ∧ (x = true → y ≠ true) then
    (if x then v p else 1 - v p) * (if y then v p else 1 - v p)
  else 0

theorem joint_cell_prod {P U V A B : Finset ℕ} (hu : U ⊆ P)
    (hv : V ⊆ P) (ha : A ⊆ P) (hb : B ⊆ P) (v : ℕ → ℝ) :
    (∏ p ∈ P, jointCell v A B p (decide (p ∈ U)) (decide (p ∈ V))) =
    if A ⊆ U ∧ B ⊆ V ∧ Disjoint U V then selectionWeight P U v * selectionWeight P V v
    else 0 := by
  have he : (∀ p ∈ P, (p ∈ A → p ∈ U) ∧ (p ∈ B → p ∈ V) ∧ (p ∈ U → p ∉ V)) ↔
      A ⊆ U ∧ B ⊆ V ∧ Disjoint U V := by
    constructor
    · intro h
      exact ⟨fun p hp => (h p (ha hp)).1 hp, fun p hp => (h p (hb hp)).2.1 hp,
        disjoint_left.mpr fun p hp => (h p (hu hp)).2.2 hp⟩
    · rintro ⟨h₁,h₂,h₃⟩ p _
      exact ⟨fun h => h₁ h, fun h => h₂ h, fun h => disjoint_left.mp h₃ h⟩
  simp only [jointCell, ne_eq, decide_eq_true_eq]
  rw [prod_ite_zero, prod_mul_distrib, joint_choice_prod hu, joint_choice_prod hv]
  simp only [he, selectionWeight]

/-- The product of the local probabilities of no common selection. -/
def jointAvoid (P : Finset ℕ) (N : ℕ) : ℝ :=
  ∏ p ∈ P, (1 - (primeProbability N Nat.totient p) ^ 2)

/-- At a prime coprime to N, the probability of selecting the left side and
omitting the right side is 1/p times the probability of no overlap.
At a prime dividing N, the left side is never selected. -/
theorem joint_prime_factor (N : ℕ) {p : ℕ} (hp : p.Prime) :
    primeProbability N Nat.totient p * (1 - primeProbability N Nat.totient p) =
    (1 - primeProbability N Nat.totient p ^ 2) * primeProbability N id p := by
  by_cases h : p.Coprime N
  · have ht : 0 < (p.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
    have hp' : (p : ℝ) = (p.totient : ℝ) + 1 := by
      exact_mod_cast (by rw [Nat.totient_prime hp]; have := hp.two_le; omega :
        p = p.totient + 1)
    unfold primeProbability
    rw [ite_eq_left h, ite_eq_left h, id_eq, hp']
    field_simp
    ring
  · simp [primeProbability, h]

/-- Sum the four choices at one prime. -/
theorem joint_cell_sum (N : ℕ) {p : ℕ} (hp : p.Prime) (A B : Finset ℕ) :
    let v := primeProbability N Nat.totient
    (jointCell v A B p true true + jointCell v A B p true false) +
      (jointCell v A B p false true + jointCell v A B p false false) =
    if p ∈ A → p ∉ B then
      (1 - v p ^ 2) * (if p ∈ A then primeProbability N id p else 1) *
        (if p ∈ B then primeProbability N id p else 1)
    else 0 := by
  have he := joint_prime_factor N hp
  by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;>
    simp [jointCell, ha, hb] <;> linarith only [he]

/-- The probability of requiring two given subsets and avoiding overlaps.
For primes dividing the modulus both inclusion probabilities vanish. -/
theorem joint_subset {P A B : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (ha : A ⊆ P) (hb : B ⊆ P) (N : ℕ) :
    let v := primeProbability N Nat.totient
    (∑ U ∈ P.powerset, ∑ V ∈ P.powerset,
      if A ⊆ U ∧ B ⊆ V ∧ Disjoint U V then selectionWeight P U v * selectionWeight P V v
      else 0) =
    if Disjoint A B then jointAvoid P N * (∏ p ∈ A, primeProbability N id p) *
      ∏ p ∈ B, primeProbability N id p else 0 := by
  let v := primeProbability N Nat.totient
  have he : (∀ p ∈ P, p ∈ A → p ∉ B) ↔ Disjoint A B :=
    ⟨fun h => disjoint_left.mpr fun p hp => h p (ha hp) hp,
     fun h _ _ hp => disjoint_left.mp h hp⟩
  calc
    _ = ∑ U ∈ P.powerset, ∑ V ∈ P.powerset, ∏ p ∈ P,
        jointCell v A B p (decide (p ∈ U)) (decide (p ∈ V)) := by
      refine sum_congr rfl fun U hu => sum_congr rfl fun V hv => ?_
      exact (joint_cell_prod (mem_powerset.mp hu) (mem_powerset.mp hv) ha hb v).symm
    _ = _ := by
      rw [joint_sum_choices]
      have hl := prod_congr (s₁ := P) (s₂ := P) rfl
        (fun p hp => joint_cell_sum N (hP p hp) A B)
      unfold v
      rw [hl, prod_ite_zero, prod_mul_distrib, prod_mul_distrib,
        prod_ite_mem, prod_ite_mem, inter_eq_right.mpr ha, inter_eq_right.mpr hb]
      simp only [he, jointAvoid]

/-- Taking both required sets empty gives the probability of disjointness. -/
theorem joint_avoid_probability {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    let v := primeProbability N Nat.totient
    (∑ U ∈ P.powerset, ∑ V ∈ P.powerset,
      if Disjoint U V then selectionWeight P U v * selectionWeight P V v else 0) =
        jointAvoid P N := by
  simpa using joint_subset hP (empty_subset P) (empty_subset P) N

/-- Nonzero coefficients up to the cutoff are supported on squarefree
products of primes from P. There is no sign requirement on coefficients. -/
def jointSupported (P : Finset ℕ) (D : ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ d ∈ Icc 1 D, F d ≠ 0 → Squarefree d ∧ d.primeFactors ⊆ P

/-- A sampled divisor sum, including the probability of the selected set. -/
def jointSample (P : Finset ℕ) (N D : ℕ) (F : ℕ → ℝ) (U : Finset ℕ) : ℝ :=
  selectionWeight P U (primeProbability N Nat.totient) * divisorSum F D (∏ p ∈ U, p)

/-- Expectation of the product times the indicator of disjoint selections. -/
def jointExpectation (P : Finset ℕ) (N D E : ℕ) (F G : ℕ → ℝ) : ℝ :=
  ∑ U ∈ P.powerset, ∑ V ∈ P.powerset,
    if Disjoint U V then jointSample P N D F U * jointSample P N E G V else 0

/-- The finite singular factor uses only the primes in P coprime to N in
the avoidance product. The totient ratio uses all prime factors of N. -/
def jointSingular (P : Finset ℕ) (N : ℕ) : ℝ := totientRatio N * jointAvoid P N

theorem joint_dvd {U : Finset ℕ} (hp : ∀ p ∈ U, p.Prime) {d : ℕ} (hd : Squarefree d) :
    d ∣ (∏ p ∈ U, p) ↔ d.primeFactors ⊆ U := by
  constructor
  · intro h
    have hz : ∏ p ∈ U, p ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero
    have hsub := Nat.primeFactors_mono h hz
    rwa [Nat.primeFactors_prod hp] at hsub
  · intro hi
    have h := prod_dvd_prod_of_subset _ _ (fun p => p) hi
    rwa [Nat.prod_primeFactors_of_squarefree hd] at h

theorem joint_sample_expansion {P U : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {D : ℕ} {F : ℕ → ℝ} (hf : jointSupported P D F) (hu : U ⊆ P) (N : ℕ) :
    jointSample P N D F U =
      ∑ d ∈ Icc 1 D, (if d.primeFactors ⊆ U then
        selectionWeight P U (primeProbability N Nat.totient) else 0) * F d := by
  rw [jointSample, divisorSum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : F d = 0
  · simp [h]
  have he := joint_dvd (U := U) (fun p hp => hP p (hu hp)) (hf d hd h).1
  by_cases ha : d.primeFactors ⊆ U <;> simp [he, ha]

/-- Each marginal is exactly the coefficient sum with totient denominator. -/
theorem joint_sample_mean {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {D : ℕ} {F : ℕ → ℝ} (hf : jointSupported P D F) (N : ℕ) :
    ∑ U ∈ P.powerset, jointSample P N D F U = totientMean D N F := by
  calc
    _ = ∑ U ∈ P.powerset, ∑ d ∈ Icc 1 D, (if d.primeFactors ⊆ U then
        selectionWeight P U (primeProbability N Nat.totient) else 0) * F d :=
      sum_congr rfl fun _ hu => joint_sample_expansion hP hf (mem_powerset.mp hu) N
    _ = _ := by
      rw [sum_comm, totientMean, factorMean, coprimeRange, sum_filter]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_mul]
      by_cases hz : F d = 0
      · simp [hz]
      obtain ⟨hsq, hs⟩ := hf d hd hz
      rw [selection_subset hs, primeProbability_product N (Or.inr rfl) hsq]
      split <;> ring

/-- The contribution of a single pair of divisors at a single pair of selections. -/
def jointTerm (P : Finset ℕ) (N : ℕ) (F G : ℕ → ℝ) (U V : Finset ℕ) (d e : ℕ) : ℝ :=
  (if d.primeFactors ⊆ U ∧ e.primeFactors ⊆ V ∧ Disjoint U V then
    selectionWeight P U (primeProbability N Nat.totient) *
    selectionWeight P V (primeProbability N Nat.totient) else 0) * (F d * G e)

theorem joint_pair_expansion {P U V : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {D E : ℕ} {F G : ℕ → ℝ} (hf : jointSupported P D F) (hg : jointSupported P E G)
    (hu : U ⊆ P) (hv : V ⊆ P) (N : ℕ) :
    (if Disjoint U V then jointSample P N D F U * jointSample P N E G V else 0) =
      ∑ z ∈ (Icc 1 D) ×ˢ (Icc 1 E), jointTerm P N F G U V z.1 z.2 := by
  rw [joint_sample_expansion hP hf hu, joint_sample_expansion hP hg hv]
  by_cases h : Disjoint U V
  · rw [ite_eq_left h, sum_mul_sum, sum_product]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    by_cases hd : d.primeFactors ⊆ U <;> by_cases he : e.primeFactors ⊆ V <;>
      simp [jointTerm, hd, he, h]
    ring
  · simp [jointTerm, h]

/-- Only CRT-compatible pairs of divisors can contribute after summing
over disjoint selections, each with the same avoidance factor. -/
theorem joint_pair_term {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {D E : ℕ} {F G : ℕ → ℝ} (hf : jointSupported P D F) (hg : jointSupported P E G)
    {d e : ℕ} (hd : d ∈ Icc 1 D) (he : e ∈ Icc 1 E) (N : ℕ) :
    (∑ U ∈ P.powerset, ∑ V ∈ P.powerset, jointTerm P N F G U V d e) =
      jointAvoid P N * (if (d * e).Coprime N ∧ d.Coprime e then
        F d * G e / ((d : ℝ) * e) else 0) := by
  by_cases hfd : F d = 0
  · simp [jointTerm, hfd]
  by_cases hge : G e = 0
  · simp [jointTerm, hge]
  obtain ⟨hsd, hpd⟩ := hf d hd hfd
  obtain ⟨hse, hpe⟩ := hg e he hge
  simp_rw [jointTerm, ← sum_mul]
  rw [joint_subset hP hpd hpe N, primeProbability_product N (Or.inl rfl) hsd,
    primeProbability_product N (Or.inl rfl) hse]
  simp only [Nat.disjoint_primeFactors hsd.ne_zero hse.ne_zero, Nat.coprime_mul_iff_left,
    id_eq]
  by_cases hc : (d.Coprime N ∧ e.Coprime N) ∧ d.Coprime e
  · rw [ite_eq_left hc, ite_eq_left hc.2, ite_eq_left hc.1.1, ite_eq_left hc.1.2]
    ring
  rw [ite_eq_right hc, mul_zero]
  by_cases hde : d.Coprime e
  · rw [ite_eq_left hde]
    by_cases hdN : d.Coprime N
    · have heN : ¬ e.Coprime N := fun h => hc ⟨⟨hdN, h⟩, hde⟩
      rw [ite_eq_right heN, mul_zero, zero_mul]
    · rw [ite_eq_right hdN, mul_zero, zero_mul, zero_mul]
  · rw [ite_eq_right hde, zero_mul]

theorem joint_expectation_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {D E : ℕ} {F G : ℕ → ℝ} (hf : jointSupported P D F) (hg : jointSupported P E G)
    (N : ℕ) :
    jointExpectation P N D E F G = jointAvoid P N *
      ∑ z ∈ compatibleDivisors D E N, F z.1 * G z.2 / ((z.1 : ℝ) * z.2) := by
  calc
    _ = ∑ uv ∈ P.powerset ×ˢ P.powerset, ∑ z ∈ (Icc 1 D) ×ˢ (Icc 1 E),
        jointTerm P N F G uv.1 uv.2 z.1 z.2 := by
      rw [jointExpectation, sum_product]
      exact sum_congr rfl fun _ hu => sum_congr rfl fun _ hv =>
        joint_pair_expansion hP hf hg (mem_powerset.mp hu) (mem_powerset.mp hv) N
    _ = _ := by
      rw [sum_comm, compatibleDivisors, sum_filter, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [sum_product]
      exact joint_pair_term hP hf hg (mem_product.mp hz).1 (mem_product.mp hz).2 N

/-- The exact finite identity holds without any sign hypotheses. -/
theorem pairMean_mul_jointSingular {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {D E N : ℕ} {F G : ℕ → ℝ} (hf : jointSupported P D F) (hg : jointSupported P E G)
    (hN : 0 < N) :
    pairMean D E N F G * jointSingular P N = jointExpectation P N D E F G := by
  have h : reducedDensity N * totientRatio N = 1 := by
    simpa [show totientRatio 1 = 1 by simp [totientRatio]] using
      reducedDensity_mul_ratio hN (Nat.coprime_one_left N)
  rw [pairMean, jointSingular, joint_expectation_eq hP hf hg, mul_mul_mul_comm, h,
    one_mul, mul_comm]

/-- Removing disjointness can only increase the expectation when the
sampled divisor sums are nonnegative. No bound on their size is needed. -/
theorem joint_expectation_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {D E : ℕ} {F G : ℕ → ℝ} (hf : jointSupported P D F) (hg : jointSupported P E G)
    (hposF : ∀ U ⊆ P, 0 ≤ divisorSum F D (∏ p ∈ U, p))
    (hposG : ∀ V ⊆ P, 0 ≤ divisorSum G E (∏ p ∈ V, p)) (N : ℕ) :
    jointExpectation P N D E F G ≤ totientMean D N F * totientMean E N G := by
  have hw : ∀ U ⊆ P, 0 ≤ selectionWeight P U (primeProbability N Nat.totient) := by
    have hp : ∀ p ∈ P, 0 ≤ primeProbability N Nat.totient p ∧
        primeProbability N Nat.totient p ≤ 1 :=
      fun p hm => primeProbability_range N (Or.inr rfl) (hP p hm)
    exact fun _ hu => mul_nonneg (prod_nonneg fun _ hs => (hp _ (hu hs)).1)
      (prod_nonneg fun _ hs => sub_nonneg.mpr (hp _ (mem_sdiff.mp hs).1).2)
  rw [← joint_sample_mean hP hf, ← joint_sample_mean hP hg, sum_mul_sum, jointExpectation]
  refine sum_le_sum fun U hu => sum_le_sum fun V hv => ?_
  split
  · exact le_rfl
  · have hu' := mem_powerset.mp hu
    have hv' := mem_powerset.mp hv
    exact mul_nonneg (mul_nonneg (hw U hu') (hposF U hu'))
      (mul_nonneg (hw V hv') (hposG V hv'))

theorem joint_singular_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {N : ℕ} (hN : 0 < N) (he : 2 ∣ N) : 0 < jointSingular P N := by
  have ht := Nat.totient_pos.mpr hN
  unfold jointSingular totientRatio jointAvoid
  refine mul_pos (by positivity) (prod_pos fun p hp => ?_)
  have hl := (primeProbability_range N (Or.inr rfl) (hP p hp)).1
  have hh := primeProbability_half (hP p hp) (Or.inr ⟨rfl, he⟩)
  nlinarith

/-- For positive even N, division by the finite singular factor is valid. -/
theorem pairMean_eq_joint {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {D E N : ℕ} {F G : ℕ → ℝ} (hf : jointSupported P D F) (hg : jointSupported P E G)
    (hN : 0 < N) (he : 2 ∣ N) :
    pairMean D E N F G = jointExpectation P N D E F G / jointSingular P N := by
  exact (eq_div_iff (joint_singular_pos hP hN he).ne').mpr
    (pairMean_mul_jointSingular hP hf hg hN)

/-- The finite joint mean bound. The signs of the divisor coefficients
are unrestricted. It suffices to test nonnegativity on products from P. -/
theorem pairMean_le_joint {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {D E N : ℕ} {F G : ℕ → ℝ} (hf : jointSupported P D F) (hg : jointSupported P E G)
    (hposF : ∀ U ⊆ P, 0 ≤ divisorSum F D (∏ p ∈ U, p))
    (hposG : ∀ V ⊆ P, 0 ≤ divisorSum G E (∏ p ∈ V, p))
    (hN : 0 < N) (he : 2 ∣ N) :
    pairMean D E N F G ≤ totientMean D N F * totientMean E N G / jointSingular P N := by
  rw [le_div_iff₀ (joint_singular_pos hP hN he), pairMean_mul_jointSingular hP hf hg hN]
  exact joint_expectation_le hP hf hg hposF hposG N

/-- The local factors in elementary prime notation. -/
theorem joint_singular_product {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    jointSingular P N = ((N : ℝ) / N.totient) *
      ∏ p ∈ P.filter (fun p => p.Coprime N), (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  rw [jointSingular, totientRatio, jointAvoid, prod_filter]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  by_cases hc : p.Coprime N
  · have h := hP p hp
    rw [primeProbability, ite_eq_left hc, ite_eq_left hc, Nat.totient_prime h,
      Nat.cast_sub h.one_le, Nat.cast_one, one_div_pow]
  · simp [primeProbability, hc]

theorem joint_supported_below {L D : ℕ} {F : ℕ → ℝ} (hd : D ≤ L)
    (hf : ∀ d ∈ Icc 1 D, F d ≠ 0 → Squarefree d) :
    jointSupported ((Icc 2 L).filter Nat.Prime) D F := by
  intro d h hfd
  refine ⟨hf d h hfd, ?_⟩
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le,
    (Nat.le_of_mem_primeFactors hp).trans ((mem_Icc.mp h).2.trans hd)⟩, hprime⟩

/-- With pointwise nonnegativity on squarefree inputs, taking every prime
up to the larger cutoff gives a bound without a separate choice of P. -/
theorem pairMean_le_squarefree {D E N : ℕ} {F G : ℕ → ℝ}
    (hf : ∀ d ∈ Icc 1 D, F d ≠ 0 → Squarefree d)
    (hg : ∀ e ∈ Icc 1 E, G e ≠ 0 → Squarefree e)
    (hposF : ∀ n : ℕ, Squarefree n → 0 ≤ divisorSum F D n)
    (hposG : ∀ n : ℕ, Squarefree n → 0 ≤ divisorSum G E n)
    (hN : 0 < N) (he : 2 ∣ N) :
    pairMean D E N F G ≤ totientMean D N F * totientMean E N G /
      (((N : ℝ) / N.totient) * ∏ p ∈ ((Icc 2 (max D E)).filter Nat.Prime).filter
        (fun p => p.Coprime N), (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
  let P := (Icc 2 (max D E)).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hs : ∀ U ⊆ P, Squarefree (∏ p ∈ U, p) := by
    intro U hu
    have h := Nat.squarefree_prod_primeFactors (∏ p ∈ U, p)
    rwa [Nat.primeFactors_prod (fun p hp => hP p (hu hp))] at h
  rw [← joint_singular_product hP]
  exact pairMean_le_joint hP (joint_supported_below (le_max_left D E) hf)
    (joint_supported_below (le_max_right D E) hg) (fun U hu => hposF _ (hs U hu))
    (fun U hu => hposG _ (hs U hu)) hN he

end
end Goldbach
