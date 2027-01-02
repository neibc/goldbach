module

public import Goldbach.PairWeight

/-!
# Count columns via a small family of divisors

A zero column is specified by a forced divisor and its cofactor.
Two integer endpoints specify the large primes. One binary choice
per pair of intervals specifies the other forced primes.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem cover_count {S T : Finset ℕ} {X P : ℝ}
    (h : ∀ d ∈ S, 0 < d ∧ (d : ℝ) ≤ X ∧ ∃ m ∈ T, m ∣ d ∧ P ≤ log m) :
    (S.card : ℝ) ≤ T.card * exp (log X - P) := by
  let Q := Icc 1 ⌊exp (log X - P)⌋₊
  have hsub : S ⊆ (T ×ˢ Q).image (fun p => p.1*p.2) := by
    intro d hd
    obtain ⟨hd₀,hdX,m,hm,hdiv,hcost⟩ := h d hd
    have hmp := Nat.pos_of_dvd_of_pos hdiv hd₀
    have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hmp
    have hq := Nat.div_pos (Nat.le_of_dvd hd₀ hdiv) hmp
    have hq₀ : 0 < ((d/m : ℕ) : ℝ) := Nat.cast_pos.mpr hq
    have he : log ((d/m : ℕ) : ℝ) + log m ≤ log X := by
      rw [← log_mul hq₀.ne' hm₀.ne',← Nat.cast_mul,Nat.div_mul_cancel hdiv]
      exact log_le_log (Nat.cast_pos.mpr hd₀) hdX
    have hle : ((d/m : ℕ) : ℝ) ≤ exp (log X-P) := by
      rw [← log_le_log_iff hq₀ (exp_pos _),log_exp]
      linarith
    exact mem_image.mpr ⟨(m,d/m),mem_product.mpr ⟨hm,mem_Icc.mpr ⟨hq,Nat.le_floor hle⟩⟩,
      Nat.mul_div_cancel' hdiv⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_product] at hc
  simp only [Q,Nat.card_Icc,Nat.add_sub_cancel] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) (Nat.cast_nonneg _)

def forcedCodes (C r t : ℝ) (k : ℕ) : Finset ℕ :=
  let I := range (⌊C^2*t^2⌋₊ + 1)
  ((I ×ˢ I) ×ˢ (range k).powerset).image (fun p =>
    ∏ x ∈ (p.1.2.primesLE \ p.1.1.primesLE) ∪ chosenPrimes (√C) r t k p.2, x)

theorem forcedCodes_card {C r ε : ℝ} (he : 0 < ε) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ((forcedCodes C r t k).card : ℝ) ≤ exp (ε*t) := by
  filter_upwards [eventually_ge_atTop 1,
    scale_polynomial 4 ((C^2+1)^2 * (2:ℝ)^k) he] with t ht h
  unfold forcedCodes
  dsimp only
  apply le_trans _ h
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  simp only [card_product,card_range,card_powerset,Nat.cast_mul,Nat.cast_add,
    Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  have hc : (⌊C^2*t^2⌋₊ : ℝ)+1 ≤ (C^2+1)*t^2 := by
    nlinarith [Nat.floor_le (by positivity : 0 ≤ C^2*t^2)]
  have hl : 0 ≤ (⌊C^2*t^2⌋₊ : ℝ)+1 := by positivity
  refine (mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self hl hc) (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
  apply le_of_eq
  ring

theorem silent_cost {X C t : ℝ} {d : ℕ} (hC : 1 < C) (hX : 0 < X) (ht : 2 ≤ t^2)
    (hd : d ∈ zeroColumns X (C*X) (X/t^2)) :
    0 < d ∧ (d : ℝ) ≤ X ∧ t^2 ≤ X/d ∧ intervalPrimeCost C (X/d) ≤ log X ∧
      (∏ p ∈ primeSlice (X/d) (C*(X/d)), p) ∣ d := by
  obtain ⟨hp,hd',ho,hf,hz⟩ := mem_zeroColumns.mp hd
  have hp₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hp
  have hde := (le_div_iff₀ (by linarith : 0 < t^2)).mp hd'
  have hdx := hd'.trans (div_le_self hX.le (by linarith))
  have hu := (le_div_iff₀ hp₀).mpr (show t^2 * d ≤ X by rwa [mul_comm])
  have he : d * (X / d) = X := mul_div_cancel₀ X hp₀.ne'
  have hdiv := silent_forces_primes hp ho hf hz (ht.trans hu) he.ge
    (show d * (C * (X/d)) ≤ C*X by rw [mul_left_comm,he])
  refine ⟨hp,hdx,hu,?_,hdiv⟩
  rw [intervalPrimeCost,← primeSlice_log (le_mul_of_one_le_left (by positivity) hC.le),
    ← log_prime_product (fun _ h => (mem_primeSlice.mp h).1)]
  exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hdiv hp))
    ((Nat.cast_le.mpr (Nat.le_of_dvd hp hdiv)).trans hdx)

theorem encode_forced {C r t u a : ℝ} {k d : ℕ} {J : Finset ℕ}
    (hC : 1 < C) (ht : 0 < t) (hd : 0 < d) (hu : t^2 ≤ u) (hu' : u ≤ C*t^2)
    (hb : ∀ p ∈ chosenPrimes (√C) r t k J, p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ t^2)
    (hw : a ≤ ∑ p ∈ chosenPrimes (√C) r t k J, log (p : ℝ))
    (hJ : J ∈ (range k).powerset)
    (hs : ∀ p ∈ chosenPrimes (√C) r t k J, p ∣ d)
    (hp : (∏ p ∈ primeSlice u (C*u), p) ∣ d) :
    ∃ m ∈ forcedCodes C r t k, m ∣ d ∧ minPrimeCost C (t^2) + a ≤ log m := by
  have hc := zero_lt_one.trans hC
  have hu₀ : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hcu := le_mul_of_one_le_left hu₀.le hC.le
  have hbound : C*u ≤ C^2*t^2 := by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu' hc.le
  let P := primeSlice u (C*u)
  let S := chosenPrimes (√C) r t k J
  have hpr : ∀ p ∈ P ∪ S, p.Prime := by
    intro p h
    rcases mem_union.mp h with h | h
    · exact (mem_primeSlice.mp h).1
    exact (hb p h).1
  have hdis : Disjoint P S := disjoint_left.mpr fun p h₁ h₂ =>
    (mem_primeSlice.mp h₁).2.1.not_ge ((hb p h₂).2.2.trans hu)
  refine ⟨∏ p ∈ P ∪ S, p,?_,?_,?_⟩
  · exact mem_image.mpr ⟨((⌊u⌋₊,⌊C*u⌋₊),J),
      mem_product.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hcu.trans hbound))),
         mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hbound))⟩,hJ⟩,rfl⟩
  · have hsub : P ∪ S ⊆ d.primeFactors := by
      intro p h
      refine Nat.mem_primeFactors.mpr ⟨hpr p h,?_,hd.ne'⟩
      rcases mem_union.mp h with h | h
      · exact dvd_trans (dvd_prod_of_mem _ h) hp
      exact hs p h
    exact (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans (Nat.prod_primeFactors_dvd d)
  rw [log_prime_product hpr,sum_union hdis,primeSlice_log hcu]
  exact add_le_add (minPrimeCost_le hC (sq_nonneg _) hu) hw

end
end Goldbach
