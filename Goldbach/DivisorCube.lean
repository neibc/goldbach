module

public import Goldbach.PrimeGrid
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Squarefree

/-!
# A finite obstruction for a divisor sum

If the cutoff is below the product of a set of primes, each divisor
misses at least one prime. Toggling that prime cancels its contribution
to the alternating sum on the Boolean cube.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

/-- A real divisor sum with a fixed list of coefficients. -/
def divisorSum (c : ℕ → ℝ) (D n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, if d ∣ n then c d else 0

theorem missing_prime_cancels {S : Finset ℕ} {p d : ℕ} (hp : p ∈ S) (hc : d.Coprime p)
    (v : ℝ) :
    ∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) *
      (if d ∣ ∏ q ∈ U, q then v else 0) = 0 := by
  have he : S.powerset = (insert p (S.erase p)).powerset := by rw [insert_erase hp]
  rw [he, sum_powerset_insert (notMem_erase p S), ← sum_add_distrib]
  apply sum_eq_zero
  intro U hu
  have hsub := mem_powerset.mp hu
  have hn := notMem_mono hsub (notMem_erase p S)
  have hk := card_le_card hsub
  rw [card_erase_of_mem hp] at hk
  have hl := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
  have hx : S.card - U.card = S.card - (U.card + 1) + 1 := by omega
  simp only [prod_insert hn, hc.dvd_mul_left, card_insert_of_notMem hn, hx, pow_succ]
  ring

theorem divisor_cube_cancels (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℝ) {D : ℕ} (hd : D < ∏ p ∈ S, p) :
    ∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) *
        divisorSum c D (∏ q ∈ U, q) = 0 := by
  unfold divisorSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro d h
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
  have hex : ∃ p ∈ S, ¬ p ∣ d := by
    by_contra! he
    have hh := prod_primes_dvd d (fun p h => (hs p h).prime) he
    exact (h₂.trans_lt hd).not_ge (Nat.le_of_dvd h₁ hh)
  obtain ⟨p,hp,hv⟩ := hex
  exact missing_prime_cancels hp (((hs p hp).coprime_iff_not_dvd.mpr hv).symm) (c d)


theorem grid_sum_over_subsets (S : Finset ℕ) (b : ℕ → ℕ) :
    ∑ U ∈ S.powerset, (-1 : ℤ) ^ (S.card - U.card) * (b U.card : ℤ) =
    ∑ k ∈ range (S.card + 1), gridCoeff S.card k * (b k : ℤ) := by
  rw [sum_powerset_apply_card (fun k => (-1 : ℤ) ^ (S.card - k) * b k)]
  apply sum_congr rfl
  intro k _
  rw [nsmul_eq_mul, gridCoeff]
  ring

/-- On the Boolean cube the total absolute error must be at least one
for every nonconstant cardinality pattern of bits. -/
theorem divisor_cube_rigidity (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hp : (S.card + 1).Prime) (c : ℕ → ℝ) {D : ℕ} (hd : D < ∏ p ∈ S, p)
    {b : ℕ → ℕ} (hb : ∀ k ≤ S.card, b k ≤ 1)
    (he : ∑ U ∈ S.powerset, |(b U.card : ℝ) - divisorSum c D (∏ p ∈ U, p)| < 1) :
    (∀ k ≤ S.card, b k = 0) ∨ (∀ k ≤ S.card, b k = 1) := by
  refine grid_bits_constant hb (prime_grid_dvd hp ?_)
  rw [← grid_sum_over_subsets]
  let z := ∑ U ∈ S.powerset, (-1 : ℤ) ^ (S.card - U.card) * (b U.card : ℤ)
  have hz : |(z : ℝ)| < 1 := by
    calc
      _ = |∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) *
            ((b U.card : ℝ) - divisorSum c D (∏ p ∈ U, p))| := by
        simp only [mul_sub, sum_sub_distrib, divisor_cube_cancels S hs c hd, sub_zero,
          z, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
      _ ≤ _ := abs_sum_le_sum_abs _ _
      _ = ∑ U ∈ S.powerset, |(b U.card : ℝ) - divisorSum c D (∏ p ∈ U, p)| := by
          simp only [abs_mul, abs_neg_one_pow, one_mul]
      _ < _ := he
  have hz' : |z| < 1 := by exact_mod_cast hz
  change z = 0
  rw [abs_lt] at hz'
  omega

/-- The contradiction obtained after selecting a homogeneous subset in the paper. -/
theorem no_divisor_cube_drop (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hp : (S.card + 1).Prime) (c : ℕ → ℝ) {D : ℕ} (hd : D < ∏ p ∈ S, p)
    {b : ℕ → ℕ} (hb : ∀ k ≤ S.card, b k ≤ 1) (h₀ : b 0 = 1) (h₁ : b 1 = 0) :
    ∃ U ∈ S.powerset, 1 / (2 : ℝ)^S.card ≤
        |(b U.card : ℝ) - divisorSum c D (∏ p ∈ U, p)| := by
  by_contra! he
  have ht := sum_lt_sum_of_nonempty (powerset_nonempty S) he
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_one_div, div_self (by positivity)] at ht
  rcases divisor_cube_rigidity S hs hp c hd hb ht with hz | ho
  · have := hz 0 (Nat.zero_le _)
    omega
  · have hp' := hp.two_le
    have := ho 1 (by omega)
    omega

end
end Goldbach
