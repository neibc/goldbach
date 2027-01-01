module

public import Goldbach.Recovery

/-!
# Extension of an exact finite range

The annihilating polynomial of a finite set of values has a short
divisor expansion. Coefficient recovery transfers its vanishing
from the interval to every odd squarefree number. No separation of
the real values, and no bound on the coefficients, is assumed.
-/

@[expose] public section

open Finset Filter Real
namespace Goldbach
noncomputable section

/-- Coefficients of a pointwise product, grouped by least common multiple. -/
def lcmCoeffs (a b : ℕ → ℝ) (D E k : ℕ) : ℝ :=
  ∑ u ∈ (Icc 1 D ×ˢ Icc 1 E) with u.1.lcm u.2 = k, a u.1 * b u.2

theorem divisorSum_mul (a b : ℕ → ℝ) (D E n : ℕ) :
    divisorSum (lcmCoeffs a b D E) (D * E) n = divisorSum a D n * divisorSum b E n := by
  let A := Icc 1 D ×ˢ Icc 1 E
  let g (u : ℕ × ℕ) := u.1.lcm u.2
  let f (u : ℕ × ℕ) := (if u.1 ∣ n then a u.1 else 0) * (if u.2 ∣ n then b u.2 else 0)
  have h : ∀ u ∈ A, g u ∈ Icc 1 (D * E) := by
    intro u hu
    obtain ⟨hd,he⟩ := mem_product.mp hu
    obtain ⟨hp,h₁⟩ := mem_Icc.mp hd
    obtain ⟨hq,h₂⟩ := mem_Icc.mp he
    exact mem_Icc.mpr ⟨Nat.lcm_pos hp hq,
      (Nat.lcm_le_mul hp hq).trans (Nat.mul_le_mul h₁ h₂)⟩
  have he : divisorSum a D n * divisorSum b E n = ∑ u ∈ A, f u := by
    rw [divisorSum,divisorSum,sum_mul_sum,sum_product]
  rw [he,← sum_fiberwise_of_maps_to h f,divisorSum]
  apply sum_congr rfl
  intro k _
  have he' (s : Finset (ℕ × ℕ)) : (if k ∣ n then ∑ u ∈ s, a u.1 * b u.2 else 0) =
      ∑ u ∈ s, if k ∣ n then a u.1 * b u.2 else 0 := by
    by_cases h : k ∣ n <;> simp [h]
  rw [lcmCoeffs,he']
  apply sum_congr rfl
  intro u hu
  have hg : u.1.lcm u.2 = k := (mem_filter.mp hu).2
  simp only [f,← hg,Nat.lcm_dvd_iff]
  by_cases h₁ : u.1 ∣ n <;> by_cases h₂ : u.2 ∣ n <;> simp [h₁,h₂]


/-- A constant shift changes only the first coefficient. -/
theorem divisorSum_shift (c : ℕ → ℝ) {D : ℕ} (hD : 1 ≤ D) (v : ℝ) (n : ℕ) :
    divisorSum (fun d => c d - (if d = 1 then v else 0)) D n = divisorSum c D n - v := by
  have he (d : ℕ) : (if d ∣ n then c d - (if d = 1 then v else 0) else 0) =
      (if d ∣ n then c d else 0) - (if d = 1 then v else 0) := by
    by_cases hd : d = 1
    · simp [hd]
    · simp [hd]
  simp only [divisorSum,he,sum_sub_distrib,sum_ite_eq',mem_Icc,le_refl,hD,and_self,
    ite_true]

/-- An annihilator with as many linear factors as there are values. -/
theorem divisorSum_annihilator (c : ℕ → ℝ) {D : ℕ} (hD : 1 ≤ D) (A : Finset ℝ) :
    ∃ b : ℕ → ℝ, ∀ n, divisorSum b (D ^ A.card) n = ∏ v ∈ A, (divisorSum c D n - v) := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,fun n => ?_⟩
    rw [card_empty,pow_zero,prod_empty,divisorSum,Icc_self,sum_singleton,ite_eq_left (one_dvd n)]
  | @insert v A hv ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨lcmCoeffs b (fun d => c d - (if d = 1 then v else 0)) (D ^ A.card) D, ?_⟩
    intro n
    rw [card_insert_of_notMem hv,prod_insert hv,pow_succ,divisorSum_mul,hb,
      divisorSum_shift c hD,mul_comm]


/-- The finite set of real values may change with X. -/
theorem finite_range_extension {α : ℝ} {h : ℕ} (ha : 0 < α) (hh : 0 < h)
    (hah : α * (h : ℝ) < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, 1 ≤ D → (D : ℝ) ≤ X ^ α →
      ∀ (c : ℕ → ℝ) (A : Finset ℝ), A.card ≤ h →
        (∀ n ∈ oddFree X, divisorSum c D n ∈ A) →
          ∀ n : ℕ, Odd n → Squarefree n → divisorSum c D n ∈ A := by
  filter_upwards [divisor_recovery (by positivity) hah,eventually_ge_atTop (1 : ℝ)]
    with X hr hx
  intro D hD hd c A hA he n ho hs
  obtain ⟨b,hb⟩ := divisorSum_annihilator c hD A
  have hl : ((D ^ A.card : ℕ) : ℝ) ≤ X ^ (α * (h : ℝ)) := by
    rw [Nat.cast_pow,Real.rpow_mul_natCast (by linarith : 0 ≤ X)]
    exact (pow_le_pow_right₀ (by exact_mod_cast hD : 1 ≤ (D : ℝ)) hA).trans
      (pow_le_pow_left₀ (by positivity) hd h)
  have hzero : ∀ m ∈ oddFree X, divisorSum b (D ^ A.card) m = 0 := by
    intro m hm
    rw [hb,prod_eq_zero_iff]
    exact ⟨divisorSum c D m,he m hm,sub_self _⟩
  have hc := hr _ hl b hzero
  have hz : divisorSum b (D ^ A.card) n = 0 := by
    refine sum_eq_zero ?_
    intro d h
    split_ifs with hdn
    · exact hc d (mem_Icc.mp h).1 (mem_Icc.mp h).2 (ho.of_dvd_nat hdn)
        (Squarefree.squarefree_of_dvd hdn hs)
    · rfl
  rw [hb,prod_eq_zero_iff] at hz
  obtain ⟨v,hv,hv'⟩ := hz
  rwa [sub_eq_zero.mp hv']


/-- Coefficients at odd squarefree indices see only the odd radical. -/
theorem divisorSum_odd_factor (c : ℕ → ℝ) (D n : ℕ) (hn : n ≠ 0)
    (hc : ∀ d, c d ≠ 0 → Odd d ∧ Squarefree d) :
    ∃ m : ℕ, Odd m ∧ Squarefree m ∧ divisorSum c D n = divisorSum c D m := by
  let S := n.primeFactors.erase 2
  have hs : ∀ p ∈ S, p.Prime := fun _ hp =>
    Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
  have ho : ∀ p ∈ S, Odd p := fun p hp => (hs p hp).odd_of_ne_two (mem_erase.mp hp).1
  have hmn : (∏ p ∈ S, p) ∣ n :=
    (prod_dvd_prod_of_subset S n.primeFactors id (erase_subset _ _)).trans n.prod_primeFactors_dvd
  refine ⟨_,odd_prod_of_odd S ho,prime_set_squarefree hs, sum_congr rfl ?_⟩
  intro d _
  by_cases hd : c d = 0
  · simp [hd]
  obtain ⟨ho',hs'⟩ := hc d hd
  have hiff : d ∣ n ↔ d ∣ ∏ p ∈ S, p := by
    refine ⟨fun h => ?_,fun h => h.trans hmn⟩
    have hsub : d.primeFactors ⊆ S := by
      apply subset_erase.mpr
      refine ⟨Nat.primeFactors_mono h hn,fun h' => ?_⟩
      have hh : Odd (2 : ℕ) := ho'.of_dvd_nat (Nat.dvd_of_mem_primeFactors h')
      obtain ⟨u,hu⟩ := hh
      omega
    have ht := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
    rwa [Nat.prod_primeFactors_of_squarefree hs'] at ht
  simp only [hiff]

theorem finite_range_extension_all {α : ℝ} {h : ℕ} (ha : 0 < α) (hh : 0 < h)
    (hah : α * (h : ℝ) < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, 1 ≤ D → (D : ℝ) ≤ X ^ α →
      ∀ (c : ℕ → ℝ) (A : Finset ℝ), A.card ≤ h →
        (∀ d, c d ≠ 0 → Odd d ∧ Squarefree d) →
        (∀ n ∈ oddFree X, divisorSum c D n ∈ A) →
          ∀ n : ℕ, n ≠ 0 → divisorSum c D n ∈ A := by
  filter_upwards [finite_range_extension ha hh hah] with X hr
  intro D hD hd c A hA hc he n hn
  obtain ⟨m,ho,hs,hm⟩ := divisorSum_odd_factor c D n hn hc
  rw [hm]
  exact hr D hD hd c A hA he m ho hs

end
end Goldbach
