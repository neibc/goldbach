module

public import Goldbach.Persistence
public import Goldbach.ShellRecovery

/-!
# Exact coefficient recovery from odd squarefree integers in (X,2X]

The proof holds for all sufficiently large real X at any fixed
exponent strictly between zero and one. Even and nonsquarefree
indices are invisible on these rows and are excluded in the conclusion.
-/

@[expose] public section

open Finset Filter Real
namespace Goldbach
noncomputable section

theorem prime_set_squarefree {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
  rwa [Nat.primeFactors_prod hp] at h

/-- Powerset coordinates for the divisor transform. -/
theorem divisor_products_powerset {G : Type*} [AddCommMonoid G] (c : ℕ → G) (D : ℕ)
    {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    (∑ U ∈ S.powerset, if (∏ p ∈ U, p) ≤ D then c (∏ p ∈ U, p) else 0) =
      ∑ d ∈ Icc 1 D, if d ∣ (∏ p ∈ S, p) then c d else 0 := by
  let n := ∏ p ∈ S, p
  have hn : Squarefree n := prime_set_squarefree hs
  have hfac : n.primeFactors = S := Nat.primeFactors_prod hs
  let A := (Icc 1 D).filter fun d => d ∣ n
  let B := S.powerset.filter fun U => (∏ p ∈ U, p) ≤ D
  rw [← sum_filter,← sum_filter]
  change (∑ U ∈ B, c (∏ p ∈ U, p)) = ∑ d ∈ A, c d
  apply sum_bij' (fun U _ => ∏ p ∈ U, p) (fun d _ => Nat.primeFactors d)
  · intro U hu
    obtain ⟨hsub,hle⟩ := mem_filter.mp hu
    have h := mem_powerset.mp hsub
    have hp : 0 < ∏ p ∈ U, p := prod_pos fun p hp => (hs p (h hp)).pos
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hle⟩,prod_dvd_prod_of_subset U S id h⟩
  · intro d hd
    obtain ⟨hd',hdv⟩ := mem_filter.mp hd
    have hpr := Nat.primeFactors_mono hdv hn.ne_zero
    rw [hfac] at hpr
    exact mem_filter.mpr ⟨mem_powerset.mpr hpr, by
      rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hdv hn)]
      exact (mem_Icc.mp hd').2⟩
  · intro U hu
    exact Nat.primeFactors_prod (fun p hp => hs p (mem_powerset.mp (mem_filter.mp hu).1 hp))
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree
      (Squarefree.squarefree_of_dvd (mem_filter.mp hd).2 hn)
  · intro U _
    rfl

theorem divisorSum_powerset (c : ℕ → ℝ) (D : ℕ)
    {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    (∑ U ∈ S.powerset, if (∏ p ∈ U, p) ≤ D then c (∏ p ∈ U, p) else 0) =
      divisorSum c D (∏ p ∈ S, p) := by
  exact divisor_products_powerset c D hs

/-- Finite form of full column rank under an explicit interval hypothesis. -/
theorem divisor_recovery_finite {K D : ℕ} {X Y t : ℝ}
    (hx : 0 < X) (hY : 2 ≤ Y) (ht : 1 < t) (htk : t ^ K ≤ 2)
    (hdx : (D : ℝ) ≤ X) (hdy : (D : ℝ) * Y ≤ X) (hdK : (D : ℝ) < Y ^ K)
    (hs : primeSupply K Y t) (c : ℕ → ℝ)
    (hz : ∀ n ∈ oddFree X, divisorSum c D n = 0) :
    ∀ d : ℕ, 1 ≤ d → d ≤ D → Odd d → Squarefree d → c d = 0 := by
  let a (S : Finset ℕ) := if (∏ p ∈ S, p) ≤ D then c (∏ p ∈ S, p) else 0
  have haul : ∀ S, oddPrimeSet S → a S = 0 := by
    apply set_recovery hx hY ht htk hdx hdy hdK hs
    · intro S h
      have he : D < ∏ p ∈ S, p := by
        apply Nat.cast_lt (α := ℝ) |>.mp
        push_cast
        exact h
      exact ite_eq_right he.not_ge
    · intro S h ho hlo
      have hp : ∀ p ∈ S, p.Prime := fun p hp => (h p hp).1
      apply (divisorSum_powerset c D hp).trans
      exact hz _ ((mem_oddFree hx).mpr ⟨by push_cast; exact ho,by push_cast; exact hlo,
        odd_prod_of_odd S (fun p hp => (h p hp).2),prime_set_squarefree hp⟩)
  intro d _ hd ho hs
  have he := haul d.primeFactors (fun _ hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩)
  simpa only [a,Nat.prod_primeFactors_of_squarefree hs,ite_eq_left hd] using he

/-- Full column rank for every fixed exponent below one. -/
theorem divisor_recovery {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, (D : ℝ) ≤ X ^ γ → ∀ c : ℕ → ℝ,
      (∀ n ∈ oddFree X, divisorSum c D n = 0) →
        ∀ d : ℕ, 1 ≤ d → d ≤ D → Odd d → Squarefree d → c d = 0 := by
  obtain ⟨K,_,t,ht,htk,hs⟩ := supply_at_power hg hg'
  filter_upwards [hs,eventually_gt_atTop (1 : ℝ)] with X hs hx
  obtain ⟨Y,hY,hm,hb,hs⟩ := hs
  intro D hd
  have h₁ : (D : ℝ) ≤ X := hd.trans (Real.rpow_le_self_of_one_le hx.le hg'.le)
  have h₂ : (D : ℝ) * Y ≤ X := (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ Y)).trans hb
  exact divisor_recovery_finite (zero_lt_one.trans hx) hY ht htk h₁ h₂ (hd.trans_lt hm) hs

end
end Goldbach
