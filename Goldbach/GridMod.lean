module

public import Goldbach.PrimeGrid
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Prime steps for polynomials with values in a fixed finite alphabet

Rational linear functionals preserve the integral identities from finite
differences. Clearing their denominators on the alphabet lets us reduce those
identities modulo a prime. A fixed finite list of candidate differences can
then be tested for equality to zero using all sufficiently large primes.
-/

@[expose] public section

open Finset Polynomial
open scoped Classical
namespace Goldbach
noncomputable section

/-- Clear denominators on the alphabet while sending the chosen nonzero
real number to a strictly positive integer. -/
theorem grid_projection (A : Finset ℝ) {u : ℝ} (hu : u ≠ 0) :
    ∃ (D : ℕ) (φ : ℝ →ₗ[ℚ] ℚ) (z : ℝ → ℤ),
      0 < D ∧ φ u = (D : ℚ) ∧ ∀ x ∈ A, φ x = (z x : ℚ) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hu
  let D := ∏ x ∈ A, (f x).den
  refine ⟨D, (D : ℚ) • f, fun x => (D / (f x).den : ℕ) * (f x).num,
    prod_pos (fun x _ => (f x).den_pos), ?_, ?_⟩
  · simp [hf]
  · intro x hx
    have hd : (f x).den ∣ D := dvd_prod_of_mem (fun y => (f y).den) hx
    change (D : ℚ) * f x = _
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← mul_assoc,
      ← Nat.cast_mul, Nat.div_mul_cancel hd]

/-- For every sufficiently large modulus, the simultaneous tests on the
integer projections detect zero on the finite set of candidate values. -/
theorem grid_projection_test (A T : Finset ℝ) :
    ∃ B : ℕ, ∀ p : ℕ, B ≤ p → ∀ u ∈ T,
      (∀ (φ : ℝ →ₗ[ℚ] ℚ) (z : ℝ → ℤ), (∀ x ∈ A, φ x = (z x : ℚ)) →
        ∃ v : ℤ, φ u = (v : ℚ) ∧ (v : ZMod p) = 0) → u = 0 := by
  let test (u : ℝ) (p : ℕ) := ∀ (φ : ℝ →ₗ[ℚ] ℚ) (z : ℝ → ℤ),
      (∀ x ∈ A, φ x = (z x : ℚ)) → ∃ v : ℤ, φ u = (v : ℚ) ∧ (v : ZMod p) = 0
  have single (u : ℝ) : ∃ b : ℕ, ∀ p ≥ b, test u p → u = 0 := by
    by_cases hu : u = 0
    · exact ⟨0, fun _ _ _ => hu⟩
    obtain ⟨D, φ, z, hD, hφ, hz⟩ := grid_projection A hu
    refine ⟨D + 1, ?_⟩
    intro p hp ht
    obtain ⟨v, hv, hm⟩ := ht φ z hz
    have hvD : v = (D : ℤ) := by exact_mod_cast hv.symm.trans hφ
    rw [hvD, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at hm
    exact (Nat.not_le_of_lt hp (Nat.le_of_dvd hD hm)).elim
  choose b hb using single
  exact ⟨T.sup b, fun p hp u hu => hb u p ((le_sup (f := b) hu).trans hp)⟩

/-- A projected polynomial sequence keeps the vanishing difference on
each interval where the projection takes integral values. -/
theorem grid_projected_diff {n i : ℕ} {H : ℝ[X]} (hd : H.natDegree < n)
    (φ : ℝ →ₗ[ℚ] ℚ) (z : ℝ → ℤ)
    (hz : ∀ k ≤ n, φ (H.eval ((i+k : ℕ) : ℝ)) = (z (H.eval ((i+k : ℕ) : ℝ)) : ℚ)) :
    (fwdDiff (1 : ℕ))^[n] (fun j : ℕ => z (H.eval (j : ℝ))) i = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd) (i : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at h ⊢
  have hφ := congrArg φ h
  rw [map_sum, Pi.zero_apply, map_zero] at hφ
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, Int.cast_zero]
  refine Eq.trans (sum_congr rfl ?_) hφ
  intro k hk
  rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
  simp only [nsmul_eq_mul, mul_one, Nat.cast_id, Int.cast_id]
  rw [← hz k (Nat.le_of_lt_succ (mem_range.mp hk)), Nat.cast_add]

/-- The p-th unit difference reduces to a single p-step difference. -/
theorem grid_diff_mod {p : ℕ} (hp : p.Prime) (f : ℕ → ℤ) (i : ℕ) :
    (((fwdDiff (1 : ℕ))^[p] f i : ℤ) : ZMod p) = (f (i+p) : ZMod p) - f i := by
  have hsign : (-1 : ZMod p) ^ p = -1 := by
    by_cases h : p = 2
    · subst p
      decide
    · exact (hp.odd_of_ne_two h).neg_one_pow
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [Int.cast_sum, nsmul_eq_mul, Nat.cast_id, mul_one, zsmul_eq_mul,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [sum_range_succ, sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp only [Nat.sub_zero, hsign, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.add_zero, neg_one_mul, Nat.sub_self, pow_zero, Nat.choose_self, one_mul]
    exact neg_add_eq_sub _ _
  · intro k hk hk0
    rw [(ZMod.natCast_eq_zero_iff _ p).mpr (hp.dvd_choose_self hk0 (mem_range.mp hk)),
      mul_zero, zero_mul]

/-- For a sufficiently large prime relative to a fixed alphabet, a
polynomial of degree below p agrees at the endpoints of a p-step.
Below degree 2p the two successive p-steps have equal differences. -/
theorem grid_mod_period (A : Finset ℝ) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → ∀ (H : ℝ[X]) (i : ℕ),
      (H.natDegree < p → (∀ j : ℕ, j ≤ p → H.eval ((i+j : ℕ) : ℝ) ∈ A) →
        H.eval ((i+p : ℕ) : ℝ) = H.eval (i : ℝ)) ∧
      (H.natDegree < 2*p → (∀ j : ℕ, j ≤ 2*p → H.eval ((i+j : ℕ) : ℝ) ∈ A) →
        2 * H.eval ((i+p : ℕ) : ℝ) = H.eval (i : ℝ) + H.eval ((i+2*p : ℕ) : ℝ)) := by
  let T₁ := A.biUnion fun a => A.image fun b => b - a
  let T₂ := A.biUnion fun a => A.biUnion fun b => A.image fun c => (c - b) - (b - a)
  obtain ⟨B, hB⟩ := grid_projection_test A (T₁ ∪ T₂)
  refine ⟨B, ?_⟩
  intro p hp hBp H i
  let f (j : ℕ) := H.eval (j : ℝ)
  constructor
  · intro hd hA
    have hi : f i ∈ A := hA 0 (Nat.zero_le p)
    have hj : f (i+p) ∈ A := hA p le_rfl
    apply sub_eq_zero.mp
    apply hB p hBp _ (mem_union_left _ (mem_biUnion.mpr
      ⟨f i, hi, mem_image.mpr ⟨f (i+p), hj, rfl⟩⟩))
    intro φ z hz
    refine ⟨z (f (i+p)) - z (f i), ?_, ?_⟩
    · rw [map_sub, hz _ hj, hz _ hi, Int.cast_sub]
    · have hd' := grid_projected_diff (i := i) hd φ z (fun k hk => hz _ (hA k hk))
      rw [Int.cast_sub, ← grid_diff_mod hp (fun j => z (f j)), hd', Int.cast_zero]
  · intro hd hA
    have hi : f i ∈ A := hA 0 (Nat.zero_le _)
    have hj : f (i+p) ∈ A := hA p (by omega)
    have hk : f (i+2*p) ∈ A := hA _ le_rfl
    have hm : (f (i+2*p) - f (i+p)) - (f (i+p) - f i) ∈ T₂ :=
      mem_biUnion.mpr ⟨f i, hi, mem_biUnion.mpr
        ⟨f (i+p), hj, mem_image.mpr ⟨f (i+2*p), hk, rfl⟩⟩⟩
    suffices h : (f (i+2*p) - f (i+p)) - (f (i+p) - f i) = 0 by
      unfold f at h
      linarith only [h]
    apply hB p hBp _ (mem_union_right _ hm)
    intro φ z hz
    refine ⟨(z (f (i+2*p)) - z (f (i+p))) - (z (f (i+p)) - z (f i)), ?_, ?_⟩
    · simp only [map_sub, hz _ hk, hz _ hj, hz _ hi, Int.cast_sub]
    · have hd' := grid_projected_diff (i := i) hd φ z (fun k h => hz _ (hA k h))
      rw [two_mul, Function.iterate_add_apply] at hd'
      have hmod := congrArg (fun t : ℤ => (t : ZMod p)) hd'
      simp only [grid_diff_mod hp, Int.cast_zero, Nat.add_assoc] at hmod
      simpa only [Int.cast_sub, two_mul, f] using hmod

end
end Goldbach
