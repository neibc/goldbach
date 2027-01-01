module

public import Goldbach.IntegerInverse

/-!
# Integer inversion at any fixed sublinear power

For each C > 1, the rows in (X, C X] admit an integer left inverse
on all odd squarefree columns of size at most X^γ for every fixed
0 < γ < 1 and all sufficiently large X.
-/

@[expose] public section

open Finset Filter Real
namespace Goldbach
noncomputable section

/-- The price of replacing each large prime by its successor is bounded
by one factor t per large prime. -/
theorem raised_product_bound {Y t : ℝ} {s : ℕ → ℕ}
    (hs : ∀ x : ℕ, x.Prime → Y < (x : ℝ) → (s x : ℝ) ≤ t*x)
    {d : ℕ} (hd : Squarefree d) :
    (raisedProduct Y s d.primeFactors : ℝ) ≤
      t ^ (d.primeFactors.filter (fun p : ℕ => Y < (p : ℝ))).card * d := by
  let S := d.primeFactors
  let f (p : ℕ) := if Y < (p : ℝ) then t else 1
  have hf : (∏ p ∈ S, f p) = t ^ (S.filter (fun p : ℕ => Y < (p : ℝ))).card := by
    rw [← prod_const, prod_filter]
  have hprod : (∏ p ∈ S, (p : ℝ)) = d := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  unfold raisedProduct
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ S, f p * (p : ℝ) := by
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
      intro p hp
      unfold f
      by_cases h : Y < (p : ℝ)
      · rw [ite_eq_left h, ite_eq_left h]
        exact hs p (Nat.prime_of_mem_primeFactors hp) h
      · simp [h]
    _ = _ := by rw [prod_mul_distrib, hf, hprod]

theorem large_factor_count {Y : ℝ} {K d : ℕ}
    (hY : 2 ≤ Y) (hd : Squarefree d) (hK : (d : ℝ) < Y^K) :
    (d.primeFactors.filter (fun p : ℕ => Y < (p : ℝ))).card < K := by
  let P := d.primeFactors.filter fun p : ℕ => Y < (p : ℝ)
  have hp : P ⊆ d.primeFactors := filter_subset _ _
  by_contra! h
  have hle : Y ^ K ≤ ∏ p ∈ P, (p : ℝ) := by
    refine (pow_le_pow_right₀ (show 1 ≤ Y by linarith) h).trans ?_
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by linarith) (fun _ h => (mem_filter.mp h).2.le)
  have hnat : (∏ p ∈ P, p) ≤ d := by
    apply le_trans (prod_le_prod_of_subset_of_one_le (f := id) hp
      (fun i hi _ => (Nat.prime_of_mem_primeFactors hi).pos))
    exact (Nat.prod_primeFactors_of_squarefree hd).le
  rw [← Nat.cast_prod] at hle
  exact (not_le.mpr hK) (hle.trans (Nat.cast_le.mpr hnat))


/-- A single prime in each short interval suffices. Even the final prime
may equal a prime already used in another step. -/
theorem integer_inverse_of_ratio {X C Y t : ℝ} {D K : ℕ}
    (hY : 2 ≤ Y) (hdx : (D : ℝ) ≤ X) (hdy : (D : ℝ)*Y ≤ X)
    (ht : 1 < t) (htk : t ^ K ≤ C) (hk : (D : ℝ) < Y ^ K)
    (hp : ∀ z : ℝ, Y ≤ z → ∃ q : ℕ, q.Prime ∧ z < (q : ℝ) ∧ (q : ℝ) ≤ t*z) :
    IntegerInverse X (C*X) D := by
  have hex (x : ℕ) : ∃ q : ℕ, Y < (x : ℝ) →
      q.Prime ∧ x < q ∧ (q : ℝ) ≤ t*x := by
    by_cases h : Y < (x : ℝ)
    · obtain ⟨q,hq,hlo,hhi⟩ := hp x h.le
      exact ⟨q,fun _ => ⟨hq,by exact_mod_cast hlo,hhi⟩⟩
    · exact ⟨0,fun hi => (h hi).elim⟩
  choose s hs using hex
  have hs' (x : ℕ) (_ : x.Prime) (h : Y < (x : ℝ)) :
      (s x).Prime ∧ x < s x := ⟨(hs x h).1,(hs x h).2.1⟩
  apply integer_inverse_of_gaps hY hdx hs'
  intro d hd hdD _ hf
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hds : (d : ℝ) ≤ D := Nat.cast_le.mpr hdD
  have ht' : 0 ≤ t := zero_le_one.trans ht.le
  have hYd : Y ≤ X/d := by
    rw [le_div_iff₀' hd']
    exact (mul_le_mul_of_nonneg_right hds (by linarith : 0 ≤ Y)).trans hdy
  obtain ⟨q,hq,lo,hi⟩ := hp _ hYd
  refine ⟨q,hq,hYd.trans_lt lo,(div_lt_iff₀' hd').mp lo,?_⟩
  let i := (d.primeFactors.filter (fun p : ℕ => Y < (p : ℝ))).card
  have hiK : i + 1 ≤ K := large_factor_count hY hf (hds.trans_lt hk)
  have hr : (raisedProduct Y s d.primeFactors : ℝ) ≤ t^i*d :=
    raised_product_bound (fun x _ hx => (hs x hx).2.2) hf
  have hx : 0 ≤ X := (hd'.le.trans hds).trans hdx
  calc
    _ ≤ (t^i*d) * (t*(X/d)) :=
      mul_le_mul hr hi (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg ht' _) hd'.le)
    _ = t^(i+1)*X := by rw [pow_succ]; field_simp
    _ ≤ C*X := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ ht.le hiK).trans htk) hx


/-- Unconditional result over the integers for all fixed ratios C > 1. -/
theorem integer_inverse_at_power {γ C : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hC : 1 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, (D : ℝ) ≤ X ^ γ → IntegerInverse X (C*X) D := by
  obtain ⟨K,_,t,ht,htk,h⟩ := supply_at_power_ratio hC hg hg'
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with X hx hx'
  obtain ⟨Y,hY,hK,hdy,hp⟩ := hx
  intro D hd
  have h₁ := hd.trans (Real.rpow_le_self_of_one_le hx'.le hg'.le)
  have h₂ := (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ Y)).trans hdy
  apply integer_inverse_of_ratio hY h₁ h₂ ht htk (hd.trans_lt hK)
  intro z hz
  obtain ⟨q,hq,_,lo,hi⟩ := hp z hz ∅ (by simp)
  exact ⟨q,hq,lo,hi⟩

end
end Goldbach
