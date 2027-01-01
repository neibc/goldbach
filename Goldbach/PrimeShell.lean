module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Extending a deletion identity from a multiplicative shell

The hypothesis supplies a prime in every multiplicative interval above
a threshold. A list of excluded primes ensures distinctness when a
coordinate is replaced and the dimension decreases.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

/-- Sum over the possible deletions of one element. -/
def deletionSum (b : Finset ℕ → ℝ) (U : Finset ℕ) : ℝ :=
  ∑ p ∈ U, b (U.erase p)

/-- Every coordinate is a prime strictly above the threshold. -/
def bigPrimes (Y : ℝ) (U : Finset ℕ) : Prop :=
  ∀ p ∈ U, p.Prime ∧ Y < (p : ℝ)

/-- A prime in each multiplicative interval, avoiding the prescribed finite set. -/
def primeSupply (K : ℕ) (Y t : ℝ) : Prop :=
  ∀ x : ℝ, Y ≤ x → ∀ E : Finset ℕ, E.card ≤ 3 * K →
    ∃ p : ℕ, p.Prime ∧ p ∉ E ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ t * x

theorem bigPrimes_insert {Y : ℝ} {U : Finset ℕ} {x : ℕ} (h : bigPrimes Y U)
    (hxp : x.Prime) (hxY : Y < (x : ℝ)) : bigPrimes Y (insert x U) := by
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · exact ⟨hxp, hxY⟩
  · exact h p hp

theorem bigPrimes_prod_pos {Y : ℝ} {U : Finset ℕ} (h : bigPrimes Y U) :
    0 < ∏ p ∈ U, (p : ℝ) := by
  refine prod_pos fun p hp => ?_
  exact_mod_cast (h p hp).1.pos

/-- Inserting a fixed coordinate splits the deletion sum into two parts. -/
theorem deletionSum_insert (b : Finset ℕ → ℝ) {V : Finset ℕ} {x : ℕ} (hx : x ∉ V) :
    deletionSum b (insert x V) = b V + ∑ p ∈ V, b (insert x (V.erase p)) := by
  rw [deletionSum, sum_insert hx, erase_insert hx]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [erase_insert_of_ne (show x ≠ p by rintro rfl; contradiction)]

/-- The difference after a coordinate replacement is a deletion sum in one
fewer variable. No symmetry of the coefficients is needed. -/
theorem deletionSum_difference (b : Finset ℕ → ℝ) {V : Finset ℕ} {x y : ℕ}
    (hx : x ∉ V) (hy : y ∉ V) :
    deletionSum (fun S => b (insert x S) - b (insert y S)) V =
      deletionSum b (insert x V) - deletionSum b (insert y V) := by
  rw [deletionSum_insert b hx, deletionSum_insert b hy, add_sub_add_left_eq_sub,
    deletionSum, sum_sub_distrib]

/-- Products of sets of natural numbers are discrete, so a nonempty
collection with a common real upper bound admits a largest product. -/
theorem maximal_nat_product {P : Finset ℕ → Prop} {A : ℝ}
    (h : ∃ V, P V) (hA : ∀ V, P V → (∏ p ∈ V, (p : ℝ)) ≤ A) :
    ∃ U, P U ∧ ∀ V, P V → (∏ p ∈ V, (p : ℝ)) ≤ ∏ p ∈ U, (p : ℝ) := by
  classical
  let Q (k : ℕ) := ∃ U : Finset ℕ, P U ∧ (∏ p ∈ U, p) = k
  have hbound (V : Finset ℕ) (hv : P V) : (∏ p ∈ V, p) ≤ ⌊A⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_prod]
    exact hA V hv
  obtain ⟨V, hv⟩ := h
  obtain ⟨U, hu, hmax⟩ :=
    Nat.findGreatest_spec (hbound V hv) (show Q (∏ p ∈ V, p) from ⟨V, hv, rfl⟩)
  refine ⟨U, hu, fun W hw => ?_⟩
  have hle : (∏ p ∈ W, p) ≤ ∏ p ∈ U, p := by
    rw [hmax]
    exact le_of_not_gt fun hgt => Nat.findGreatest_is_greatest hgt (hbound W hw) ⟨W, hw, rfl⟩
  rw [← Nat.cast_prod, ← Nat.cast_prod]
  exact_mod_cast hle

/-- A deletion identity on a multiplicative shell propagates to every smaller
product. The excluded set grows by at most two at each dimension reduction. -/
theorem shell_extension {K l : ℕ} {Y t X r : ℝ} (hY : 1 < Y) (ht : 1 < t)
    (hx : 0 < X) (hr : 1 ≤ r) (hl : l ≤ K) (hs : primeSupply K Y t)
    (E : Finset ℕ) (he : E.card + 2 * l ≤ 2 * K) (b : Finset ℕ → ℝ)
    (ha : ∀ U : Finset ℕ, U.card = l → bigPrimes Y U → Disjoint U E →
      X < r * (∏ p ∈ U, (p : ℝ)) → r * (∏ p ∈ U, (p : ℝ)) ≤ X * t ^ l →
      deletionSum b U = 0) :
    ∀ U : Finset ℕ, U.card = l → bigPrimes Y U → Disjoint U E →
      r * (∏ p ∈ U, (p : ℝ)) ≤ X * t ^ l → deletionSum b U = 0 := by
  induction l generalizing r E b with
  | zero =>
    intro U hU _ _ _
    simp [card_eq_zero.mp hU, deletionSum]
  | succ l ih =>
    have hr₀ : 0 < r := zero_lt_one.trans_le hr
    let P (U : Finset ℕ) := U.card = l + 1 ∧ bigPrimes Y U ∧ Disjoint U E ∧
      r * (∏ p ∈ U, (p : ℝ)) ≤ X * t ^ (l + 1) ∧ deletionSum b U ≠ 0
    have hbound : ∀ V, P V → (∏ p ∈ V, (p : ℝ)) ≤ X * t ^ (l + 1) := by
      rintro V ⟨_, hp, _, hle, _⟩
      exact (le_mul_of_one_le_left (bigPrimes_prod_pos hp).le hr).trans hle
    intro W hW hpW hdW hleW
    by_contra hw
    obtain ⟨U, ⟨hU, hpU, hdU, hleU, hne⟩, hmax⟩ :=
      maximal_nat_product (P := P) ⟨W, hW, hpW, hdW, hleW, hw⟩ hbound
    have hsU : r * (∏ p ∈ U, (p : ℝ)) ≤ X :=
      le_of_not_gt fun h => hne (ha U hU hpU hdU h hleU)
    obtain ⟨x, hxu⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨hxp, hxY⟩ := hpU x hxu
    have hsize : (E ∪ U).card ≤ 3 * K :=
      (card_union_le E U).trans (by omega)
    obtain ⟨y, hyp, hyn, hxy, hyt⟩ := hs x hxY.le (E ∪ U) hsize
    have hxe : x ∉ E := disjoint_left.mp hdU hxu
    have hye : y ∉ E := fun hy => hyn (mem_union.mpr (Or.inl hy))
    have hyu : y ∉ U := fun hy => hyn (mem_union.mpr (Or.inr hy))
    let V := U.erase x
    have hxv : x ∉ V := notMem_erase x U
    have hyv : y ∉ V := notMem_subset (erase_subset x U) hyu
    have hV : V.card = l := by
      unfold V
      rw [card_erase_of_mem hxu, hU, Nat.add_sub_cancel]
    have hpV : bigPrimes Y V := fun p hp => hpU p (erase_subset _ _ hp)
    have hdV : Disjoint V E := Disjoint.mono_left (erase_subset _ _) hdU
    have hxU : insert x V = U := insert_erase hxu
    have hpY : Y < (y : ℝ) := hxY.trans hxy
    have hprod : (x : ℝ) * (∏ p ∈ V, (p : ℝ)) = ∏ p ∈ U, (p : ℝ) := by
      rw [← prod_insert hxv, hxU]
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have hxpow : X ≤ X * t ^ l := le_mul_of_one_le_right hx.le (one_le_pow₀ ht.le)
    have hupper (S : Finset ℕ) (hS : bigPrimes Y S) (hyS : y ∉ S)
        (hxr : r * x * (∏ p ∈ S, (p : ℝ)) ≤ X * t ^ l) :
        r * (∏ p ∈ insert y S, (p : ℝ)) ≤ X * t ^ (l + 1) := by
      rw [prod_insert hyS, ← mul_assoc]
      calc
        _ ≤ r * (t * x) * (∏ p ∈ S, (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyt hr₀.le)
            (bigPrimes_prod_pos hS).le
        _ = t * (r * x * (∏ p ∈ S, (p : ℝ))) := by
          rw [mul_left_comm r t, mul_assoc t]
        _ ≤ t * (X * t ^ l) := mul_le_mul_of_nonneg_left hxr ht₀.le
        _ = _ := by rw [pow_succ, ← mul_assoc X, mul_comm t]
    have hvr : r * x * (∏ p ∈ V, (p : ℝ)) ≤ X * t ^ l := by
      rw [mul_assoc, hprod]
      exact hsU.trans hxpow
    -- Moving x to y strictly increases the product, so this larger sum vanishes.
    have hym : deletionSum b (insert y V) = 0 := by
      by_contra hne'
      have hle := hmax (insert y V)
        ⟨by rw [card_insert_of_notMem hyv, hV], bigPrimes_insert hpV hyp hpY,
          disjoint_insert_left.mpr ⟨hye, hdV⟩, hupper V hpV hyv hvr, hne'⟩
      rw [prod_insert hyv, ← hprod] at hle
      exact (mul_lt_mul_of_pos_right hxy (bigPrimes_prod_pos hpV)).not_ge hle
    -- Exclude both exchanged coordinates from every smaller test set.
    let E' := insert x (insert y E)
    have he' : E'.card + 2 * l ≤ 2 * K := by
      have hc : E'.card ≤ E.card + 1 + 1 :=
        (card_insert_le x _).trans (Nat.add_le_add_right (card_insert_le y E) 1)
      omega
    have hdV' : Disjoint V E' :=
      disjoint_insert_right.mpr ⟨hxv, disjoint_insert_right.mpr ⟨hyv, hdV⟩⟩
    let b' := fun S => b (insert x S) - b (insert y S)
    have hbr : 1 ≤ r * (x : ℝ) := one_le_mul_of_one_le_of_one_le hr (hY.trans hxY).le
    have hdiff : deletionSum b' V = 0 := by
      refine ih hbr (by omega) E' he' b' ?_ V hV hpV hdV' hvr
      intro S hS hpS hdS hlow hhigh
      obtain ⟨hxS, hdS'⟩ := disjoint_insert_right.mp hdS
      obtain ⟨hyS, hdSE⟩ := disjoint_insert_right.mp hdS'
      have hhx : deletionSum b (insert x S) = 0 := by
        refine ha _ (by rw [card_insert_of_notMem hxS, hS]) (bigPrimes_insert hpS hxp hxY)
          (disjoint_insert_left.mpr ⟨hxe, hdSE⟩) ?_ ?_
        · rw [prod_insert hxS, ← mul_assoc]
          exact hlow
        · rw [prod_insert hxS, ← mul_assoc]
          exact hhigh.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ ht.le (Nat.le_succ l)) hx.le)
      have hhy : deletionSum b (insert y S) = 0 := by
        refine ha _ (by rw [card_insert_of_notMem hyS, hS]) (bigPrimes_insert hpS hyp hpY)
          (disjoint_insert_left.mpr ⟨hye, hdSE⟩) ?_ (hupper S hpS hyS hhigh)
        rw [prod_insert hyS, ← mul_assoc]
        exact hlow.trans (mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hxy hr₀) (bigPrimes_prod_pos hpS))
      unfold b'
      rw [deletionSum_difference b hxS hyS, hhx, hhy, sub_zero]
    unfold b' at hdiff
    rw [deletionSum_difference b hxv hyv, hxU, hym, sub_zero] at hdiff
    exact hne hdiff

end
end Goldbach
