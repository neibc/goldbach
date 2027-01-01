module

public import Goldbach.IndicatorData
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp

/-!
# Passing from a prime band to a Boolean cube

Only products up to the square root of X are used. A prime larger than
that square root can later be adjoined in a unique way.
-/

@[expose] public section

open Finset Real
open scoped Classical
namespace Goldbach
noncomputable section

def smallError (X : ℝ) (c : ℕ → ℝ) (D : ℕ) : ℝ :=
  ∑ m ∈ smallFree X, bitDist (divisorSum c D m) / m

def primeBlock (X α : ℝ) (l : ℕ) (Z : Finset ℕ) : Prop :=
  ∀ p ∈ Z, p.Prime ∧ Odd p ∧ X ^ (α / (l : ℝ)) < (p : ℝ) ∧
    (p : ℝ) ≤ X ^ ((1/2 : ℝ) / (l : ℝ))

theorem block_sub {X α : ℝ} {l : ℕ} {Z U : Finset ℕ}
    (hz : primeBlock X α l Z) (hu : U ⊆ Z) : primeBlock X α l U :=
  fun p hp => hz p (hu hp)

theorem odd_prod_of_odd (U : Finset ℕ) (hu : ∀ p ∈ U, Odd p) : Odd (∏ p ∈ U, p) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (hu a (mem_insert_self a s)).mul (ih fun p hp => hu p (mem_insert_of_mem hp))

theorem block_prod_small {X α : ℝ} {l : ℕ} {U : Finset ℕ}
    (hx : 1 < X) (hl : 0 < l) (hz : primeBlock X α l U) (hu : U.card ≤ l) :
    ∏ p ∈ U, p ∈ smallFree X := by
  have hX : 0 < X := by linarith
  have hpr : ∀ p ∈ U, p.Prime := fun p hp => (hz p hp).1
  have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ U, p)
  rw [Nat.primeFactors_prod hpr] at hsq
  refine mem_smallFree.mpr ⟨Nat.one_le_iff_ne_zero.mpr hsq.ne_zero, ?_,
    odd_prod_of_odd U (fun p hp => (hz p hp).2.1), hsq⟩
  rw [Nat.cast_prod, Real.sqrt_eq_rpow]
  calc
    _ ≤ ∏ _p ∈ U, X ^ ((1/2 : ℝ) / (l : ℝ)) :=
      prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hp => (hz p hp).2.2.2)
    _ = X ^ ((1 / 2 : ℝ) / (l : ℝ) * U.card) := by
      rw [prod_const, Real.rpow_mul_natCast hX.le]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hx.le
      calc
        _ ≤ (1 / 2 : ℝ) / (l : ℝ) * l :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by positivity)
        _ = _ := div_mul_cancel₀ _ (by positivity)

theorem block_prod_large {X α : ℝ} {l : ℕ} {U : Finset ℕ} {D : ℕ}
    (hx : 1 < X) (hl : 0 < l) (hz : primeBlock X α l U)
    (hu : U.card = l) (hd : (D : ℝ) ≤ X ^ α) :
    D < ∏ p ∈ U, p := by
  have hX : 0 < X := by linarith
  have hh : U.Nonempty := card_pos.mp (hu ▸ hl)
  have hh' : (D : ℝ) < ↑(∏ p ∈ U, p) := by
    rw [Nat.cast_prod]
    apply hd.trans_lt
    calc
      X ^ α = ∏ _p ∈ U, X ^ (α / (l : ℝ)) := by
        rw [prod_const, hu, ← Real.rpow_mul_natCast hX.le, div_mul_cancel₀ _ (by positivity)]
      _ < _ := prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity)
        (fun p hp => (hz p hp).2.2.1) hh
  exact_mod_cast hh'


/-- These are the subsets whose products do not approximate either bit. -/
def badCubes (l D : ℕ) (c : ℕ → ℝ) (Z : Finset ℕ) : Finset (Finset ℕ) :=
  Z.powerset.filter fun U => U.card ≤ l ∧
    1 / (2 : ℝ)^l ≤ bitDist (divisorSum c D (∏ p ∈ U, p))

theorem mem_badCubes {l D : ℕ} {c : ℕ → ℝ} {Z U : Finset ℕ} :
    U ∈ badCubes l D c Z ↔ U ⊆ Z ∧ U.card ≤ l ∧
      1 / (2 : ℝ)^l ≤ bitDist (divisorSum c D (∏ p ∈ U, p)) := by
  rw [badCubes, mem_filter, mem_powerset]

theorem badCubes_mass {X α : ℝ} {l : ℕ} {Z : Finset ℕ}
    (hx : 1 < X) (hl : 0 < l) (hz : primeBlock X α l Z) (D : ℕ) (c : ℕ → ℝ) :
    (1 / (2 : ℝ)^l) * (∑ U ∈ badCubes l D c Z, ∏ p ∈ U, (1 : ℝ) / p)
      ≤ smallError X c D := by
  let f := fun U : Finset ℕ => ∏ p ∈ U, p
  let B := badCubes l D c Z
  let v := fun m : ℕ => bitDist (divisorSum c D m) / m
  have hinv : ∀ U ∈ B, (f U).primeFactors = U := by
    intro U hu
    exact Nat.primeFactors_prod fun p hp => (hz p ((mem_badCubes.mp hu).1 hp)).1
  have hinj : Set.InjOn f B := by
    intro U hu V hv he
    exact (hinv U hu).symm.trans ((congrArg Nat.primeFactors he).trans (hinv V hv))
  have hs : B.image f ⊆ smallFree X := by
    intro m hm
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hm
    obtain ⟨hs,hc,_⟩ := mem_badCubes.mp hu
    exact block_prod_small hx hl (block_sub hz hs) hc
  calc
    _ ≤ ∑ U ∈ B, v (f U) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro U hu
      rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, mul_one_div]
      exact div_le_div_of_nonneg_right (mem_badCubes.mp hu).2.2 (by positivity)
    _ = ∑ m ∈ B.image f, v m := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs
      (fun m _ _ => div_nonneg (bitDist_nonneg _) (Nat.cast_nonneg _))

def rounded (x : ℝ) : Bool := decide (1/2 ≤ x)

theorem dist_rounded (x : ℝ) : |((rounded x).toNat : ℝ) - x| = bitDist x := by
  unfold rounded bitDist
  by_cases h : 1/2 ≤ x
  · have hn : |x - 1| ≤ |x| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ x)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [h, decide_true, Bool.toNat_true, Nat.cast_one, min_eq_right hn]
    exact abs_sub_comm _ _
  · have hn : |x| ≤ |x - 1| := by
      rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [h, decide_false, Bool.toNat_false, Nat.cast_zero, zero_sub, abs_neg, min_eq_left hn]


def productColor (c : ℕ → ℝ) (D : ℕ) (U : Finset ℕ) : Bool :=
  rounded (divisorSum c D (∏ p ∈ U, p))

/-- Homogeneity and a drop on all singletons force at least one bad subset. -/
theorem homogeneous_drop {X α : ℝ} {l D : ℕ} {c : ℕ → ℝ} {Z S : Finset ℕ}
    (hx : 1 < X) (hp : (l + 1).Prime) (hz : primeBlock X α l Z)
    (hd : (D : ℝ) ≤ X ^ α) (hbase : 1/2 ≤ divisorSum c D 1)
    (hdrop : ∀ p ∈ Z, divisorSum c D p < 1/2) (hs : S ⊆ Z) (hl : S.card = l)
    (hcolor : ∀ U ⊆ S, ∀ V ⊆ S, U.card = V.card → productColor c D U = productColor c D V) :
    ∃ U ⊆ S, U ∈ badCubes l D c Z := by
  let b : ℕ → ℕ := fun k =>
    if ∃ U ⊆ S, U.card = k ∧ productColor c D U = true then 1 else 0
  have hv : ∀ U ⊆ S, b U.card = (productColor c D U).toNat := by
    intro U hu
    unfold b
    split
    · rename_i he
      obtain ⟨V, hv, hc, ht⟩ := he
      rw [← hcolor V hv U hu hc, ht]
      rfl
    · rename_i he
      have hnt : productColor c D U ≠ true := fun h => he ⟨U,hu,rfl,h⟩
      cases hh : productColor c D U with
      | false => rfl
      | true => exact (hnt hh).elim
  have h₀ : b 0 = 1 := by
    simpa only [productColor, rounded, prod_empty, card_empty, hbase, decide_true, Bool.toNat_true] using hv ∅ (empty_subset S)
  have hp' := hp.two_le
  have h₁ : b 1 = 0 := by
    obtain ⟨p,hpS⟩ := card_pos.mp (show 0 < S.card by omega)
    have hh := not_le.mpr (hdrop p (hs hpS))
    simpa only [productColor, rounded, prod_singleton, card_singleton, hh, decide_false, Bool.toNat_false] using hv {p} (singleton_subset_iff.mpr hpS)
  have hc : ∀ k ≤ S.card, b k ≤ 1 := by
    intro k _
    unfold b
    split <;> omega
  have hpr : ∀ p ∈ S, p.Prime := fun p ht => (hz p (hs ht)).1
  have hk := block_prod_large hx (by omega : 0 < l) (block_sub hz hs) hl hd
  obtain ⟨U,hU,herr⟩ := no_divisor_cube_drop S hpr (by rwa [hl]) c hk hc h₀ h₁
  have hu := mem_powerset.mp hU
  rw [hl, hv U hu, productColor, dist_rounded] at herr
  exact ⟨U,hu,mem_badCubes.mpr ⟨hu.trans hs, (card_le_card hu).trans hl.le, herr⟩⟩

end
end Goldbach
