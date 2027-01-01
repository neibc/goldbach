module

public import Goldbach.Strata
public import Goldbach.Ramsey
public import Goldbach.Completion

/-!
# A divisor sum cannot approximate a sparse Boolean prime cover

This file proves the indicator theorem of *The cost of bounded divisor
sums that equal one on primes*. It allows arbitrary real coefficients
depending on the interval, with no size bound. The only fixed quantity
is the exponent α in (0, 1/2). The obstruction already occurs on
products of two distinct odd primes.
-/

@[expose] public section

open Finset Filter Real
open scoped Classical
namespace Goldbach
noncomputable section

theorem window_persistence {α : ℝ} (ha : 0 < α) (hb : α < 1/2) :
    ∃ ρ : ℝ, 0 < ρ ∧ WindowBound α ρ := by
  obtain ⟨δ, hδ, hmass⟩ := prime_band_mass ha hb
  refine ⟨δ/4, by positivity, ?_⟩
  intro l hp
  have hp' := hp.two_le
  have hl : 0 < l := by omega
  obtain ⟨η,hη,hr⟩ := weighted_ramsey l (show 0 < δ / 2 by positivity)
  refine ⟨(1 / (2 : ℝ)^l) * η, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), primeWindow_large ha hη l hl, hmass l hl]
    with X hx hwin hm
  intro D c hD hbase herr
  apply weight_of_few_drops _ _ _ hm
  by_contra! hmany
  let Z := drops (primeWindow X α l) c D
  have hs : Z ⊆ primeWindow X α l := filter_subset _ _
  have hz := block_sub hwin.1 hs
  have hh := (badCubes_mass hx hl hz D c).trans_lt herr
  have hbad := lt_of_mul_lt_mul_left hh (by positivity)
  obtain ⟨S, hS, hcard, hgood, hcol⟩ :=
    hr Z (fun p => (1 : ℝ) / p) (badCubes l D c Z) (productColor c D)
      (fun p hu => ⟨by positivity, hwin.2 p (hs hu)⟩) hmany
      (fun _ h => ⟨(mem_badCubes.mp h).1, (mem_badCubes.mp h).2.1⟩) hbad
  obtain ⟨U,hU,hu⟩ := homogeneous_drop hx hp hz hD hbase
    (fun _ h => (mem_filter.mp h).2) hS hcard hcol
  exact hgood U hU hu

/-- For every proposed bound M on the normalized semiprime mass there
is a uniform positive obstruction, even when D, c and F vary with X. -/
theorem indicator_obstruction {α : ℝ} (ha : 0 < α) (hb : α < 1/2) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (c F : ℕ → ℝ),
      (D : ℝ) ≤ X ^ α → IsPrimeCover X F →
      approxError X c D F < ε → M ≤ semiMass X F := by
  obtain ⟨κ,hκ,hcomp⟩ := completion_bounds
  obtain ⟨ρ,hρ,hwindow⟩ := window_persistence ha hb
  obtain ⟨n,hn⟩ := exists_nat_gt ((M + 1) / (κ * ρ))
  have hn' : M + 1 < κ * (n * ρ) := by
    convert (div_lt_iff₀ (by positivity : 0 < κ * ρ)).mp hn using 1
    ring
  obtain ⟨ε,hε,hs⟩ := accumulate_windows ha hb hwindow n (show (0 : ℝ) < 1/2 by norm_num)
  refine ⟨min 1 (min (κ / 2) (κ * ε)), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hcomp, hs] with X hx hc hs'
  intro D c F hd hf he
  have hd' : (D : ℝ) ≤ √X := by
    rw [sqrt_eq_rpow]
    exact hd.trans (rpow_le_rpow_of_exponent_le hx.le hb.le)
  obtain ⟨herr, hone, hmass⟩ := hc D c F hd' hf
  obtain ⟨he1,he'⟩ := lt_min_iff.mp he
  obtain ⟨he2,he3⟩ := lt_min_iff.mp he'
  have hbase : 1/2 ≤ divisorSum c D 1 := by
    have hh : |divisorSum c D 1 - 1| < 1/2 :=
      lt_of_mul_lt_mul_left (by linarith only [hone, he2]) hκ.le
    linarith [(abs_lt.mp hh).1]
  have hsmall : smallError X c D < ε :=
    lt_of_mul_lt_mul_left (herr.trans_lt he3) hκ.le
  have hsub : under X (1/2) ⊆ (smallFree X).filter Nat.Prime := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have hsum : (n : ℝ) * ρ ≤ ∑ p ∈ (smallFree X).filter Nat.Prime, pWeight c D p :=
    (hs' D c hd hbase hsmall).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pWeight_nonneg _ _ _)
  have hlt := (hn'.trans_le (mul_le_mul_of_nonneg_left hsum hκ.le)).trans_le hmass
  linarith only [hlt, he1]


/-- Arbitrary diverging sequences or filters are allowed. -/
theorem indicator_divergence {α : ℝ} (ha : 0 < α) (hb : α < 1/2)
    {ι : Type*} {f : Filter ι} {X : ι → ℝ} {D : ι → ℕ} {c F : ι → ℕ → ℝ}
    (ht : Tendsto X f atTop)
    (hd : ∀ᶠ i in f, (D i : ℝ) ≤ X i ^ α)
    (hf : ∀ᶠ i in f, IsPrimeCover (X i) (F i))
    (he : Tendsto (fun i => approxError (X i) (c i) (D i) (F i)) f (nhds 0)) :
    Tendsto (fun i => semiMass (X i) (F i)) f atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  obtain ⟨ε,hε,h⟩ := indicator_obstruction ha hb M
  filter_upwards [ht.eventually h, hd, hf, he.eventually (gt_mem_nhds hε)]
    with i hi hiD hiF hiE
  exact hi (D i) (c i) (F i) hiD hiF hiE

/-- Theorem 2 with the real parameter and the floor cutoff of the paper. -/
theorem indicator_theorem {α : ℝ} (ha : 0 < α) (hb : α < 1/2) (c F : ℝ → ℕ → ℝ)
    (hf : ∀ᶠ X : ℝ in atTop, IsPrimeCover X (F X))
    (he : Tendsto (fun X : ℝ => approxError X (c X) ⌊X ^ α⌋₊ (F X)) atTop (nhds 0)) :
    Tendsto (fun X : ℝ => semiMass X (F X)) atTop atTop := by
  refine indicator_divergence ha hb tendsto_id ?_ hf he
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
  exact Nat.floor_le (rpow_nonneg hx.le α)

/-- Prime-containing sets with at most C X / log X elements have a
uniform positive L¹ distance, on the scale X / log X, from the entire
space of short divisor sums. No choice of a minimizing vector is needed. -/
theorem sparse_cover_gap {α : ℝ} (ha : 0 < α) (hb : α < 1/2) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ U : Finset ℕ,
      (∀ p ∈ oddFree X, p.Prime → p ∈ U) → (U.card : ℝ) ≤ C * X / log X →
      ∀ (D : ℕ) (c : ℕ → ℝ), (D : ℝ) ≤ X ^ α →
        ε ≤ approxError X c D (fun n => if n ∈ U then 1 else 0) := by
  obtain ⟨ε,hε,h⟩ := indicator_obstruction ha hb (C+1)
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), h] with X hx hX
  intro U hu hcard D c hD
  let F := fun n => if n ∈ U then (1 : ℝ) else 0
  have hf : IsPrimeCover X F := by
    constructor
    · intro n _
      dsimp [F]
      split <;> simp
    · intro p hp hpr
      exact ite_eq_left (hu p hp hpr)
  have hx' : 0 < X := by linarith
  have hl := log_pos hx
  have hmass : semiMass X F ≤ C := by
    unfold semiMass
    calc
      _ = log X / X * ((semiFree X).filter (· ∈ U)).card := by
        simp only [F, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ log X / X * (U.card : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
        exact fun n hn => (mem_filter.mp hn).2
      _ ≤ log X / X * (C * X / log X) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = C := by field_simp
  by_contra! hfail
  have hlarge := hX D c F hD hf hfail
  linarith

end
end Goldbach
