module

public import Goldbach.Strata
public import Goldbach.Ramsey

/-!
# Detecting values away from a prescribed finite set

The labels in this file lie in a fixed finite real alphabet. A small
weighted sum of local errors suffices to select a homogeneous cube of
any fixed size, with uniform control of its values.
-/

@[expose] public section

open Filter Finset Real
open scoped Classical
namespace Goldbach
noncomputable section

theorem ramsey_levels (A : Finset ℝ) (l : ℕ) :
    ∃ R : ℕ, ∀ (Z : Finset ℕ) (g : Finset ℕ → ℝ), R ≤ Z.card →
      ∃ S ⊆ Z, S.card = l ∧ ∀ U ⊆ S, ∀ V ⊆ S,
        U.card = V.card → g U ∈ A → g U = g V := by
  induction A using Finset.induction_on generalizing l with
  | empty => exact ⟨l, fun Z _ h => by
      obtain ⟨S,hs,hc⟩ := exists_subset_card_eq h
      exact ⟨S, hs, hc, fun _ _ _ _ _ h => (notMem_empty _ h).elim⟩⟩
  | @insert a A _ ih =>
    obtain ⟨m,hm⟩ := ih l
    obtain ⟨R,hR⟩ := finite_ramsey m
    refine ⟨R,?_⟩
    intro Z g hz
    obtain ⟨T,ht,hc,hmono⟩ := hR Z (fun U => decide (g U = a)) hz
    obtain ⟨S,hs,hcard,hg⟩ := hm T g hc.ge
    refine ⟨S,hs.trans ht,hcard,?_⟩
    intro U hu V hv he hin
    rcases mem_insert.mp hin with heq | ha
    · have h := hmono U (hu.trans hs) V (hv.trans hs) he
      simp only [heq, decide_true, eq_comm (a := true), decide_eq_true_eq] at h
      exact heq.trans h.symm
    · exact hg U hu V hv he ha

/-- A small residual per product, in addition to a common tolerance.
The labels may be chosen separately for every integer, including 1. -/
def LevelFit (X : ℝ) (c : ℕ → ℝ) (D : ℕ) (A : Finset ℝ) (ε : ℝ) : Prop :=
  |divisorSum c D 1 - 1| < ε ∧ ∃ g s : ℕ → ℝ, (∀ m, g m ∈ A) ∧
    (∀ m ∈ smallFree X, 0 ≤ s m ∧ |divisorSum c D m - g m| ≤ ε + s m) ∧
    (∑ m ∈ smallFree X, s m / m) < ε

theorem LevelFit_mono {X ε η : ℝ} {c : ℕ → ℝ} {D : ℕ} {A : Finset ℝ}
    (h : LevelFit X c D A ε) (he : ε ≤ η) : LevelFit X c D A η := by
  obtain ⟨hb,g,s,hg,hs,hw⟩ := h
  exact ⟨hb.trans_le he,g,s,hg,
    fun m hm => ⟨(hs m hm).1, (hs m hm).2.trans (by linarith)⟩, hw.trans_le he⟩

/-- Each squarefree product occurs in exactly one subset. -/
theorem exceptional_products {X α z : ℝ} {l : ℕ} {Z : Finset ℕ}
    (hx : 1 < X) (hl : 0 < l) (hz : primeBlock X α l Z)
    (s : ℕ → ℝ) (hs : ∀ m ∈ smallFree X, 0 ≤ s m)
    (B : Finset (Finset ℕ))
    (hb : ∀ U ∈ B, U ⊆ Z ∧ U.card ≤ l ∧ z ≤ s (∏ p ∈ U, p)) :
    z * (∑ U ∈ B, ∏ p ∈ U, (1 : ℝ) / p) ≤ ∑ m ∈ smallFree X, s m / m := by
  let f := fun U : Finset ℕ => ∏ p ∈ U, p
  let v := fun m : ℕ => s m / m
  have hinv : ∀ U ∈ B, (f U).primeFactors = U := by
    intro U hu
    exact Nat.primeFactors_prod fun p hp => (hz p ((hb U hu).1 hp)).1
  have hinj : Set.InjOn f B := by
    intro U hu V hv he
    exact (hinv U hu).symm.trans ((congrArg Nat.primeFactors he).trans (hinv V hv))
  have hsub : B.image f ⊆ smallFree X := by
    intro m hm
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hm
    obtain ⟨hU,hc,_⟩ := hb U hu
    exact block_prod_small hx hl (block_sub hz hU) hc
  calc
    _ ≤ ∑ U ∈ B, v (f U) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro U hu
      rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, mul_one_div]
      exact div_le_div_of_nonneg_right (hb U hu).2.2 (by positivity)
    _ = ∑ m ∈ B.image f, v m := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun m hm _ => div_nonneg (hs m hm) (Nat.cast_nonneg _))


/-- In a prime band of positive reciprocal mass there is a whole cube
on which the divisor sum is close to a function of cardinality alone. -/
theorem select_profile (A : Finset ℝ) {l : ℕ} (hl : 0 < l)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {X β : ℝ} {Z : Finset ℕ} {c : ℕ → ℝ} {D : ℕ},
      1 < X → primeBlock X β l Z → (∀ p ∈ Z, (1 : ℝ)/p ≤ η) →
      δ ≤ ∑ p ∈ Z, (1 : ℝ) / p → LevelFit X c D A η →
      ∃ S ⊆ Z, S.card = l ∧ ∃ b : ℕ → ℝ, (∀ k ≤ l, b k ∈ A) ∧
        ∀ U ⊆ S, |divisorSum c D (∏ p ∈ U, p) - b U.card| < τ := by
  obtain ⟨R,hR⟩ := ramsey_levels A l
  obtain ⟨z,hz,hselect⟩ := ramsey_avoid l R hδ
  let η := min z (min (τ/2) (τ/2 * z))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  intro X β Z c D hx hZ hw hmass hfit
  obtain ⟨_,g,s,hg,hs,herr⟩ := hfit
  let B := Z.powerset.filter fun U => U.card ≤ l ∧ τ/2 ≤ s (∏ p ∈ U, p)
  have hb : ∀ U ∈ B, U ⊆ Z ∧ U.card ≤ l ∧ τ/2 ≤ s (∏ p ∈ U, p) := by
    intro U hu
    exact ⟨mem_powerset.mp (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
  have he := exceptional_products hx hl hZ s (fun m hm => (hs m hm).1) B hb
  have hm := lt_of_mul_lt_mul_left
    ((he.trans_lt herr).trans_le (le_trans (min_le_right _ _) (min_le_right _ _)
      : η ≤ τ/2 * z)) (by positivity)
  obtain ⟨T,hT,hc,hgood⟩ := hselect Z (fun p => (1:ℝ) / p) B
    (fun p hp => ⟨by positivity, (hw p hp).trans (min_le_left _ _)⟩)
    hmass (fun U hu => ⟨(hb U hu).1, (hb U hu).2.1⟩) hm
  let v := fun U : Finset ℕ => g (∏ p ∈ U, p)
  obtain ⟨S,hS,hcard,hcol⟩ := hR T v hc.ge
  have hsub := hS.trans hT
  let b := fun k : ℕ =>
    if h : ∃ U ⊆ S, U.card = k then v h.choose else 0
  have hv : ∀ U ⊆ S, b U.card = v U := by
    intro U hu
    have ht : ∃ V ⊆ S, V.card = U.card := ⟨U,hu,rfl⟩
    rw [show b U.card = v ht.choose by simp only [b, dite_eq_left ht]]
    exact hcol _ ht.choose_spec.1 U hu ht.choose_spec.2 (hg _)
  refine ⟨S, hsub, hcard, b, ?_, ?_⟩
  · intro k hk
    obtain ⟨U,hu,heq⟩ := exists_subset_card_eq (hk.trans hcard.ge)
    rw [← heq, hv U hu]
    exact hg _
  · intro U hu
    have hU := hu.trans hsub
    have hle := (card_le_card hu).trans hcard.le
    have hsmall : s (∏ p ∈ U, p) < τ / 2 := by
      by_contra! h
      exact hgood U (hu.trans hS) (mem_filter.mpr ⟨mem_powerset.mpr hU,hle,h⟩)
    have hh := (hs _ (block_prod_small hx hl (block_sub hZ hU) hle)).2
    rw [hv U hu]
    exact hh.trans_lt (by
      have ha : η ≤ τ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith only [hsmall, ha])

end
end Goldbach
