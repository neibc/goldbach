module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A finite weighted Ramsey theorem

The underlying Ramsey argument first handles a single subset size, then all
sizes at once. In the weighted case a greedy choice first produces a large
set containing no forbidden subset. The estimates use finite
sums and products, including the contribution of the empty subset.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

/-- A set of size a whose k-element subsets all have color c. -/
def ramseyMono (Z : Finset ℕ) (color : Finset ℕ → Bool) (k a : ℕ) (c : Bool) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Z ∧ S.card = a ∧ ∀ U ⊆ S, U.card = k → color U = c

theorem ramsey_mono_lift {Z Y : Finset ℕ} {color : Finset ℕ → Bool}
    {k a : ℕ} {c : Bool} (hy : Y ⊆ Z) (h : ramseyMono Y color k a c) :
    ramseyMono Z color k a c := by
  obtain ⟨S, hs, hcard, hm⟩ := h
  exact ⟨S, hs.trans hy, hcard, hm⟩

theorem ramsey_mono_empty (Z : Finset ℕ) (color : Finset ℕ → Bool) (k : ℕ) (c : Bool) :
    ramseyMono Z color (k + 1) 0 c := by
  refine ⟨∅, empty_subset _, card_empty, ?_⟩
  intro U hu hk
  have h := card_le_card hu
  rw [card_empty] at h
  omega

/-- Adjoin a point to a homogeneous set when all the new subsets have the
same color as the old subsets. -/
theorem ramsey_mono_insert {Z Y : Finset ℕ} {x : ℕ} {color : Finset ℕ → Bool}
    {k a : ℕ} {c : Bool} (hx : x ∈ Z) (hy : Y ⊆ Z.erase x)
    (hnew : ∀ U ⊆ Y, U.card = k → color (insert x U) = c)
    (hold : ramseyMono Y color (k + 1) a c) :
    ramseyMono Z color (k + 1) (a + 1) c := by
  obtain ⟨S, hs, hcard, hm⟩ := hold
  obtain ⟨hsz, hxs⟩ := subset_erase.mp (hs.trans hy)
  refine ⟨insert x S, insert_subset_iff.mpr ⟨hx, hsz⟩, ?_, ?_⟩
  · rw [card_insert_of_notMem hxs, hcard]
  · intro U hu hk
    have hsub := subset_insert_iff.mp hu
    by_cases hxU : x ∈ U
    · have hsize : (U.erase x).card = k := by
        rw [card_erase_of_mem hxU, hk, Nat.add_sub_cancel]
      simpa only [insert_erase hxU] using hnew _ (hsub.trans hs) hsize
    · rw [erase_eq_of_notMem hxU] at hsub
      exact hm _ hsub hk

/-- The finite two-color Ramsey theorem, with separate target sizes for
false and true and with an arbitrary uniformity k. -/
theorem ramsey_uniform (k a b : ℕ) :
    ∃ R : ℕ, ∀ (Z : Finset ℕ) (color : Finset ℕ → Bool), R ≤ Z.card →
      ramseyMono Z color k a false ∨ ramseyMono Z color k b true := by
  induction k generalizing a b with
  | zero =>
    refine ⟨max a b, ?_⟩
    intro Z color hz
    cases he : color ∅ with
    | false =>
      obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq ((le_max_left a b).trans hz)
      refine Or.inl ⟨S, hs, hcard, ?_⟩
      intro U _ hu
      rwa [card_eq_zero.mp hu]
    | true =>
      obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq ((le_max_right a b).trans hz)
      refine Or.inr ⟨S, hs, hcard, ?_⟩
      intro U _ hu
      rwa [card_eq_zero.mp hu]
  | succ k ih =>
    induction a generalizing b with
    | zero => exact ⟨0, fun _ _ _ => Or.inl (ramsey_mono_empty _ _ _ _)⟩
    | succ a ha =>
      induction b with
      | zero => exact ⟨0, fun _ _ _ => Or.inr (ramsey_mono_empty _ _ _ _)⟩
      | succ b hb =>
        obtain ⟨m, hm⟩ := ha (b + 1)
        obtain ⟨n, hn⟩ := hb
        obtain ⟨R, hR⟩ := ih m n
        refine ⟨R + 1, ?_⟩
        intro Z color hz
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < Z.card by omega)
        have hsize : R ≤ (Z.erase x).card := by
          rw [card_erase_of_mem hx]
          omega
        rcases hR (Z.erase x) (fun U => color (insert x U)) hsize with h | h
        · obtain ⟨Y, hy, hyc, hnew⟩ := h
          rcases hm Y color hyc.ge with hold | hold
          · exact Or.inl (ramsey_mono_insert hx hy hnew hold)
          · exact Or.inr (ramsey_mono_lift (hy.trans (erase_subset x Z)) hold)
        · obtain ⟨Y, hy, hyc, hnew⟩ := h
          rcases hn Y color hyc.ge with hold | hold
          · exact Or.inl (ramsey_mono_lift (hy.trans (erase_subset x Z)) hold)
          · exact Or.inr (ramsey_mono_insert hx hy hnew hold)

/-- First find a large set homogeneous for the largest size. On this set
one can impose the conditions at all smaller sizes without losing the first. -/
theorem ramsey_through (k l : ℕ) :
    ∃ R : ℕ, ∀ (Z : Finset ℕ) (color : Finset ℕ → Bool), R ≤ Z.card →
      ∃ S : Finset ℕ, S ⊆ Z ∧ S.card = l ∧
        ∀ U ⊆ S, ∀ V ⊆ S, U.card = V.card → U.card ≤ k → color U = color V := by
  induction k with
  | zero =>
    refine ⟨l, ?_⟩
    intro Z color hz
    obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq hz
    refine ⟨S, hs, hcard, ?_⟩
    intro U _ V _ huv h0
    rw [card_eq_zero.mp (show U.card = 0 by omega), card_eq_zero.mp (show V.card = 0 by omega)]
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨R, hR⟩ := ramsey_uniform (k + 1) m m
    refine ⟨R, ?_⟩
    intro Z color hz
    have hmono : ∃ c, ramseyMono Z color (k + 1) m c := by
      rcases hR Z color hz with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨c, Y, hy, hcard, htop⟩ := hmono
    obtain ⟨S, hs, hsize, hlow⟩ := hm Y color hcard.ge
    refine ⟨S, hs.trans hy, hsize, ?_⟩
    intro U hu V hv huv hle
    by_cases hk : U.card ≤ k
    · exact hlow U hu V hv huv hk
    · exact (htop U (hu.trans hs) (by omega)).trans (htop V (hv.trans hs) (by omega)).symm

/-- A common homogeneous set for all subset sizes, including zero. -/
theorem finite_ramsey (l : ℕ) :
    ∃ R : ℕ, ∀ (Z : Finset ℕ) (color : Finset ℕ → Bool), R ≤ Z.card →
      ∃ S : Finset ℕ, S ⊆ Z ∧ S.card = l ∧
        ∀ U ⊆ S, ∀ V ⊆ S, U.card = V.card → color U = color V := by
  obtain ⟨R, hR⟩ := ramsey_through l l
  refine ⟨R, ?_⟩
  intro Z color hz
  obtain ⟨S, hs, hcard, hh⟩ := hR Z color hz
  exact ⟨S, hs, hcard, fun U hu V hv he => hh U hu V hv he ((card_le_card hu).trans hcard.le)⟩

/-! ## Avoiding a sparse family of forbidden subsets -/

/-- Each forbidden set is charged the product over its points still missing
from T. A set already contained in T contributes one. -/
def ramseyBudget (w : ℕ → ℝ) (bad : Finset (Finset ℕ)) (T : Finset ℕ) : ℝ :=
  ∑ U ∈ bad, ∏ p ∈ U \ T, w p

theorem ramsey_budget_nonneg {Z : Finset ℕ} {w : ℕ → ℝ} {bad : Finset (Finset ℕ)}
    (hw : ∀ p ∈ Z, 0 ≤ w p) (hb : ∀ U ∈ bad, U ⊆ Z) (T : Finset ℕ) :
    0 ≤ ramseyBudget w bad T := by
  exact sum_nonneg fun U hu => prod_nonneg fun p hp => hw p (hb U hu (mem_sdiff.mp hp).1)

theorem ramsey_budget_avoids {Z T : Finset ℕ} {w : ℕ → ℝ} {bad : Finset (Finset ℕ)}
    (hw : ∀ p ∈ Z, 0 ≤ w p) (hb : ∀ U ∈ bad, U ⊆ Z) (ht : ramseyBudget w bad T < 1) :
    ∀ U ⊆ T, U ∉ bad := by
  intro U hu hbad
  have hpos : ∀ V ∈ bad, 0 ≤ ∏ p ∈ V \ T, w p :=
    fun V hv => prod_nonneg fun p hp => hw p (hb V hv (mem_sdiff.mp hp).1)
  have h := single_le_sum hpos hbad
  rw [sdiff_eq_empty_iff_subset.mpr hu, prod_empty] at h
  exact ht.not_ge h

/-- When the newly chosen point lies in U, its weight restores precisely
the missing factor. There are at most l such choices. -/
theorem ramsey_one_set {Z U : Finset ℕ} {w : ℕ → ℝ} {l : ℕ}
    (hw : ∀ p ∈ Z, 0 ≤ w p) (hu : U ⊆ Z) (hsize : U.card ≤ l) (T : Finset ℕ) :
    (∑ v ∈ Z \ T, w v * ∏ p ∈ U \ insert v T, w p) ≤
      ((∑ v ∈ Z \ T, w v) + (l : ℝ)) * ∏ p ∈ U \ T, w p := by
  have hpos : 0 ≤ ∏ p ∈ U \ T, w p :=
    prod_nonneg fun p hp => hw p (hu (mem_sdiff.mp hp).1)
  calc
    _ ≤ ∑ v ∈ Z \ T, (w v * (∏ p ∈ U \ T, w p) +
        if v ∈ U then (∏ p ∈ U \ T, w p) else 0) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hvz, hvt⟩ := mem_sdiff.mp hv
      by_cases h : v ∈ U
      · rw [ite_eq_left h, sdiff_insert, mul_prod_erase _ _ (mem_sdiff.mpr ⟨h, hvt⟩)]
        exact le_add_of_nonneg_left (mul_nonneg (hw v hvz) hpos)
      · rw [ite_eq_right h, sdiff_insert_of_notMem h, add_zero]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_filter, sum_const, nsmul_eq_mul, add_mul]
      have hsub : ((Z \ T).filter fun v => v ∈ U) ⊆ U :=
        fun _ hv => (mem_filter.mp hv).2
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hsub).trans hsize)) hpos)

/-- Weighted mean inequality for all one-point extensions. -/
theorem ramsey_budget_mean {Z : Finset ℕ} {w : ℕ → ℝ} {bad : Finset (Finset ℕ)}
    {l : ℕ} (hw : ∀ p ∈ Z, 0 ≤ w p) (hb : ∀ U ∈ bad, U ⊆ Z ∧ U.card ≤ l) (T : Finset ℕ) :
    (∑ v ∈ Z \ T, w v * ramseyBudget w bad (insert v T)) ≤
      ((∑ v ∈ Z \ T, w v) + (l : ℝ)) * ramseyBudget w bad T := by
  unfold ramseyBudget
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun U hu => ramsey_one_set hw (hb U hu).1 (hb U hu).2 T

/-- Positive remaining mass permits another choice. Comparing to a strict
upper bound avoids dividing by individual weights, which may be zero. -/
theorem ramsey_budget_step {Z T : Finset ℕ} {w : ℕ → ℝ} {bad : Finset (Finset ℕ)}
    {l : ℕ} {d B : ℝ} (hd : 0 < d) (hw : ∀ p ∈ Z, 0 ≤ w p)
    (hb : ∀ U ∈ bad, U ⊆ Z ∧ U.card ≤ l) (hm : d ≤ ∑ v ∈ Z \ T, w v)
    (ht : ramseyBudget w bad T < B) :
    ∃ v ∈ Z \ T, ramseyBudget w bad (insert v T) < B * (1 + (l : ℝ) / d) := by
  let W := ∑ v ∈ Z \ T, w v
  have hW : 0 < W := hd.trans_le hm
  have hB : 0 < B := lt_of_le_of_lt
    (ramsey_budget_nonneg hw (fun U hu => (hb U hu).1) T) ht
  have hcost : (l : ℝ) ≤ W * (l / d) := by
    have hp := mul_le_mul_of_nonneg_right hm (show 0 ≤ (l : ℝ) / d by positivity)
    rwa [mul_div_cancel₀ _ hd.ne'] at hp
  by_contra! h
  have hlow : W * (B * (1 + (l : ℝ) / d)) ≤
      ∑ v ∈ Z \ T, w v * ramseyBudget w bad (insert v T) := by
    unfold W
    rw [sum_mul]
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (h v hv) (hw v (mem_sdiff.mp hv).1)
  apply (hlow.trans (ramsey_budget_mean hw hb T)).not_gt
  calc
    _ < (W + (l : ℝ)) * B := mul_lt_mul_of_pos_left ht (by positivity)
    _ ≤ (W + W * (l / d)) * B :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hcost) hB.le
    _ = _ := by ring

/-- Select R different points, maintaining a strict bound at each stage. -/
theorem ramsey_budget_grow {Z : Finset ℕ} {w : ℕ → ℝ} {bad : Finset (Finset ℕ)}
    {l : ℕ} {d η : ℝ} (hd : 0 < d) (hη : 0 < η)
    (hw : ∀ p ∈ Z, 0 ≤ w p ∧ w p ≤ η) (hm : 2 * d ≤ ∑ p ∈ Z, w p)
    (hb : ∀ U ∈ bad, U ⊆ Z ∧ U.card ≤ l) (hbad : (∑ U ∈ bad, ∏ p ∈ U, w p) < η)
    (R : ℕ) (hR : (R : ℝ) * η ≤ d) :
    ∃ T : Finset ℕ, T ⊆ Z ∧ T.card = R ∧
      ramseyBudget w bad T < η * (1 + (l : ℝ) / d) ^ R := by
  induction R with
  | zero =>
    refine ⟨∅, empty_subset _, card_empty, ?_⟩
    simpa only [ramseyBudget, sdiff_empty, pow_zero, mul_one] using hbad
  | succ R ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hR
    have hr : (R : ℝ) * η ≤ d := by linarith
    obtain ⟨T, ht, hcard, hcost⟩ := ih hr
    have hsmall : ∑ p ∈ T, w p ≤ d := by
      have h := sum_le_card_nsmul T w η (fun p hp => (hw p (ht hp)).2)
      rw [nsmul_eq_mul, hcard] at h
      exact h.trans hr
    have hmass : d ≤ ∑ v ∈ Z \ T, w v := by
      linarith only [hm, hsmall, sum_sdiff (f := w) ht]
    obtain ⟨v, hv, hnew⟩ := ramsey_budget_step hd (fun p hp => (hw p hp).1) hb hmass hcost
    obtain ⟨hvz, hvt⟩ := mem_sdiff.mp hv
    refine ⟨insert v T, insert_subset_iff.mpr ⟨hvz, ht⟩, ?_, ?_⟩
    · rw [card_insert_of_notMem hvt, hcard]
    · rwa [pow_succ, ← mul_assoc]

/-- For a fixed desired size R and positive total mass, sufficiently small
atom weights and forbidden weight ensure a set of size R with no forbidden
subsets. The threshold is uniform in the ground set and the forbidden family. -/
theorem ramsey_avoid (l R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Z : Finset ℕ) (w : ℕ → ℝ) (bad : Finset (Finset ℕ)),
      (∀ p ∈ Z, 0 ≤ w p ∧ w p ≤ η) → δ ≤ ∑ p ∈ Z, w p →
      (∀ U ∈ bad, U ⊆ Z ∧ U.card ≤ l) → (∑ U ∈ bad, ∏ p ∈ U, w p) < η →
      ∃ T : Finset ℕ, T ⊆ Z ∧ T.card = R ∧ ∀ U ⊆ T, U ∉ bad := by
  let d := δ / 2
  let K := 1 + (l : ℝ) / d
  let η := min (d / ((R : ℝ) + 1)) (1 / K ^ R)
  have hd : 0 < d := by
    unfold d
    positivity
  have hK : 0 < K := by
    unfold K
    positivity
  have hη : 0 < η := by
    unfold η
    positivity
  refine ⟨η, hη, ?_⟩
  intro Z w bad hw hm hb hbad
  have hR : (R : ℝ) * η ≤ d := by
    have h : η * ((R : ℝ) + 1) ≤ d :=
      (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    linarith only [h, hη]
  have hk : η * K ^ R ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hmass : 2 * d ≤ ∑ p ∈ Z, w p := by
    unfold d
    linarith only [hm]
  obtain ⟨T, ht, hcard, hcost⟩ := ramsey_budget_grow hd hη hw hmass hb hbad R hR
  exact ⟨T, ht, hcard, ramsey_budget_avoids (fun p hp => (hw p hp).1)
    (fun U hu => (hb U hu).1) (hcost.trans_le hk)⟩

/-- Weighted Ramsey selection. A single positive threshold depends only on
the desired size and the lower bound for the total weight. The selected
set avoids every forbidden subset and its colors depend only on size. -/
theorem weighted_ramsey (l : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (Z : Finset ℕ) (w : ℕ → ℝ) (bad : Finset (Finset ℕ)) (color : Finset ℕ → Bool),
      (∀ p ∈ Z, 0 ≤ w p ∧ w p ≤ η) → δ ≤ ∑ p ∈ Z, w p →
      (∀ U ∈ bad, U ⊆ Z ∧ U.card ≤ l) → (∑ U ∈ bad, ∏ p ∈ U, w p) < η →
      ∃ S : Finset ℕ, S ⊆ Z ∧ S.card = l ∧ (∀ U ⊆ S, U ∉ bad) ∧
        (∀ U ⊆ S, ∀ V ⊆ S, U.card = V.card → color U = color V) := by
  obtain ⟨R, hR⟩ := finite_ramsey l
  obtain ⟨η, hη, hselect⟩ := ramsey_avoid l R hδ
  refine ⟨η, hη, ?_⟩
  intro Z w bad color hw hm hb hbad
  obtain ⟨T, ht, hsize, hgood⟩ := hselect Z w bad hw hm hb hbad
  obtain ⟨S, hs, hcard, hcolor⟩ := hR T color hsize.ge
  exact ⟨S, hs.trans ht, hcard, fun U hu => hgood U (hu.trans hs), hcolor⟩

end
end Goldbach
