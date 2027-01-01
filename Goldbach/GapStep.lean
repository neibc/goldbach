module

public import Goldbach.PrimeShell
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-!
# Reducing a deletion sum by one coordinate

We use a possibly different successor for each large prime. The two
ends of a multiplicative interval move by different factors. The last
step needs a single prime in the resulting interval. No division by a
cardinality is used, so the proof works for any additive commutative monoid.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

variable {A : Type*} [AddCommMonoid A]

/-- Sum of values at all subsets obtained by deleting one coordinate. -/
def gapSum (b : Finset ℕ → A) (V : Finset ℕ) : A :=
  ∑ p ∈ V, b (V.erase p)

/-- Fix one coordinate. Subsets containing it already are assigned zero. -/
def gapSlice (b : Finset ℕ → A) (x : ℕ) (J : Finset ℕ) : A :=
  if x ∈ J then 0 else b (insert x J)

theorem gap_sum_insert {x : ℕ} {V : Finset ℕ} (hx : x ∉ V) (b : Finset ℕ → A) :
    gapSum b (insert x V) = b V + ∑ p ∈ V, b (insert x (V.erase p)) := by
  rw [gapSum, sum_insert hx, erase_insert hx]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [erase_insert_of_ne (show x ≠ p by rintro rfl; contradiction)]

theorem gap_slice_present {x : ℕ} {V : Finset ℕ} (hx : x ∈ V) (b : Finset ℕ → A) :
    gapSum (gapSlice b x) V = b V := by
  unfold gapSum
  rw [sum_eq_single_of_mem x hx]
  · simp [gapSlice, insert_erase hx]
  · intro p _ hp
    rw [gapSlice, ite_eq_left (mem_erase.mpr ⟨Ne.symm hp, hx⟩)]

theorem gap_slice_absent {x : ℕ} {V : Finset ℕ} (hx : x ∉ V) (b : Finset ℕ → A) :
    gapSum b (insert x V) = b V + gapSum (gapSlice b x) V := by
  rw [gap_sum_insert hx, gapSum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [gapSlice, ite_eq_right (notMem_subset (erase_subset p V) hx)]

/-- L and R multiply the product at the lower and upper tests respectively. -/
def gapShell (X Z Y L R : ℝ) (j : ℕ) (b : Finset ℕ → A) : Prop :=
  ∀ V : Finset ℕ, bigPrimes Y V → V.card = j+1 →
    X < L * (∏ p ∈ V, (p : ℝ)) → R * (∏ p ∈ V, (p : ℝ)) ≤ Z →
      gapSum b V = 0

/-- Each nonzero coefficient has a possible final prime after all
of its coordinates have been removed. -/
def gapCompletion (X Z Y L R : ℝ) (D j : ℕ) (s : ℕ → ℕ) (b : Finset ℕ → A) : Prop :=
  ∀ I : Finset ℕ, bigPrimes Y I → I.card = j → b I ≠ 0 →
    (∀ p ∈ I, p ≤ D) ∧
    ∃ q : ℕ, q.Prime ∧ Y < (q : ℝ) ∧
      X < L * (∏ p ∈ I, (p : ℝ)) * q ∧
      R * (∏ p ∈ I, (s p : ℝ)) * q ≤ Z

variable {X Z Y L R : ℝ} {D j : ℕ} {b : Finset ℕ → A}


/-- Exchange x for a larger prime y outside the support. Even if y or
x is already in the smaller test set, the deletion relation still holds. -/
theorem gap_shell_slice (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hs : gapShell X Z Y L R (j+1) b)
    {x y : ℕ} (hxp : x.Prime) (hx : Y < (x : ℝ)) (hy : y.Prime) (hxy : x < y)
    (hm : ∀ I : Finset ℕ, bigPrimes Y I → I.card = j+1 → b I ≠ 0 →
      ∀ p ∈ I, p ≤ x) :
    gapShell X Z Y (L*x) (R*y) j (gapSlice b x) := by
  intro V hV hv lo hi
  have hy' : (x : ℝ) ≤ y := by exact_mod_cast hxy.le
  have hb : Y < (y : ℝ) := hx.trans_le hy'
  have hp := bigPrimes_prod_pos hV
  have hzero : b V = 0 := by
    by_cases hym : y ∈ V
    · by_contra h
      exact hxy.not_ge (hm V hV hv h y hym)
    have hs' := hs (insert y V) (bigPrimes_insert hV hy hb)
      (by rw [card_insert_of_notMem hym, hv])
      (by
        rw [prod_insert hym, ← mul_assoc]
        exact lo.trans_le (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy' hL) hp.le))
      (by rw [prod_insert hym, ← mul_assoc]; exact hi)
    rw [gap_sum_insert hym] at hs'
    have hz : (∑ p ∈ V, b (insert y (V.erase p))) = 0 := by
      apply sum_eq_zero
      intro p hpm
      have hvy : y ∉ V.erase p := notMem_subset (erase_subset p V) hym
      have hvp : bigPrimes Y (V.erase p) :=
        fun q hq => hV q (erase_subset _ _ hq)
      by_contra h
      exact hxy.not_ge (hm _ (bigPrimes_insert hvp hy hb)
        (by rw [card_insert_of_notMem hvy, card_erase_of_mem hpm, hv]; omega)
        h y (mem_insert_self _ _))
    rwa [hz, add_zero] at hs'
  by_cases hxm : x ∈ V
  · rwa [gap_slice_present hxm]
  have hs' := hs (insert x V) (bigPrimes_insert hV hxp hx)
    (by rw [card_insert_of_notMem hxm, hv])
    (by rw [prod_insert hxm, ← mul_assoc]; exact lo)
    (by
      rw [prod_insert hxm, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy' hR) hp.le).trans hi)
  rwa [gap_slice_absent hxm, hzero, zero_add] at hs'

theorem gap_completion_slice {s : ℕ → ℕ} (hc : gapCompletion X Z Y L R D (j+1) s b)
    {x : ℕ} (hxp : x.Prime) (hx : Y < (x : ℝ)) :
    gapCompletion X Z Y (L*x) (R*s x) D j s (gapSlice b x) := by
  intro I hI hi h
  have hxi : x ∉ I := fun hx' => h (ite_eq_left hx')
  rw [gapSlice, ite_eq_right hxi] at h
  obtain ⟨hd,q,hq,hqy,lo,hi'⟩ := hc _ (bigPrimes_insert hI hxp hx)
    (by rw [card_insert_of_notMem hxi, hi]) h
  rw [prod_insert hxi, ← mul_assoc] at lo hi'
  exact ⟨fun p hp => hd p (mem_insert_of_mem hp),q,hq,hqy,lo,hi'⟩


/-- Deletion at the largest prime in the support, iterated until a
single-prime test contradicts a nonzero constant. -/
theorem gap_shell_zero (hL : 0 ≤ L) (hR : 0 ≤ R) {s : ℕ → ℕ}
    (hs : ∀ x : ℕ, x.Prime → Y < (x : ℝ) → (s x).Prime ∧ x < s x)
    (hc : gapCompletion X Z Y L R D j s b) (hz : gapShell X Z Y L R j b) :
    ∀ I : Finset ℕ, bigPrimes Y I → I.card = j → b I = 0 := by
  induction j generalizing L R b with
  | zero =>
    intro I hI hi
    by_contra h
    obtain ⟨_,q,hq,hqy,lo,hi'⟩ := hc I hI hi h
    have he := card_eq_zero.mp hi
    subst I
    simp only [prod_empty, mul_one] at lo hi'
    have hV : bigPrimes Y {q} := by
      intro p hp
      obtain rfl := mem_singleton.mp hp
      exact ⟨hq,hqy⟩
    have hval := hz {q} hV (by simp) (by simpa using lo) (by simpa using hi')
    exact h (by simpa [gapSum] using hval)
  | succ j ih =>
    intro I hI hi
    by_contra h
    let P (x : ℕ) := ∃ U : Finset ℕ, bigPrimes Y U ∧ U.card = j+1 ∧ b U ≠ 0 ∧ x ∈ U
    have hbound {x : ℕ} (hpx : P x) : x ≤ D := by
      obtain ⟨S,hS,hs',hb,hx⟩ := hpx
      exact (hc S hS hs' hb).1 x hx
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < I.card by omega)
    classical
    have hpp : P p := ⟨I,hI,hi,h,hp⟩
    let x := Nat.findGreatest P D
    obtain ⟨U,hU,hu,hbu,hx⟩ := Nat.findGreatest_spec (hbound hpp) hpp
    have hmax : ∀ V : Finset ℕ, bigPrimes Y V → V.card = j+1 → b V ≠ 0 →
        ∀ q ∈ V, q ≤ x := by
      intro V hV hv hn q hq
      have hqq : P q := ⟨V,hV,hv,hn,hq⟩
      exact le_of_not_gt fun hgt => Nat.findGreatest_is_greatest hgt (hbound hqq) hqq
    obtain ⟨hxp,hxY⟩ := hU x hx
    obtain ⟨hy,hxy⟩ := hs x hxp hxY
    have step := gap_shell_slice hL hR hz hxp hxY hy hxy hmax
    have hnext := gap_completion_slice hc hxp hxY
    have hz' := ih (mul_nonneg hL (Nat.cast_nonneg _)) (mul_nonneg hR (Nat.cast_nonneg _))
      hnext step (U.erase x) (fun p hp => hU p (erase_subset _ _ hp))
      (by rw [card_erase_of_mem hx, hu]; omega)
    change x ∈ U at hx
    rw [gapSlice, ite_eq_right (notMem_erase x U), insert_erase hx] at hz'
    exact hbu hz'

end
end Goldbach
