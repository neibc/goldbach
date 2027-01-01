module

public import Goldbach.Chebyshev
public import Mathlib.Tactic.FieldSimp

/-!
# Fractional colors and two divisor means

All bounds in this file are finite. In particular no assertion about
the asymptotic size of the two block means is implicit in the code.
-/

@[expose] public section

open Finset Real
namespace Goldbach
noncomputable section

theorem cheb_short_mono {c Y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 < Y)
    {i j n : ℕ} (hij : i ≤ j) (hn : n ≠ 0) (hnY : (n : ℝ) ≤ Y) :
    chebShort c Y i n ≤ chebShort c Y j n := by
  let f := fun k => (chebPoly (2 * chebScale c k) (k + 1)).eval
    ((n.primeFactors ∩ chebBand c Y k).card : ℝ)
  have hs : Ico j ⌈Y⌉₊ ⊆ Ico i ⌈Y⌉₊ := Ico_subset_Ico hij le_rfl
  have hle : ∏ k ∈ Ico i ⌈Y⌉₊ \ Ico j ⌈Y⌉₊, f k ≤ 1 := by
    refine prod_le_one₀ (fun k _ => cheb_poly_nonneg _ _ _) fun k _ => ?_
    exact cheb_poly_le_one (mul_pos (by norm_num) (cheb_scale_pos hc hc1 k))
      (cheb_scale_length hc hc1 k) (Nat.cast_nonneg _) (cheb_count_bound hc hc1 hY hn hnY k)
  rw [show chebShort c Y i n = ∏ k ∈ Ico i ⌈Y⌉₊, f k from rfl, ← prod_sdiff hs]
  exact mul_le_of_le_one_left (cheb_short_bounds hc hc1 hY j hn hnY).1 hle

/-- The first and second arguments are the values of the two sieve polynomials. -/
def primeMix (u v L k a b : ℝ) : ℝ := L * u + (k - a * L) / (b - a) * (v - u)

def pureMix (u v a b : ℝ) : ℝ := (v - u) / (b - a)


/-- There is enough room for the prime-containing color and k pure colors. -/
theorem packed {u v L k a b : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hL : 0 < L) (hk : 0 < k) (ha : a * L < k) (hb : 2 * k < b * L) :
    0 ≤ primeMix u v L k a b ∧ 0 ≤ pureMix u v a b ∧
    primeMix u v L k a b + k * pureMix u v a b ≤ L * v ∧ L * v ≤ L := by
  have hab : 0 < b - a := sub_pos.mpr (lt_of_mul_lt_mul_right (by linarith) hL.le)
  have hd := sub_nonneg.mpr huv
  have hδ := sub_pos.mpr ha
  unfold primeMix pureMix
  refine ⟨by positivity, by positivity, ?_, mul_le_of_le_one_right hL.le hv⟩
  have hco : (k - a * L) / (b - a) + k / (b - a) ≤ L := by
    rw [← add_div, div_le_iff₀ hab]
    linarith
  calc
    _ = L * u + ((k - a * L) / (b - a) + k / (b - a)) * (v - u) := by ring
    _ ≤ L * u + L * (v - u) := add_le_add_right (mul_le_mul_of_nonneg_right hco hd) _
    _ = _ := by ring

theorem packed_sieve {c Y k a b : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 < Y)
    (s : ℕ) {n : ℕ} (hn : 1 < n) (hnY : (n : ℝ) ≤ Y)
    (hk : 0 < k) (ha : a * log n < k) (hb : 2 * k < b * log n) :
    let u := chebShort c Y 0 n
    let v := chebShort c Y s n
    0 ≤ primeMix u v (log n) k a b ∧ 0 ≤ pureMix u v a b ∧
    primeMix u v (log n) k a b + k * pureMix u v a b ≤ log n := by
  have hn' : n ≠ 0 := by omega
  have h := packed (cheb_short_bounds hc hc1 hY 0 hn' hnY).1
    (cheb_short_mono hc hc1 hY (Nat.zero_le s) hn' hnY)
    (cheb_short_bounds hc hc1 hY s hn' hnY).2
    (log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)) hk ha hb
  exact ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2⟩
