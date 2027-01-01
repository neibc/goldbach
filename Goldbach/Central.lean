module

public import Goldbach.PrimeGrid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rigidity from a central interval of zeros

Given a polynomial whose nonzero values on a finite grid are separated
from zero, choose a nonzero value nearest the center. A cubic power of a
Chebyshev polynomial amplifies that value, and a linear factor cancels
its reflection. The resulting product cannot have a vanishing high-order
finite difference within the prescribed degree and size bounds.
-/

@[expose] public section

open Finset Polynomial

namespace Goldbach
noncomputable section

/-- Twice the distance to the center, expressed in natural numbers. -/
def centralRadius (N k : ℕ) : ℕ := (N - 2 * k) + (2 * k - N)

theorem central_radius_cast (N k : ℕ) :
    (centralRadius N k : ℝ) = |2 * (k : ℝ) - N| := by
  unfold centralRadius
  rcases le_total (2 * k) N with h | h
  · have hr : 2 * (k : ℝ) ≤ N := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat,
      abs_of_nonpos (sub_nonpos.mpr hr)]
    ring
  · have hr : (N : ℝ) ≤ 2 * k := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat,
      abs_of_nonneg (sub_nonneg.mpr hr)]

theorem central_choose_left {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N / 2) :
    N.choose a ≤ N.choose b := by
  induction hab using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (hk.trans_le hb)).trans ih

theorem central_choose_fold {N k : ℕ} (hk : k ≤ N) :
    N.choose (min k (N - k)) = N.choose k := by
  rcases le_total k (N - k) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.choose_symm hk]

/-- Binomial weights cannot increase as the distance to the center grows. -/
theorem central_choose_le {N i k : ℕ} (hi : i ≤ N) (hk : k ≤ N)
    (hr : centralRadius N i ≤ centralRadius N k) : N.choose k ≤ N.choose i := by
  rw [← central_choose_fold hk, ← central_choose_fold hi]
  unfold centralRadius at hr
  exact central_choose_left (by omega) (by omega)

/-- A lower bound just beyond the interval of bounded oscillation. -/
theorem central_chebyshev_lower (w : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    1 + (w : ℝ) ^ 2 * s ≤ (Chebyshev.T ℝ (w : ℤ)).eval (1 + s) := by
  let t (k : ℕ) := (Chebyshev.T ℝ (k : ℤ)).eval (1 + s)
  have hrec (k : ℕ) : t (k + 2) = 2 * (1 + s) * t (k + 1) - t k := by
    simp only [t, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Chebyshev.T_add_two,
      eval_sub, eval_mul, eval_ofNat, eval_X]
  have hboth : 1 + (w : ℝ) ^ 2 * s ≤ t w ∧
      (2 * (w : ℝ) + 1) * s ≤ t (w + 1) - t w := by
    induction w with
    | zero => simp [t]
    | succ k ih =>
      have hnext : 1 + ((k : ℝ) + 1) ^ 2 * s ≤ t (k + 1) := by
        linarith only [ih.1, ih.2]
      have ht : 1 ≤ t (k + 1) := le_trans (le_add_of_nonneg_right (by positivity)) hnext
      rw [Nat.cast_succ]
      refine ⟨hnext, ?_⟩
      change (2 * ((k : ℝ) + 1) + 1) * s ≤ t (k + 2) - t (k + 1)
      rw [hrec k]
      linarith only [ih.2, mul_le_mul_of_nonneg_left ht hs]
  exact hboth.1

/-- The quadratic map taking the nearest pair to a point above 1. -/
def centralMap (N w r : ℕ) : ℝ[X] :=
  1 + (C ((r : ℝ) ^ 2 + w) - (C 2 * X - C (N : ℝ)) ^ 2) * C (((N : ℝ) + 1) ^ 2)⁻¹

/-- The linear factor removes the point reflected across the center. -/
def centralTest (N w i : ℕ) : ℝ[X] :=
  (X - C ((N - i : ℕ) : ℝ)) *
    ((Chebyshev.T ℝ (w : ℤ)).comp (centralMap N w (centralRadius N i))) ^ 3

theorem central_map_eval (N w r k : ℕ) :
    (centralMap N w r).eval (k : ℝ) =
      1 + ((r : ℝ) ^ 2 + w - (centralRadius N k : ℝ) ^ 2) / ((N : ℝ) + 1) ^ 2 := by
  simp only [centralMap, eval_add, eval_one, eval_mul, eval_sub, eval_C, eval_pow,
    eval_X, central_radius_cast, sq_abs, div_eq_mul_inv]

theorem central_map_degree (N w r : ℕ) : (centralMap N w r).natDegree ≤ 2 := by
  unfold centralMap
  refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
  rw [natDegree_C, add_zero]
  refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_)
  rw [natDegree_pow, natDegree_sub_C, natDegree_C_mul_X _ (by norm_num)]

theorem central_test_degree (N w i : ℕ) : (centralTest N w i).natDegree ≤ 6 * w + 1 := by
  unfold centralTest
  refine natDegree_mul_le.trans ?_
  rw [natDegree_sub_C, natDegree_X, natDegree_pow, natDegree_comp, Chebyshev.natDegree_T,
    Int.natAbs_natCast]
  have h := Nat.mul_le_mul_left w (central_map_degree N w (centralRadius N i))
  omega

theorem central_test_eval (N w i k : ℕ) :
    (centralTest N w i).eval (k : ℝ) =
      ((k : ℝ) - ((N - i : ℕ) : ℝ)) *
        ((Chebyshev.T ℝ (w : ℤ)).eval ((centralMap N w (centralRadius N i)).eval (k : ℝ))) ^ 3 := by
  simp only [centralTest, eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_comp]

/-- Away from the nearest pair, the quadratic map stays in [0,1]. -/
theorem central_map_bound {N w r k : ℕ} (hk : k ≤ N) (hw : w ≤ r)
    (hr : r < centralRadius N k) : |(centralMap N w r).eval (k : ℝ)| ≤ 1 := by
  have hgap : (r : ℝ) + 1 ≤ centralRadius N k := by exact_mod_cast Nat.succ_le_of_lt hr
  have hmax : (centralRadius N k : ℝ) ≤ N := by
    exact_mod_cast (show centralRadius N k ≤ N by unfold centralRadius; omega)
  have hwr : (w : ℝ) ≤ r := by exact_mod_cast hw
  have hnum : (r : ℝ) ^ 2 + w - (centralRadius N k : ℝ) ^ 2 ≤ 0 := by
    linarith only [hwr, Nat.cast_nonneg (α := ℝ) r, pow_le_pow_left₀ (by positivity) hgap 2]
  have hlo : -1 ≤ ((r : ℝ) ^ 2 + w - (centralRadius N k : ℝ) ^ 2) / ((N : ℝ) + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) hmax 2, sq_nonneg (r : ℝ),
      Nat.cast_nonneg (α := ℝ) w, Nat.cast_nonneg (α := ℝ) N]
  rw [central_map_eval]
  exact abs_le.mpr ⟨by linarith only [hlo],
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hnum (by positivity))⟩

/-- The test is uniformly bounded at every more distant grid point. -/
theorem central_test_bound {N w i k : ℕ} (hk : k ≤ N) (hw : w ≤ centralRadius N i)
    (hr : centralRadius N i < centralRadius N k) :
    |(centralTest N w i).eval (k : ℝ)| ≤ (N : ℝ) + 1 := by
  have hlin : |(k : ℝ) - ((N - i : ℕ) : ℝ)| ≤ (N : ℝ) + 1 := by
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
    have hi' : ((N - i : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N i
    exact abs_le.mpr ⟨by linarith only [hi', Nat.cast_nonneg (α := ℝ) k],
      by linarith only [hk', Nat.cast_nonneg (α := ℝ) (N - i)]⟩
  rw [central_test_eval, abs_mul, abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
    (Chebyshev.abs_eval_T_real_le_one _ (central_map_bound hk hw hr)))).trans hlin

/-- At the chosen point the test instead has a cubic lower bound. -/
theorem central_test_lower {N w i : ℕ} (hi : i ≤ N) (hr : 0 < centralRadius N i) :
    ((w : ℝ) ^ 3 / ((N : ℝ) + 1) ^ 2) ^ 3 ≤ |(centralTest N w i).eval (i : ℝ)| := by
  have hlin : 1 ≤ |(i : ℝ) - ((N - i : ℕ) : ℝ)| := by
    rw [Nat.cast_sub hi, show (i : ℝ) - (N - i) = 2 * i - (N : ℝ) by ring,
      ← central_radius_cast]
    exact_mod_cast hr
  have hmap : (centralMap N w (centralRadius N i)).eval (i : ℝ) =
      1 + (w : ℝ) / ((N : ℝ) + 1) ^ 2 := by
    rw [central_map_eval, add_sub_cancel_left]
  have hb : (w : ℝ) ^ 3 / ((N : ℝ) + 1) ^ 2 ≤
      (Chebyshev.T ℝ (w : ℤ)).eval (1 + (w : ℝ) / ((N : ℝ) + 1) ^ 2) := by
    refine le_trans ?_ (central_chebyshev_lower w (by positivity))
    rw [← mul_div_assoc, ← pow_succ]
    exact le_add_of_nonneg_left zero_le_one
  rw [central_test_eval, hmap, abs_mul, abs_pow]
  exact (pow_le_pow_left₀ (by positivity) (hb.trans (le_abs_self _)) 3).trans
    (le_mul_of_one_le_left (by positivity) hlin)

theorem central_scale {N w : ℕ} {m M : ℝ}
    (hscale : M * ((N : ℝ) + 1) ^ 8 < m * (w : ℝ) ^ 9) :
    M * ((N : ℝ) + 1) ^ 2 < m * ((w : ℝ) ^ 3 / ((N : ℝ) + 1) ^ 2) ^ 3 := by
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity), mul_assoc, ← pow_mul,
    ← pow_mul, ← pow_add]
  exact hscale

/-- The sum identity bounds a single term by the cost of the other terms. -/
theorem central_sum_bound {N i : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hi : i ≤ N) (hB : 0 ≤ B) (hz : ∑ k ∈ range (N + 1), f k = 0)
    (ho : ∀ k ≤ N, k ≠ i → |f k| ≤ B) : |f i| ≤ ((N : ℝ) + 1) * B := by
  have him : i ∈ range (N + 1) := mem_range.mpr (by omega)
  have he := (sum_erase_add _ f him).trans hz
  calc
    |f i| = |∑ k ∈ (range (N + 1)).erase i, f k| := by
      rw [eq_neg_of_add_eq_zero_left he, abs_neg]
    _ ≤ ∑ k ∈ (range (N + 1)).erase i, |f k| := abs_sum_le_sum_abs _ _
    _ ≤ #((range (N + 1)).erase i) • B := by
      apply sum_le_card_nsmul
      intro k hk
      obtain ⟨hne, hmem⟩ := mem_erase.mp hk
      exact ho k (Nat.le_of_lt_succ (mem_range.mp hmem)) hne
    _ ≤ ((N : ℝ) + 1) * B := by
      rw [nsmul_eq_mul, card_erase_of_mem him, card_range, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB

/-- A nonzero polynomial of degree at most N has a grid point nearest
the center among those where the polynomial does not vanish. -/
theorem central_nearest {G : ℝ[X]} {N : ℕ} (hd : G.natDegree ≤ N) (hne : G ≠ 0) :
    ∃ i ≤ N, G.eval (i : ℝ) ≠ 0 ∧
      ∀ k ≤ N, G.eval (k : ℝ) ≠ 0 → centralRadius N i ≤ centralRadius N k := by
  classical
  let S := (range (N + 1)).filter fun i : ℕ => G.eval (i : ℝ) ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    apply hne
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero G
      (f := fun i : Fin (N + 1) => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective)
      ?_ (by rw [Fintype.card_fin]; omega)
    intro i
    by_contra hi
    exact h ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image S (centralRadius N) hS
  obtain ⟨hir, hgi⟩ := mem_filter.mp hi
  refine ⟨i, Nat.le_of_lt_succ (mem_range.mp hir), hgi, ?_⟩
  intro k hk hg
  exact hmin k (mem_filter.mpr ⟨mem_range.mpr (by omega), hg⟩)

/-- Bound every other term of the alternating sum for the chosen test. -/
theorem central_other_term {N w i k : ℕ} {G : ℝ[X]} {M : ℝ}
    (hi : i ≤ N) (hk : k ≤ N) (hne : k ≠ i) (hw : w ≤ centralRadius N i)
    (hM : 0 < M) (hval : |G.eval (k : ℝ)| ≤ M)
    (hmin : G.eval (k : ℝ) ≠ 0 → centralRadius N i ≤ centralRadius N k) :
    |(gridCoeff N k : ℝ) * (G * centralTest N w i).eval (k : ℝ)| ≤
      (N.choose i : ℝ) * (M * ((N : ℝ) + 1)) := by
  rw [abs_mul, gridCoeff_abs, eval_mul, abs_mul]
  by_cases hg : G.eval (k : ℝ) = 0
  · rw [hg, abs_zero, zero_mul, mul_zero]
    positivity
  have hr := hmin hg
  have hc : (N.choose k : ℝ) ≤ N.choose i := by
    exact_mod_cast central_choose_le hi hk hr
  refine mul_le_mul hc (mul_le_mul hval ?_ (abs_nonneg _) hM.le) (by positivity) (by positivity)
  rcases hr.lt_or_eq with hlt | heq
  · exact central_test_bound hk hw hlt
  · have href : k = N - i := by
      unfold centralRadius at heq
      omega
    rw [central_test_eval, href, sub_self, zero_mul, abs_zero]
    positivity

/-- A central interval of zeros forces polynomial vanishing when the grid
values are bounded and all nonzero values are separated from zero. -/
theorem central_rigidity {N w p : ℕ} {m M : ℝ} (hw : 0 < w) (hsize : 2 * p + w ≤ N)
    (hm : 0 < m) (hM : 0 < M) (hscale : M * ((N : ℝ) + 1) ^ 8 < m * (w : ℝ) ^ 9)
    {G : ℝ[X]} (hd : G.natDegree + 8 * w ≤ N)
    (hvals : ∀ k : ℕ, k ≤ N → |G.eval (k : ℝ)| ≤ M ∧
      (G.eval (k : ℝ) ≠ 0 → m ≤ |G.eval (k : ℝ)|))
    (hzero : ∀ k : ℕ, p ≤ k → k + p ≤ N → G.eval (k : ℝ) = 0) : G = 0 := by
  by_contra hne
  obtain ⟨i, hi, hgi, hmin⟩ := central_nearest (N := N) (by omega) hne
  have hr : w ≤ centralRadius N i := by
    have hout : ¬ (p ≤ i ∧ i + p ≤ N) := fun h => hgi (hzero i h.1 h.2)
    unfold centralRadius
    omega
  have hdeg : (G * centralTest N w i).natDegree < N := by
    refine natDegree_mul_le.trans_lt ?_
    have ht := central_test_degree N w i
    omega
  have hc : 0 < (N.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hsum := central_sum_bound hi
    (show 0 ≤ (N.choose i : ℝ) * (M * ((N : ℝ) + 1)) by positivity)
    (gridCoeff_annihilates hdeg)
    (fun k hk hki => central_other_term hi hk hki hr hM (hvals k hk).1 (hmin k hk))
  rw [abs_mul, gridCoeff_abs, eval_mul, abs_mul] at hsum
  have hlarge : M * ((N : ℝ) + 1) ^ 2 <
      |G.eval (i : ℝ)| * |(centralTest N w i).eval (i : ℝ)| := by
    refine (central_scale hscale).trans_le ?_
    exact (mul_le_mul_of_nonneg_left (central_test_lower hi (hw.trans_le hr)) hm.le).trans
      (mul_le_mul_of_nonneg_right ((hvals i hi).2 hgi) (abs_nonneg _))
  apply (not_lt_of_ge hsum)
  calc
    ((N : ℝ) + 1) * ((N.choose i : ℝ) * (M * ((N : ℝ) + 1))) =
        (N.choose i : ℝ) * (M * ((N : ℝ) + 1) ^ 2) := by ring
    _ < _ := mul_lt_mul_of_pos_left hlarge hc

end
end Goldbach
