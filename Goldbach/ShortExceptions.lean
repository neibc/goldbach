module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# From a dyadic exception count to a reciprocal tail

The input counts only strict interior points of (N,2N).
A separate geometric term pays for the missing endpoints.
-/

@[expose] public section

open Finset Filter Real Topology
open scoped Classical
namespace Goldbach
noncomputable section

/-- An exceptional set may have order N / log² N on each interval. -/
def sparseExceptions (E : ℕ → Prop) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N : ℕ in atTop,
    (((Ioo N (2*N)).filter E).card : ℝ) ≤ A * N / (log N)^2

def reciprocalTail (E : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ S : Finset ℕ, (∀ n ∈ S, M < n ∧ E n) →
    (∑ n ∈ S, 1/(n : ℝ)) < ε

theorem dyadic_interior_card {A : ℝ} {E : ℕ → Prop} {S : Finset ℕ}
    (he : ∀ n ∈ S, 0 < n ∧ E n) (k : ℕ)
    (h : (((Ioo (2^k) (2*2^k)).filter E).card : ℝ) ≤
      A * ((2^k : ℕ) : ℝ) / log ((2^k : ℕ) : ℝ)^2) :
    (∑ n ∈ S with n.log2 = k, 1/(n : ℝ)) ≤
      (1/2 : ℝ)^k + (A/(log 2)^2)*(1/(k : ℝ)^2) := by
  let U := S.filter fun n => n.log2 = k
  let V := (Ioo (2^k) (2*2^k)).filter E
  have hsub : U ⊆ insert (2^k) V := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    obtain ⟨hn₀,hnE⟩ := he n h₁
    have hl := Nat.log2_self_le hn₀.ne'
    have hr := Nat.lt_log2_self (n := n)
    rw [h₂] at hl
    rw [h₂,pow_succ'] at hr
    rcases hl.eq_or_lt with heq | hlt
    · exact mem_insert.mpr (Or.inl heq.symm)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hlt,hr⟩,hnE⟩))
  have hcard : (U.card : ℝ) ≤ (V.card : ℝ) + 1 := by
    exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
  have hle : ∀ n ∈ U, 1/(n : ℝ) ≤ 1/(2:ℝ)^k := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have hl := Nat.log2_self_le (he n h₁).1.ne'
    rw [h₂] at hl
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl)
  have hs := sum_le_card_nsmul _ _ _ hle
  rw [nsmul_eq_mul] at hs
  push_cast at h
  rw [Real.log_pow] at h
  refine hs.trans ((mul_le_mul_of_nonneg_right (hcard.trans (add_le_add_left h 1))
    (by positivity)).trans ?_)
  rw [add_mul,one_mul,add_comm, one_div,← inv_pow,← one_div,mul_pow]
  apply le_of_eq
  congr 1
  field_simp
  rw [mul_assoc A,← mul_pow]
  norm_num

/-- Arbitrarily small total reciprocal weight on every sufficiently late
finite set of exceptions, with no bound required on its largest member. -/
theorem reciprocalTail_of_sparse {E : ℕ → Prop} (h : sparseExceptions E) :
    reciprocalTail E := by
  obtain ⟨A,_,hA⟩ := h
  obtain ⟨N,hN⟩ := hA.exists_forall_of_atTop
  intro ε hε
  let F := fun k : ℕ => (1/2 : ℝ)^k + (A/(log 2)^2)*(1/(k : ℝ)^2)
  have hF : Summable F :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).add
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _)
  obtain ⟨T,hT⟩ := summable_iff_vanishing.mp hF (Set.Iio ε) (gt_mem_nhds hε)
  obtain ⟨K,hK⟩ := T.exists_nat_subset_range
  refine ⟨2^(K+N),?_⟩
  intro S hs
  let U := S.image Nat.log2
  have hbig : ∀ i ∈ U, K+N ≤ i := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact (Nat.le_log2 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (hs n hn).1))).mpr
      (hs n hn).1.le
  have hdis : Disjoint U T := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    have := mem_range.mp (hK hi')
    have := hbig i hi
    omega
  have hsum : ∑ i ∈ U, F i < ε := hT U hdis
  rw [← sum_fiberwise_of_maps_to (s := S) (t := U) (g := Nat.log2)
    (fun n hn => mem_image_of_mem _ hn)]
  apply lt_of_le_of_lt _ hsum
  apply sum_le_sum
  intro k hk
  have hlo : N ≤ 2^k :=
    (le_trans (Nat.le_add_left N K) (hbig k hk)).trans (Nat.lt_two_pow_self (n := k)).le
  exact dyadic_interior_card
    (fun n hn => ⟨lt_of_le_of_lt (Nat.zero_le _) (hs n hn).1,(hs n hn).2⟩) k (hN _ hlo)

end
end Goldbach
