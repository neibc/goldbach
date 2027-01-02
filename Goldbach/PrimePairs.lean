module

public import Goldbach.CriticalScale

/-!
# Pairing two intervals of prime factors

Write z = A t. Opposite intervals lie on either side of z.
Every cross product from a pair lies strictly above z²/r² and at
most z². Picking one side of each pair always gives disjoint sets.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

def lowerBand (A r t : ℝ) (i : ℕ) :=
  primeSlice (A/r^(i+2)*t) (A/r^(i+1)*t)

def upperBand (A r t : ℝ) (i : ℕ) :=
  primeSlice (A*r^i*t) (A*r^(i+1)*t)

def chosenBand (A r t : ℝ) (J : Finset ℕ) (i : ℕ) :=
  if i ∈ J then lowerBand A r t i else upperBand A r t i

def chosenPrimes (A r t : ℝ) (k : ℕ) (J : Finset ℕ) :=
  (range k).biUnion (chosenBand A r t J)

theorem band_separation {A r t : ℝ} (ha : 0 < A) (hr : 1 < r) (ht : 0 < t)
    {i j p q : ℕ} (hp : p ∈ lowerBand A r t i) (hq : q ∈ upperBand A r t j) : p < q := by
  have hb := (mem_primeSlice.mp hp).2.2
  have hc := (mem_primeSlice.mp hq).2.1
  have hl := div_le_self ha.le (one_le_pow₀ hr.le (n := i+1))
  have hu := le_mul_of_one_le_right ha.le (one_le_pow₀ hr.le (n := j))
  exact_mod_cast hb.trans_lt ((mul_le_mul_of_nonneg_right (hl.trans hu) ht.le).trans_lt hc)

theorem chosenBand_disjoint {A r t : ℝ} (ha : 0 < A) (hr : 1 < r) (ht : 0 < t)
    (J : Finset ℕ) {i j : ℕ} (hij : i < j) :
    Disjoint (chosenBand A r t J i) (chosenBand A r t J j) := by
  have hr₀ := zero_lt_one.trans hr
  rw [disjoint_left]
  intro p hp hq
  unfold chosenBand at hp hq
  split at hp <;> split at hq
  · have he := pow_le_pow_right₀ hr.le (show i+2 ≤ j+1 by omega)
    exact (mem_primeSlice.mp hp).2.1.not_ge ((mem_primeSlice.mp hq).2.2.trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ha.le (by positivity) he) ht.le))
  · exact lt_irrefl _ (band_separation ha hr ht hp hq)
  · exact lt_irrefl _ (band_separation ha hr ht hq hp)
  · have he := pow_le_pow_right₀ hr.le (show i+1 ≤ j by omega)
    exact (mem_primeSlice.mp hq).2.1.not_ge ((mem_primeSlice.mp hp).2.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha.le) ht.le))

theorem paired_range {A r t : ℝ} (ha : 0 < A) (hr : 1 < r) (ht : 0 < t)
    {i p q : ℕ} (hp : p ∈ lowerBand A r t i) (hq : q ∈ upperBand A r t i) :
    (A^2 / r^2)*t^2 < (p : ℝ)*q ∧ (p : ℝ)*q ≤ A^2*t^2 := by
  have hr₀ := zero_lt_one.trans hr
  obtain ⟨pp,pl,pu⟩ := mem_primeSlice.mp hp
  obtain ⟨pq,ql,qu⟩ := mem_primeSlice.mp hq
  constructor
  · refine lt_of_eq_of_lt ?_ (mul_lt_mul
      pl ql.le (by positivity) (Nat.cast_nonneg p))
    rw [pow_add]
    field_simp
  · refine le_trans (mul_le_mul pu qu (Nat.cast_nonneg _) (by positivity)) ?_
    apply le_of_eq
    field_simp

theorem silent_pair {X Z : ℝ} {d p q : ℕ} (ho : Odd d)
    (hs : Squarefree d) (hz : silent X Z d) (hp : p.Prime) (hq : q.Prime)
    (hp₂ : 2 < p) (hneq : p < q)
    (hl : X < d * ((p : ℝ) * q)) (hu : d * ((p : ℝ) * q) ≤ Z) :
    p ∣ d ∨ q ∣ d := by
  by_contra! h
  have hco : d.Coprime (p*q) := Nat.coprime_mul_iff_right.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr h.1).symm,(hq.coprime_iff_not_dvd.mpr h.2).symm⟩
  have hco' := (Nat.coprime_primes hp hq).mpr hneq.ne
  apply hz (d*(p*q)) _ (dvd_mul_right ..)
  rw [mem_shellRows,Nat.cast_mul,Nat.cast_mul]
  have hpo := hp.odd_of_ne_two hp₂.ne'
  have hqo := hq.odd_of_ne_two (hp₂.trans hneq).ne'
  have hf := (Nat.squarefree_mul hco').mpr ⟨hp.squarefree,hq.squarefree⟩
  exact ⟨hl,hu,ho.mul (hpo.mul hqo),(Nat.squarefree_mul hco).mpr ⟨hs,hf⟩⟩

theorem bands_bounded {A r : ℝ} (ha : 0 < A) (hr : 1 < r) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ i ∈ range k, ∀ p ∈ lowerBand A r t i ∪ upperBand A r t i,
      p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ t^2 := by
  have hr₀ := zero_lt_one.trans hr
  rw [Finset.eventually_all]
  intro i _
  have hA (j : ℕ) : 0 < A/r^j := by positivity
  have hB (j : ℕ) : 0 < A*r^j := by positivity
  filter_upwards [(tendsto_id.const_mul_atTop (hA (i+2))).eventually (eventually_ge_atTop 2),
    (tendsto_id.const_mul_atTop (hB i)).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (A/r^(i+1)), eventually_ge_atTop (A*r^(i+1)),
    eventually_gt_atTop 0] with t hl hu hl' hu' ht
  intro p hp
  rw [sq]
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨h,h₁,h₂⟩ := mem_primeSlice.mp hp
    exact ⟨h,by exact_mod_cast hl.trans_lt h₁,
      h₂.trans (mul_le_mul_of_nonneg_right hl' ht.le)⟩
  obtain ⟨h,h₁,h₂⟩ := mem_primeSlice.mp hp
  exact ⟨h,by exact_mod_cast hu.trans_lt h₁,
    h₂.trans (mul_le_mul_of_nonneg_right hu' ht.le)⟩

theorem mem_chosen_bounds {A r t : ℝ} {k : ℕ} {J : Finset ℕ}
    (h : ∀ i ∈ range k, ∀ p ∈ lowerBand A r t i ∪ upperBand A r t i,
      p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ t^2)
    {p : ℕ} (hp : p ∈ chosenPrimes A r t k J) :
    p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ t^2 := by
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hp
  apply h i hi p
  unfold chosenBand at hm
  split at hm
  · exact mem_union_left _ hm
  exact mem_union_right _ hm

theorem band_choice {A r t X : ℝ} {k d : ℕ}
    (ha : 0 < A) (hr : 1 < r) (ht : 0 < t) (hd : 0 < d)
    (ho : Odd d) (hs : Squarefree d) (hz : silent X (A^2*X) d)
    (hlo : t^2 ≤ X/d) (hhi : X/d ≤ (A^2/r^2)*t^2)
    (h : ∀ i ∈ range k, ∀ p ∈ lowerBand A r t i ∪ upperBand A r t i,
      p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ t^2) :
    ∃ J ∈ (range k).powerset, ∀ p ∈ chosenPrimes A r t k J, p ∣ d := by
  let J := (range k).filter (fun i => ∀ p ∈ lowerBand A r t i, p ∣ d)
  refine ⟨J,mem_powerset.mpr (filter_subset ..),?_⟩
  intro q hq
  obtain ⟨i,hi,hiq⟩ := mem_biUnion.mp hq
  unfold chosenBand at hiq
  split at hiq
  · rename_i hJ
    exact (mem_filter.mp hJ).2 q hiq
  rename_i hJ
  have hn : ¬∀ p ∈ lowerBand A r t i, p ∣ d := fun h' => hJ (mem_filter.mpr ⟨hi,h'⟩)
  push Not at hn
  obtain ⟨p,hp,hn⟩ := hn
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨h₁,h₂⟩ := paired_range ha hr ht hp hiq
  have hxu := (div_lt_iff₀ hd₀).mp (hhi.trans_lt h₁)
  rw [mul_comm] at hxu
  have hxt := (le_div_iff₀ hd₀).mp hlo
  have hxv : d * ((p : ℝ)*q) ≤ A^2 * X := by
    calc
      _ ≤ d * (A^2 * t^2) := mul_le_mul_of_nonneg_left h₂ hd₀.le
      _ = A^2 * (t^2 * d) := by ring
      _ ≤ A^2 * X := mul_le_mul_of_nonneg_left hxt (sq_nonneg _)
  have h₃ := h i hi p (mem_union_left _ hp)
  have h₄ := h i hi q (mem_union_right _ hiq)
  exact (silent_pair ho hs hz h₃.1 h₄.1 h₃.2.1
    (band_separation ha hr ht hp hiq) hxu hxv).resolve_left hn

end
end Goldbach
