module

public import Goldbach.SiftInterval
public import Mathlib.Analysis.PSeries

/-!
# Squarefree completions of a blocking product

Remove large squares and primes in the prescribed interval after
excluding all primes through z. Only a vanishing upper density of
primes is needed in these bounds.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

def completionBans (z u v b : ℝ) : Finset ℕ :=
  primeSlice u v ∪ (primeSlice z (√b)).image (fun p => p*p)

def completions (z u v a b : ℝ) : Finset ℕ :=
  sift (⌊z⌋₊.primesLE ∪ completionBans z u v b) a b

theorem primesThrough_bound {v : ℝ} (hv : 0 ≤ v) :
    (⌊v⌋₊.primesLE.card : ℝ) ≤ v := by
  have h : ⌊v⌋₊.primesLE ⊆ Icc 1 ⌊v⌋₊ := by
    intro p hp
    obtain ⟨hl,ht⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨ht.pos,hl⟩
  have hc := card_le_card h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hv)

theorem primesThrough_sparse {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v : ℝ in atTop, (⌊v⌋₊.primesLE.card : ℝ) ≤ ε * v := by
  filter_upwards [Chebyshev.eventually_primeCounting_le zero_lt_one,
    eventually_gt_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop
      ((log 4 + 1)/ε))] with v hc hv hl
  rw [Nat.primesLE_card_eq_primeCounting]
  apply hc.trans
  rw [div_le_iff₀ (log_pos hv)]
  have h₁ := (div_le_iff₀ he).mp hl
  nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ v by linarith)]

theorem primeSlice_card_le {u v : ℝ} :
    (primeSlice u v).card ≤ ⌊v⌋₊.primesLE.card :=
  card_le_card sdiff_subset

theorem completionBans_card {z u v b : ℝ} (hv : 0 ≤ v) :
    ((completionBans z u v b).card : ℝ) ≤ v + √b := by
  refine (Nat.cast_le.mpr (card_union_le ..)).trans ?_
  rw [Nat.cast_add]
  exact add_le_add ((Nat.cast_le.mpr primeSlice_card_le).trans (primesThrough_bound hv))
    ((Nat.cast_le.mpr (card_image_le.trans primeSlice_card_le)).trans
      (primesThrough_bound (sqrt_nonneg _)))

theorem completionBans_sum {z u v b : ℝ} (hz : 4 ≤ z) (hzu : z ≤ u)
    (hs : (⌊v⌋₊.primesLE.card : ℝ) ≤ u/4) :
    ∑ m ∈ completionBans z u v b, 1 / (m : ℝ) ≤ 1 / 2 := by
  have hu : 0 < u := by linarith
  have h₁ : ∑ m ∈ primeSlice u v, 1 / (m : ℝ) ≤ 1 / 4 := by
    refine (sum_le_card_nsmul _ _ (1/u) (fun m hm =>
      one_div_le_one_div_of_le hu (mem_primeSlice.mp hm).2.1.le)).trans ?_
    rw [nsmul_eq_mul,mul_one_div,div_le_iff₀ hu]
    have hc := (Nat.cast_le.mpr (primeSlice_card_le (u := u))).trans hs
    linarith
  let Q := (primeSlice z (√b)).image (fun p => p*p)
  have h₂ : ∑ m ∈ Q, 1 / (m : ℝ) ≤ 1 / 4 := by
    unfold Q
    rw [sum_image (show Set.InjOn (fun p : ℕ => p*p) ↑(primeSlice z (√b)) from
      fun _ _ _ _ h => Nat.mul_self_inj.mp h)]
    have hterm (p : ℕ) : 1 / ((p*p : ℕ) : ℝ) = ((p : ℝ)^2)⁻¹ := by
      rw [Nat.cast_mul,sq,one_div]
    simp_rw [hterm]
    have hsub : primeSlice z (√b) ⊆ Ioc 4 (max 4 ⌊√b⌋₊) := by
      intro p hp
      obtain ⟨_,hl,ht⟩ := mem_primeSlice.mp hp
      exact mem_Ioc.mpr ⟨by exact_mod_cast hz.trans_lt hl,
        (Nat.le_floor ht).trans (le_max_right ..)⟩
    have hsum : (∑ i ∈ Ioc 4 (max 4 ⌊√b⌋₊), ((i : ℝ)^2)⁻¹) ≤ 1 / 4 := by
      apply (sum_Ioc_inv_sq_le_sub (by decide) (le_max_left ..)).trans
      norm_num
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hsum
  have h₃ := sum_union_inter (s₁ := primeSlice u v) (s₂ := Q) (f := fun m => 1/(m:ℝ))
  have h₄ : 0 ≤ ∑ m ∈ primeSlice u v ∩ Q, 1/(m:ℝ) := sum_nonneg (by intros; positivity)
  change (∑ m ∈ primeSlice u v ∪ Q, 1/(m:ℝ)) ≤ _
  exact (le_add_of_nonneg_right h₄).trans
    (h₃.le.trans ((add_le_add h₁ h₂).trans (by norm_num)))

theorem completionBans_rough {z u v b : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) :
    ∀ m ∈ completionBans z u v b, 0 < m ∧ ∀ p ∈ ⌊z⌋₊.primesLE, ¬p ∣ m := by
  have hpq (q : ℕ) (hq : q.Prime) (ht : z < (q : ℝ)) (p : ℕ)
      (hp : p ∈ ⌊z⌋₊.primesLE) : ¬p ∣ q := by
    obtain ⟨hl,hs⟩ := Nat.mem_primesLE.mp hp
    rintro h
    have he := (Nat.dvd_prime hq).mp h
    rcases he with he | rfl
    · exact hs.ne_one he
    exact ht.not_ge ((Nat.le_floor_iff hz).mp hl)
  intro m hm
  rcases mem_union.mp hm with h | h
  · obtain ⟨hp,hl,_⟩ := mem_primeSlice.mp h
    exact ⟨hp.pos,hpq _ hp (hzu.trans_lt hl)⟩
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  obtain ⟨hq,ht,_⟩ := mem_primeSlice.mp hq
  refine ⟨Nat.mul_pos hq.pos hq.pos,?_⟩
  intro p hp hd
  have hh := hpq q hq ht p hp
  exact ((Nat.mem_primesLE.mp hp).2.dvd_mul.mp hd).elim hh hh

theorem completions_properties {z u v a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 2 ≤ z) (hn : n ∈ completions z u v a b) :
    a < (n : ℝ) ∧ (n : ℝ) ≤ b ∧ Odd n ∧ Squarefree n ∧
      ∀ p ∈ primeSlice u v ∪ primeSlice 2 z, ¬p ∣ n := by
  obtain ⟨hl,ht,hbans⟩ := (mem_sift ha hb).mp hn
  have hsmall (p : ℕ) (hp : p.Prime) (h : (p : ℝ) ≤ z) : ¬p ∣ n :=
    hbans p (mem_union_left _ (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,hp⟩))
  have hlarge (p : ℕ) (hp : p ∈ primeSlice u v) : ¬p ∣ n :=
    hbans p (mem_union_right _ (mem_union_left _ hp))
  have ho := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp
    (hsmall 2 Nat.prime_two (by simpa using hz)))
  refine ⟨hl,ht,ho,Nat.squarefree_iff_prime_squarefree.mpr ?_,?_⟩
  · intro p hp hd
    by_cases h : (p : ℝ) ≤ z
    · exact hsmall p hp h (dvd_trans (dvd_mul_right ..) hd)
    have hpos : 0 < n := Nat.cast_pos.mp (ha.trans_lt hl)
    have hv := (Nat.cast_le.mpr (Nat.le_of_dvd hpos hd)).trans ht
    rw [Nat.cast_mul, ← sq] at hv
    have hm := mem_primeSlice.mpr ⟨hp,lt_of_not_ge h,le_sqrt_of_sq_le hv⟩
    exact hbans _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hm))) hd
  intro p hp
  rcases mem_union.mp hp with h | h
  · exact hlarge p h
  obtain ⟨hp,_,h⟩ := mem_primeSlice.mp h
  exact hsmall p hp h

theorem completions_count {z u v a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hz : 4 ≤ z) (hzu : z ≤ u) (hv : 0 ≤ v)
    (hs : (⌊v⌋₊.primesLE.card : ℝ) ≤ u/4) :
    (b-a) / (2 * (2 : ℝ)^⌊z⌋₊.primesLE.card) - (v + √b + 1) * 2^⌊z⌋₊.primesLE.card ≤
      ((completions z u v a b).card : ℝ) := by
  have he := sift_union_lower (S := ⌊z⌋₊.primesLE) (fun _ h => (Nat.mem_primesLE.mp h).2)
    ha hab (completionBans_rough (by linarith) hzu) (completionBans_sum (b := b) hz hzu hs)
  apply le_trans _ he
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (add_le_add_left (completionBans_card hv) _) (by positivity)) _

end
end Goldbach
