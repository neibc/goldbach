module

public import Goldbach.PowerInverse

/-!
# Zero columns of the divisibility matrix

The product of the primes in one interval is forced by a zero column.
Including an additional set of small odd primes also blocks all composite
multipliers. All products here are products of distinct primes.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

/-- The column indexed by d vanishes at every odd squarefree row. -/
def silent (X Z : ℝ) (d : ℕ) : Prop :=
  ∀ n ∈ shellRows X Z, ¬d ∣ n

/-- The zero columns among odd squarefree indices through the real cutoff D. -/
def zeroColumns (X Z D : ℝ) : Finset ℕ := by
  classical
  exact (Icc 1 ⌊D⌋₊).filter fun d => Odd d ∧ Squarefree d ∧ silent X Z d

theorem mem_zeroColumns {X Z D : ℝ} {d : ℕ} :
    d ∈ zeroColumns X Z D ↔
      1 ≤ d ∧ (d : ℝ) ≤ D ∧ Odd d ∧ Squarefree d ∧ silent X Z d := by
  classical
  rw [zeroColumns, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hd,hle⟩,h⟩
    refine ⟨hd,?_,h⟩
    have hD : 0 ≤ D := by
      by_contra! hn
      rw [Nat.floor_of_nonpos hn.le] at hle
      omega
    exact (Nat.le_floor_iff hD).mp hle
  · rintro ⟨hd,hle,h⟩
    exact ⟨⟨hd,Nat.le_floor hle⟩,h⟩

/-- A zero column obstructs even a single row of an integer left inverse. -/
theorem silent_no_unit {X Z : ℝ} {d : ℕ} (h : silent X Z d) (v : ℕ → ℤ) :
    (∑ n ∈ shellRows X Z with d ∣ n, v n) ≠ 1 := by
  have he : (shellRows X Z).filter (fun n => d ∣ n) = ∅ := by
    ext n
    simp only [mem_filter, notMem_empty, iff_false]
    exact fun hn => h n hn.1 hn.2
  rw [he, sum_empty]
  exact zero_ne_one

def primeSlice (u v : ℝ) : Finset ℕ :=
  ⌊v⌋₊.primesLE \ ⌊u⌋₊.primesLE

theorem mem_primeSlice {u v : ℝ} {p : ℕ} :
    p ∈ primeSlice u v ↔ p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v := by
  rw [primeSlice, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpv,hp⟩,hu⟩
    have hv : 0 ≤ v := by
      by_contra! hn
      rw [Nat.floor_of_nonpos hn.le] at hpv
      exact hp.pos.not_ge hpv
    exact ⟨hp, lt_of_not_ge fun h => hu ⟨Nat.le_floor h,hp⟩, (Nat.le_floor_iff hv).mp hpv⟩
  · rintro ⟨hp,hu,hv⟩
    refine ⟨⟨Nat.le_floor hv,hp⟩,fun h => ?_⟩
    by_cases hu₀ : 0 ≤ u
    · exact hu.not_ge ((Nat.le_floor_iff hu₀).mp h.1)
    · have := h.1
      rw [Nat.floor_of_nonpos (not_le.mp hu₀).le] at this
      exact hp.pos.not_ge this

theorem primeSlice_log {u v : ℝ} (h : u ≤ v) :
    (∑ p ∈ primeSlice u v, log (p : ℝ)) = Chebyshev.theta v - Chebyshev.theta u := by
  rw [primeSlice, Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
      sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono h))]

theorem log_prime_product {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, log (p : ℝ) := by
  rw [Nat.cast_prod, log_prod]
  exact fun p h => (Nat.cast_pos.mpr (hp p h).pos).ne'

/-- All prime multipliers in an interior interval must divide a missing column. -/
theorem silent_forces_primes {X Z u v : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (ho : Odd d) (hs : Squarefree d) (hz : silent X Z d)
    (hu : 2 ≤ u) (hx : X ≤ d * u) (hv : d * v ≤ Z) :
    (∏ p ∈ primeSlice u v, p) ∣ d := by
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb : primeSlice u v ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hp,h₁,h₂⟩ := mem_primeSlice.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,Nat.ne_of_gt hd⟩
    by_contra hn
    have hc : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hn).symm
    have hopp : Odd p := hp.odd_of_ne_two (by
      have := hu.trans_lt h₁
      exact ne_of_gt (by exact_mod_cast this))
    apply hz (d*p) _ (dvd_mul_right _ _)
    rw [mem_shellRows, Nat.cast_mul]
    exact ⟨hx.trans_lt (mul_lt_mul_of_pos_left h₁ hd₀),
      (mul_le_mul_of_nonneg_left h₂ hd₀.le).trans hv, ho.mul hopp,
      (Nat.squarefree_mul hc).mpr ⟨hs,hp.squarefree⟩⟩
  have ht := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hb
  rwa [Nat.prod_primeFactors_of_squarefree hs] at ht

/-- If d contains the primes in (u,v] as well as the odd primes up to z
and z² ≥ v, every candidate multiplier in (u,v] shares a prime with d. -/
theorem silent_of_cover {X Z u v z : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hu : 2 ≤ u) (hx : d * u ≤ X) (hv : Z ≤ d * v)
    (hz : 0 ≤ z) (hs : v ≤ z ^ 2)
    (hpr : ∀ p ∈ primeSlice u v ∪ primeSlice 2 z, p ∣ d) :
    silent X Z d := by
  rintro n hn ⟨m,rfl⟩
  obtain ⟨ha,hb,ho,hf⟩ := mem_shellRows.mp hn
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Nat.cast_mul] at ha hb
  have hmu : u < (m : ℝ) :=
    lt_of_mul_lt_mul_left (hx.trans_lt ha) hd₀.le
  have hmv : (m : ℝ) ≤ v :=
    le_of_mul_le_mul_left (hb.trans hv) hd₀
  have hm : 2 < m := by exact_mod_cast hu.trans_lt hmu
  have hco := Nat.coprime_of_squarefree_mul hf
  have bad : ∀ p ∈ primeSlice u v ∪ primeSlice 2 z, p.Prime → p ∣ m → False := by
    intro p hp hpp hpm
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpp,hpr p hp,hpm⟩ hco
  by_cases hmp : m.Prime
  · exact bad m (mem_union_left _ (mem_primeSlice.mpr ⟨hmp,hmu,hmv⟩)) hmp dvd_rfl
  · have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have hop := ho.of_dvd_nat ((Nat.minFac_dvd m).trans (dvd_mul_left m d))
    have hp₂ : 2 < m.minFac := by
      have h₂ := hp.two_le
      obtain ⟨i,hi⟩ := hop
      omega
    have hmz : (m.minFac : ℝ) ≤ z := by
      have hsq : (m.minFac : ℝ)^2 ≤ (m : ℝ) := by
        exact_mod_cast Nat.minFac_sq_le_self (by omega : 0 < m) hmp
      nlinarith [hsq.trans (hmv.trans hs)]
    exact bad _ (mem_union_right _ (mem_primeSlice.mpr ⟨hp,by exact_mod_cast hp₂,hmz⟩))
      hp (Nat.minFac_dvd m)

end
end Goldbach
