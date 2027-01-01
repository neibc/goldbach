module

public import Goldbach.PrimeShell
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Prime supply for the multiplicative shell

The prime number theorem supplies arbitrarily many primes in every
fixed-ratio interval above a threshold. The threshold may depend on
both the required number and the ratio.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

/-- Scaling the argument by a positive constant rescales the limit of f(x)/x. -/
theorem scale_ratio_limit {f : ℝ → ℝ} {t a : ℝ} (ht : 0 < t)
    (h : Tendsto (fun x => f x / x) atTop (𝓝 a)) :
    Tendsto (fun x => f (t * x) / x) atTop (𝓝 (a * t)) := by
  have h' := (h.comp ((tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop ht)).mul_const t
  refine h'.congr' (Eventually.of_forall fun x => ?_)
  change f (t * x) / (t * x) * t = f (t * x) / x
  rw [mul_comm t x, ← div_div, div_mul_cancel₀ _ ht.ne']

/-- The Chebyshev weight of the interval eventually exceeds the maximum
possible contribution of any k primes in it. -/
theorem theta_interval_exceeds {t : ℝ} (ht : 1 < t) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (k : ℝ) * log (t * x) <
      Chebyshev.theta (t * x) - Chebyshev.theta x := by
  have ht₀ := zero_lt_one.trans ht
  have hθ := Chebyshev.tendsto_theta_div_atTop
  have hθ' := (scale_ratio_limit ht₀ hθ).sub hθ
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hl' := (scale_ratio_limit ht₀ hl).const_mul (k : ℝ)
  have hlim : (k : ℝ) * (0 * t) < 1 * t - 1 := by linarith
  filter_upwards [hl'.eventually_lt hθ' hlim, eventually_gt_atTop 0] with x h hx
  change (k : ℝ) * (log (t * x) / x) <
    Chebyshev.theta (t * x) / x - Chebyshev.theta x / x at h
  rw [← mul_div_assoc, ← sub_div, div_lt_div_iff_of_pos_right hx] at h
  exact h

theorem many_interval_primes {t : ℝ} (ht : 1 < t) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, k < (⌊t * x⌋₊.primesLE \ ⌊x⌋₊.primesLE).card := by
  filter_upwards [theta_interval_exceeds ht k, eventually_gt_atTop 1] with x h hx
  have hx₀ := zero_lt_one.trans hx
  have htx : x ≤ t * x := le_mul_of_one_le_left hx₀.le ht.le
  have hs : ⌊x⌋₊.primesLE ⊆ ⌊t * x⌋₊.primesLE :=
    Nat.primesLE_mono (Nat.floor_mono htx)
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
    ← sum_sdiff_eq_sub hs] at h
  have hu : ∀ p ∈ ⌊t * x⌋₊.primesLE \ ⌊x⌋₊.primesLE, log p ≤ log (t * x) := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    exact log_le_log (Nat.cast_pos.mpr hprime.pos) ((Nat.le_floor_iff (hx₀.le.trans htx)).mp hle)
  have hb := sum_le_card_nsmul _ _ _ hu
  rw [nsmul_eq_mul] at hb
  exact_mod_cast lt_of_mul_lt_mul_right (h.trans_le hb) (log_nonneg (hx.le.trans htx))

/-- A sufficiently large lower endpoint works for every larger scale and
every choice of the excluded primes. -/
theorem eventual_primeSupply (K : ℕ) {t : ℝ} (ht : 1 < t) :
    ∀ᶠ Y : ℝ in atTop, primeSupply K Y t := by
  obtain ⟨A, hA⟩ := (many_interval_primes ht (3 * K)).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop 0] with Y hY hY₀
  intro x hx E he
  obtain ⟨p, hp, hne⟩ := exists_mem_notMem_of_card_lt_card (he.trans_lt (hA x (hY.trans hx)))
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hu
  exact ⟨p, hprime, hne, lt_of_not_ge fun h =>
    hl (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hprime⟩), (Nat.le_floor_iff
      (mul_nonneg (zero_lt_one.trans ht).le (hY₀.trans hx))).mp hle⟩

/-- Choose the maximum dimension K, an interval ratio t, and an eventual
power threshold Y. The product bound permits K successive enlargements. -/
theorem supply_at_power_ratio {γ C : ℝ} (hC : 1 < C) (hg : 0 < γ) (hg' : γ < 1) :
    ∃ K : ℕ, 0 < K ∧ ∃ t : ℝ, 1 < t ∧ t ^ K ≤ C ∧
      ∀ᶠ X : ℝ in atTop, ∃ Y : ℝ, 2 ≤ Y ∧ X ^ γ < Y ^ K ∧ X ^ γ * Y ≤ X ∧
        primeSupply K Y t := by
  let u := (1 - γ) / 2
  have hu : 0 < u := by unfold u; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (γ / u)
  have hK₀ := (div_pos hg hu).trans hK
  have hKγ : γ < u * K := by rw [mul_comm]; exact (div_lt_iff₀ hu).mp hK
  let t : ℝ := C ^ (1 / (K : ℝ))
  have ht : 1 < t := one_lt_rpow hC (by positivity)
  have htK : t ^ K = C := by
    unfold t
    rw [← rpow_mul_natCast (zero_le_one.trans hC.le), div_mul_cancel₀ _ hK₀.ne', rpow_one]
  refine ⟨K, Nat.cast_pos.mp hK₀, t, ht, htK.le, ?_⟩
  filter_upwards [eventually_gt_atTop 1, (tendsto_rpow_atTop hu).eventually
    (eventually_ge_atTop 2), (tendsto_rpow_atTop hu).eventually
    (eventual_primeSupply K ht)] with X hX hY hs
  have hX₀ := zero_lt_one.trans hX
  refine ⟨X ^ u, hY, ?_, ?_, hs⟩
  · rw [← rpow_mul_natCast hX₀.le]
    exact rpow_lt_rpow_of_exponent_lt hX hKγ
  · have hgu : γ + u ≤ 1 := by unfold u; linarith
    rw [← rpow_add hX₀]
    exact (rpow_le_rpow_of_exponent_le hX.le hgu).trans_eq (rpow_one X)

theorem supply_at_power {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1) :
    ∃ K : ℕ, 0 < K ∧ ∃ t : ℝ, 1 < t ∧ t ^ K ≤ 2 ∧
      ∀ᶠ X : ℝ in atTop, ∃ Y : ℝ, 2 ≤ Y ∧ X ^ γ < Y ^ K ∧ X ^ γ * Y ≤ X ∧
        primeSupply K Y t := by
  exact supply_at_power_ratio (by norm_num) hg hg'

/-- Supply one more auxiliary prime than the number already specified.
The entire auxiliary set lies in the first multiplicative interval. -/
theorem extra_primes {K : ℕ} {Y t : ℝ} (hY : 2 ≤ Y) (ht : 1 < t)
    (hs : primeSupply K Y t) {I : Finset ℕ} (hi : I.card < K) :
    ∃ E : Finset ℕ, Disjoint I E ∧ E.card = I.card + 1 ∧ bigPrimes Y E ∧
      (∀ p ∈ E, (p : ℝ) ≤ t * Y) := by
  have hY₀ : 0 ≤ Y := by linarith
  have htY : 0 ≤ t * Y := mul_nonneg (zero_lt_one.trans ht).le hY₀
  let S := ⌊t * Y⌋₊.primesLE \ (⌊Y⌋₊.primesLE ∪ I)
  have hS : I.card + 1 ≤ S.card := by
    by_contra! h
    have hsize : (I ∪ S).card ≤ 3 * K := (card_union_le I S).trans (by omega)
    obtain ⟨p, hp, hne, hlo, hhi⟩ := hs Y le_rfl (I ∪ S) hsize
    have hpi : p ∉ I := fun h => hne (mem_union.mpr (Or.inl h))
    have hpY : p ∉ ⌊Y⌋₊.primesLE := fun h =>
      hlo.not_ge ((Nat.le_floor_iff hY₀).mp (Nat.mem_primesLE.mp h).1)
    exact hne (mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
      ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hhi, hp⟩, by simp [hpY, hpi]⟩)))
  obtain ⟨E, hE, hc⟩ := exists_subset_card_eq hS
  have hmem : ∀ p ∈ E, p ∉ I ∧ p.Prime ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ t * Y := by
    intro p hp
    obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp (hE hp)
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hu
    refine ⟨fun h => hn (mem_union.mpr (Or.inr h)), hprime, ?_, (Nat.le_floor_iff htY).mp hle⟩
    exact lt_of_not_ge fun h =>
      hn (mem_union.mpr (Or.inl (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hprime⟩)))
  exact ⟨E, disjoint_right.mpr (fun {_} hp => (hmem _ hp).1), hc,
    fun p hp => ⟨(hmem p hp).2.1, (hmem p hp).2.2.1⟩, fun p hp => (hmem p hp).2.2.2⟩

end
end Goldbach
