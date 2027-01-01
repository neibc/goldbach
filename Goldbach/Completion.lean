module

public import Goldbach.IndicatorData
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Completing small squarefree integers by a prime

Use the prime number theorem on the real intervals (X / m, 2X / m].
For m at most the square root of X, the added prime is strictly larger
than m and the divisor cutoff. Its product with m determines both factors.
-/

@[expose] public section

open Finset Filter Real Topology
open scoped Classical
namespace Goldbach
noncomputable section

def completionPrimes (y : ℝ) : Finset ℕ :=
  ⌊2 * y⌋₊.primesLE \ ⌊y⌋₊.primesLE

theorem mem_completionPrimes {y : ℝ} (hy : 0 < y) {q : ℕ} :
    q ∈ completionPrimes y ↔ q.Prime ∧ y < q ∧ (q : ℝ) ≤ 2 * y := by
  rw [completionPrimes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE,
    Nat.le_floor_iff (by positivity : 0 ≤ 2 * y), Nat.le_floor_iff hy.le]
  constructor
  · rintro ⟨⟨hu, hp⟩, hn⟩
    exact ⟨hp, lt_of_not_ge fun h => hn ⟨h, hp⟩, hu⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨hu, hp⟩, fun h => hl.not_ge h.1⟩

theorem completion_prime_sum :
    ∀ᶠ y : ℝ in atTop, y / 2 ≤ ∑ q ∈ completionPrimes y, log q := by
  have ht : Tendsto (fun y : ℝ => Chebyshev.theta (2 * y) / y) atTop (𝓝 2) := by
    have h₂ : 0 < (2 : ℝ) := by norm_num
    have h := (Chebyshev.tendsto_theta_div_atTop.comp
      ((tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop h₂)).mul_const 2
    rw [one_mul] at h
    refine h.congr' (Eventually.of_forall fun y => ?_)
    change Chebyshev.theta (2 * y) / (2 * y) * 2 = Chebyshev.theta (2 * y) / y
    rw [mul_comm (2 : ℝ) y, ← div_div, div_mul_cancel₀ _ h₂.ne']
  filter_upwards [(ht.sub Chebyshev.tendsto_theta_div_atTop).eventually_const_lt
    (show (1 : ℝ) / 2 < 2 - 1 by norm_num), eventually_gt_atTop 0] with y h hy
  change 1 / 2 < Chebyshev.theta (2 * y) / y - Chebyshev.theta y / y at h
  have hs : ⌊y⌋₊.primesLE ⊆ ⌊2 * y⌋₊.primesLE :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith : y ≤ 2 * y))
  rw [← sub_div, lt_div_iff₀ hy, Chebyshev.theta_eq_sum_primesLE,
    Chebyshev.theta_eq_sum_primesLE, ← sum_sdiff (f := fun q : ℕ => log q) hs,
    add_sub_cancel_right] at h
  unfold completionPrimes
  linarith only [h]

theorem completion_scale {X : ℝ} (hx : 0 < X) {m : ℕ} (hm : m ∈ smallFree X) :
    √X ≤ X / m ∧ X / m ≤ X := by
  obtain ⟨hm1, hmx, _⟩ := mem_smallFree.mp hm
  have hm1' : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm0 : 0 < (m : ℝ) := zero_lt_one.trans_le hm1'
  refine ⟨(le_div_iff₀ hm0).mpr ?_, div_le_self hx.le hm1'⟩
  exact (mul_le_mul_of_nonneg_left hmx (sqrt_nonneg X)).trans_eq (mul_self_sqrt hx.le)

/-- The same lower bound works for every small factor of the block. -/
theorem completion_count :
    ∀ᶠ X : ℝ in atTop, ∀ m ∈ smallFree X,
      (1 : ℝ) / 4 / m ≤ log X / X * (completionPrimes (X / m)).card := by
  obtain ⟨A, hA⟩ := completion_prime_sum.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    tendsto_sqrt_atTop.eventually (eventually_ge_atTop A)] with X hx ha
  intro m hm
  have hx0 : 0 < X := by linarith
  obtain ⟨hlo, hhi⟩ := completion_scale hx0 hm
  have hy : 0 < X / m := (sqrt_pos.mpr hx0).trans_le hlo
  have hu : ∀ q ∈ completionPrimes (X / m), log q ≤ 2 * log X := by
    intro q hq
    obtain ⟨hp, _, hupper⟩ := (mem_completionPrimes hy).mp hq
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast hp.pos
    have hqx : (q : ℝ) ≤ X ^ 2 := by nlinarith
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log hq0 hqx
  have hs := sum_le_card_nsmul _ _ _ hu
  rw [nsmul_eq_mul] at hs
  have hc := (hA _ (ha.trans hlo)).trans hs
  rw [div_mul_eq_mul_div, le_div_iff₀ hx0, show (1 : ℝ) / 4 / m * X = X / m / 4 by ring]
  linarith only [hc]

theorem completion_facts {X : ℝ} (hx : 4 ≤ X) {m q : ℕ}
    (hm : m ∈ smallFree X) (hq : q ∈ completionPrimes (X / m)) :
    q.Prime ∧ √X < (q : ℝ) ∧ m < q ∧ m * q ∈ oddFree X := by
  have hx0 : 0 < X := by linarith
  obtain ⟨hm1, hmx, hmo, hms⟩ := mem_smallFree.mp hm
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm1)
  obtain ⟨hp, hlo, hhi⟩ := (mem_completionPrimes (div_pos hx0 hm0)).mp hq
  have hs : √X < (q : ℝ) := (completion_scale hx0 hm).1.trans_lt hlo
  have hmq : m < q := by exact_mod_cast hmx.trans_lt hs
  have hq2 : 2 < q := by
    have hroot : 2 ≤ √X := (Real.le_sqrt' (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    exact_mod_cast hroot.trans_lt hs
  have hc : m.Coprime q :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm1 hmq)).symm
  refine ⟨hp, hs, hmq, (mem_oddFree hx0).mpr ⟨?_, ?_, hmo.mul (hp.odd_of_ne_two hq2.ne'),
    (Nat.squarefree_mul hc).mpr ⟨hms, hp.prime.squarefree⟩⟩⟩
  · rw [Nat.cast_mul, mul_comm]
    exact (div_lt_iff₀ hm0).mp hlo
  · rw [Nat.cast_mul, mul_comm]
    rw [← mul_div_assoc] at hhi
    exact (le_div_iff₀ hm0).mp hhi

theorem completion_divisorSum (c : ℕ → ℝ) {m D q : ℕ} (hq : q.Prime) (hd : D < q) :
    divisorSum c D (m * q) = divisorSum c D m := by
  unfold divisorSum
  refine sum_congr rfl ?_
  intro d h
  obtain ⟨hd1, hdD⟩ := mem_Icc.mp h
  have hc : d.Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd1 (hdD.trans_lt hd))).symm
  simp only [hc.dvd_mul_right]

/-- The larger prime can be recovered from a product even if the smaller
factor is composite. -/
theorem completion_inj {X : ℝ} (hx : 4 ≤ X) {S : Finset ℕ} (hS : S ⊆ smallFree X) :
    Set.InjOn (fun z : (_ : ℕ) × ℕ => z.1 * z.2)
      ↑(S.sigma fun m => completionPrimes (X / m)) := by
  rintro ⟨m, q⟩ hm ⟨n, r⟩ hn he
  obtain ⟨hm, hq⟩ := mem_sigma.mp hm
  obtain ⟨hn, hr⟩ := mem_sigma.mp hn
  obtain ⟨hp, hqx, _⟩ := completion_facts hx (hS hm) hq
  have hrp := (completion_facts hx (hS hn) hr).1
  obtain ⟨hn1, hnx, _⟩ := mem_smallFree.mp (hS hn)
  have hnq : n < q := by exact_mod_cast hnx.trans_lt hqx
  change m * q = n * r at he
  have hd : q ∣ n * r := he ▸ Nat.dvd_mul_left q m
  have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp
    ((hp.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt hn1 hnq))
  subst r
  have hmn := Nat.mul_right_cancel hp.pos he
  subst n
  rfl

/-- Transfer a nonnegative weight through all prime completions, with no
multiplicity loss. The source can be any subset of the small factors. -/
theorem completion_transfer {X κ : ℝ} {D : ℕ} (hx : 4 ≤ X) (hd : (D : ℝ) ≤ √X)
    (hcount : ∀ m ∈ smallFree X, κ / m ≤ log X / X * (completionPrimes (X / m)).card)
    {S T : Finset ℕ} (hS : S ⊆ smallFree X) (f g : ℕ → ℝ)
    (hf : ∀ m ∈ S, 0 ≤ f m) (hg : ∀ n ∈ T, 0 ≤ g n)
    (hfg : ∀ m ∈ S, ∀ q : ℕ, q.Prime → D < q → m < q → m * q ∈ oddFree X →
      m * q ∈ T ∧ f m ≤ g (m * q)) :
    κ * (∑ m ∈ S, f m / m) ≤ log X / X * ∑ n ∈ T, g n := by
  have hL : 0 ≤ log X / X := div_nonneg (log_nonneg (by linarith)) (by linarith)
  have hstep : ∀ m ∈ S, ∀ q ∈ completionPrimes (X / m),
      m * q ∈ T ∧ f m ≤ g (m * q) := by
    intro m hm q hq
    obtain ⟨hp, hqx, hmq, hn⟩ := completion_facts hx (hS hm) hq
    exact hfg m hm q hp (by exact_mod_cast hd.trans_lt hqx) hmq hn
  calc
    _ ≤ log X / X * ∑ m ∈ S, ∑ q ∈ completionPrimes (X / m), g (m * q) := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro m hm
      calc
        _ = κ / m * f m := by ring
        _ ≤ (log X / X * (completionPrimes (X / m)).card) * f m :=
          mul_le_mul_of_nonneg_right (hcount m (hS hm)) (hf m hm)
        _ = log X / X * ∑ _q ∈ completionPrimes (X / m), f m := by
          rw [sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_le_sum fun q hq => (hstep m hm q hq).2) hL
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hL
      let U := S.sigma fun m => completionPrimes (X / m)
      let value := fun z : (_ : ℕ) × ℕ => z.1 * z.2
      have hsub : U.image value ⊆ T := by
        intro n hn
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
        obtain ⟨hm, hq⟩ := mem_sigma.mp hz
        exact (hstep z.1 hm z.2 hq).1
      have hinj : Set.InjOn value ↑U := completion_inj hx hS
      rw [sum_sigma']
      change ∑ z ∈ U, g (value z) ≤ _
      rw [← sum_image hinj]
      exact sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => hg n hn

/-- Large-prime completions bound the value at 1 and a reciprocal
sum on primes for any nonnegative weight taking value one on primes. -/
theorem completion_cost {X : ℝ} (hx : 4 ≤ X)
    (hcount : ∀ m ∈ smallFree X, (1/4 : ℝ) / m ≤ log X / X * (completionPrimes (X / m)).card)
    {D : ℕ} {c F : ℕ → ℝ} (hd : (D : ℝ) ≤ √X)
    (hF : (∀ n ∈ oddFree X, 0 ≤ F n) ∧ (∀ p ∈ oddFree X, p.Prime → F p = 1)) :
    1/4 * |divisorSum c D 1 - 1| ≤ approxError X c D F ∧
    (1/4 * ∑ p ∈ (smallFree X).filter Nat.Prime, |divisorSum c D p| / p) ≤
      approxError X c D F + semiMass X F := by
  let err := fun n => |F n - divisorSum c D n|
  have herr : ∀ n ∈ oddFree X, 0 ≤ err n := fun _ _ => abs_nonneg _
  constructor
  · have h1 : (1 : ℕ) ∈ smallFree X := by
      refine mem_smallFree.mpr ⟨le_rfl, ?_, odd_one, squarefree_one⟩
      rw [Nat.cast_one]
      exact (Real.le_sqrt' zero_lt_one).mpr (by linarith)
    have hs := completion_transfer hx hd hcount (singleton_subset_iff.mpr h1)
      (fun m => |divisorSum c D m - 1|) err (fun _ _ => abs_nonneg _) herr (by
        intro m hm q hp hdq _ hn
        obtain rfl := mem_singleton.mp hm
        refine ⟨hn, ?_⟩
        have hprime : (1 * q).Prime := by simpa only [one_mul] using hp
        dsimp only [err]
        rw [completion_divisorSum c hp hdq, hF.2 _ hn hprime, abs_sub_comm])
    simpa only [sum_singleton, Nat.cast_one, div_one, approxError, err] using hs
  · have hsub : semiFree X ⊆ oddFree X := filter_subset _ _
    have hnonneg : ∀ n ∈ semiFree X, 0 ≤ F n := by
      intro n hn
      exact hF.1 n (hsub hn)
    have hs := completion_transfer hx hd hcount (filter_subset Nat.Prime (smallFree X))
      (fun p => |divisorSum c D p|) (fun n => err n + F n)
      (fun _ _ => abs_nonneg _) (fun n hn => add_nonneg (herr n (hsub hn)) (hnonneg n hn)) (by
        intro p hp q hq hdq hpq hn
        have hm : p * q ∈ semiFree X :=
          mem_filter.mpr ⟨hn, p, q, (mem_filter.mp hp).2, hq, hpq, rfl⟩
        refine ⟨hm, ?_⟩
        dsimp only [err]
        rw [completion_divisorSum c hq hdq, abs_sub_comm]
        have h := sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub (divisorSum c D p) (F (p * q)))
        rwa [abs_of_nonneg (hnonneg _ hm)] at h)
    refine hs.trans ?_
    have hL : 0 ≤ log X / X := div_nonneg (log_nonneg (by linarith)) (by linarith)
    have hsum : ∑ n ∈ semiFree X, err n ≤ ∑ n ∈ oddFree X, err n :=
      sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => herr n hn
    rw [sum_add_distrib, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hsum hL) le_rfl

/-- Three uniform consequences of adjoining a large prime. The approximation
error bounds both the weighted distance to a bit at small squarefree
arguments and the deviation from one at the empty product. On small
primes it also bounds the reciprocal sum of absolute divisor values
after adding the mass of the covered semiprimes. -/
theorem completion_bounds :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (c F : ℕ → ℝ),
      (D : ℝ) ≤ √X → IsPrimeCover X F →
      (κ * ∑ m ∈ smallFree X, bitDist (divisorSum c D m) / m) ≤ approxError X c D F ∧
      κ * |divisorSum c D 1 - 1| ≤ approxError X c D F ∧
      (κ * ∑ p ∈ (smallFree X).filter Nat.Prime, |divisorSum c D p| / p) ≤
        approxError X c D F + semiMass X F := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), completion_count] with X hx hcount
  intro D c F hd hF
  let err := fun n => |F n - divisorSum c D n|
  have herr : ∀ n ∈ oddFree X, 0 ≤ err n := fun _ _ => abs_nonneg _
  constructor
  · refine completion_transfer hx hd hcount (Subset.refl (smallFree X))
      (fun m => bitDist (divisorSum c D m)) err (fun _ _ => bitDist_nonneg _) herr ?_
    intro m _ q hp hdq _ hn
    refine ⟨hn, ?_⟩
    dsimp only [err]
    rw [completion_divisorSum c hp hdq, abs_sub_comm]
    rcases hF.1 _ hn with h | h
    · rw [h, sub_zero]
      exact min_le_left _ _
    · rw [h]
      exact min_le_right _ _
  · refine completion_cost hx hcount hd ⟨?_,hF.2⟩
    intro n hn
    rcases hF.1 n hn with h | h <;> linarith

end
end Goldbach
