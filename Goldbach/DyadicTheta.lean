module

public import Goldbach.ColumnSwitch
public import Mathlib.NumberTheory.Bertrand

/-!
# Explicit elementary bounds on theta over a dyadic interval

Use the central binomial coefficient to keep the large primes in the proof of Bertrand's postulate.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem primesLE_count (n : ℕ) : n.primesLE.card ≤ n := by
  have hsub : n.primesLE ⊆ Icc 1 n := by
    intro p hp
    obtain ⟨hl,h⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨h.pos,hl⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub

theorem central_log_eq (n : ℕ) :
    log (n.centralBinom:ℝ) =
      ∑ p ∈ (2*n).primesLE, log ((p ^ n.centralBinom.factorization p : ℕ):ℝ) := by
  have he : ∏ p ∈ (2*n).primesLE, p ^ n.centralBinom.factorization p = n.centralBinom := by
    rw [Nat.primesLE_eq_filter_range]
    exact
      (Finset.prod_filter_of_ne (s := range (2*n+1)) (p := Nat.Prime)
        (f := fun p => p ^ n.centralBinom.factorization p) fun p _ h => by
          by_contra hn
          simp [Nat.factorization_eq_zero_of_not_prime n.centralBinom hn] at h).trans
        (Nat.prod_pow_factorization_centralBinom n)
  calc
    _ = log ((∏ p ∈ (2*n).primesLE, p ^ n.centralBinom.factorization p : ℕ):ℝ) :=
      congrArg (fun x : ℕ => log (x:ℝ)) he.symm
    _ = _ := by
      rw [Nat.cast_prod,log_prod]
      intro p hp
      have h := (Nat.mem_primesLE.mp hp).2.pos
      positivity

theorem central_factor_majorant {n p : ℕ} (hn : 2 < n) (hp : p.Prime) :
    log ((p^n.centralBinom.factorization p:ℕ):ℝ) ≤
      (if p ≤ (2*n).sqrt then log ((2*n:ℕ):ℝ) else 0) +
      (if p ≤ 2*n/3 then log (p:ℝ) else 0) +
      (if n < p then log (p:ℝ) else 0) := by
  have hp₀ := hp.pos
  have hl := log_nonneg (Nat.one_le_cast.mpr hp₀ : 1 ≤ (p:ℝ))
  have h₀ : 0 ≤ (if p ≤ 2*n/3 then log (p:ℝ) else 0) := by split <;> simp_all
  have h₁ : 0 ≤ (if n < p then log (p:ℝ) else 0) := by split <;> simp_all
  by_cases hs : p ≤ (2*n).sqrt
  · rw [ite_eq_left hs]
    have he : p ^ n.centralBinom.factorization p ≤ 2*n :=
      Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
    exact (log_le_log (by positivity) (Nat.cast_le.mpr he)).trans
      ((le_add_of_nonneg_right h₀).trans (le_add_of_nonneg_right h₁))
  rw [ite_eq_right hs,zero_add]
  have he : n.centralBinom.factorization p ≤ 1 :=
    Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hs))
  have hh : log ((p ^ n.centralBinom.factorization p:ℕ):ℝ) ≤ log (p:ℝ) :=
    log_le_log (by positivity) (Nat.cast_le.mpr
      ((pow_le_pow_right₀ hp₀ he).trans (pow_one p).le))
  by_cases ht : n < p
  · exact hh.trans ((ite_eq_left ht).ge.trans (le_add_of_nonneg_left h₀))
  by_cases hb : p ≤ 2*n/3
  · exact hh.trans ((ite_eq_left hb).ge.trans (le_add_of_nonneg_right h₁))
  rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn (not_lt.mp ht)
    (by omega),pow_zero,Nat.cast_one,log_one]
  exact add_nonneg h₀ h₁


theorem primesLE_cut {u v : ℕ} (h : u ≤ v) :
    (v.primesLE.filter fun p => p ≤ u) = u.primesLE := by
  ext p
  simp only [mem_filter,Nat.mem_primesLE]
  exact ⟨fun hp => ⟨hp.2,hp.1.2⟩,fun hp => ⟨⟨hp.1.trans h,hp.2⟩,hp.1⟩⟩

theorem central_log_majorant {n : ℕ} (hn : 2 < n) :
    log (n.centralBinom:ℝ) ≤
      (↑(2*n).sqrt:ℝ) * log ((2*n:ℕ):ℝ) + Chebyshev.theta ((2*n/3:ℕ):ℝ) +
      (Chebyshev.theta ((2*n:ℕ):ℝ) - Chebyshev.theta n) := by
  have h₁ : (2*n).primesLE.filter (fun p => n < p) =
      primeSlice n ((2*n:ℕ):ℝ) := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,mem_primeSlice,Nat.cast_lt,Nat.cast_le]
    tauto
  rw [central_log_eq]
  apply (sum_le_sum (fun p hp => central_factor_majorant hn (Nat.mem_primesLE.mp hp).2)).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    primesLE_cut (Nat.sqrt_le_self (2*n)),primesLE_cut (Nat.div_le_self _ _),h₁,
    primeSlice_log (by exact_mod_cast (by omega : n ≤ 2*n)),sum_const,nsmul_eq_mul,
    ← Chebyshev.theta_eq_sum_primesLE_log]
  have hl := Real.log_nonneg (show (1:ℝ) ≤ ((2*n:ℕ):ℝ) by exact_mod_cast (by omega : 1 ≤ 2*n))
  gcongr
  exact primesLE_count _

theorem log_four_bounds : (693:ℝ)/500 ≤ log 4 ∧ log 4 ≤ 7/5 := by
  have h : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  constructor <;> linarith only [h, log_two_gt_d9, log_two_lt_d9]

theorem small_log_at_square {x : ℝ} (hx : 2^40 ≤ x) :
    log x ≤ √x/4000 := by
  have hx₀ : 0 < x := by linarith
  have hr : (2:ℝ)^20 ≤ √x := le_sqrt_of_sq_le (by norm_num at *; assumption)
  have h := log_le_sub_one_of_pos (by positivity : 0 < √x/2^14)
  rw [log_div (by positivity) (by positivity),log_pow,log_sqrt hx₀.le] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [hr,h,log_two_lt_d9]

theorem first_carry_dvd {p k n : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (hc : p ≤ k%p + (n-k)%p) : p ∣ n.choose k := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hp hk (show Nat.log p n < Nat.log p n + 2 by omega)]
  apply ne_of_gt
  rw [card_pos]
  exact ⟨1,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,by simpa only [pow_one]⟩⟩

theorem sixfold_cover (r : ℕ) :
    primorial (6*r) ∣ primorial r * ((6*r).choose (3*r) * (3*r).choose r) := by
  refine prod_primes_dvd _ (fun _ hk => (mem_filter.mp hk).2.prime) ?_
  intro p hp
  rw [mem_filter,mem_range] at hp
  obtain ⟨hle,hp⟩ := hp
  by_cases h : p ≤ r
  · exact dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr h) _
  apply dvd_mul_of_dvd_right
  by_cases h₁ : 2*p ≤ 3*r
  · apply dvd_mul_of_dvd_right
    apply first_carry_dvd hp (by omega)
    rw [Nat.mod_eq_of_lt (by omega : r < p),
      Nat.mod_eq_sub_mod (by omega : 3*r-r ≥ p),
      Nat.mod_eq_of_lt (by omega : 3*r-r-p < p)]
    omega
  by_cases h₂ : p ≤ 2*r
  · apply dvd_mul_of_dvd_left
    apply first_carry_dvd hp (by omega)
    rw [show 6*r-3*r = 3*r by omega,Nat.mod_eq_sub_mod (by omega : 3*r ≥ p),
      Nat.mod_eq_of_lt (by omega : 3*r-p < p)]
    omega
  by_cases h₃ : p ≤ 3*r
  · exact dvd_mul_of_dvd_right (hp.dvd_choose (by omega) (by omega) h₃) _
  exact dvd_mul_of_dvd_left (hp.dvd_choose (by omega) (by omega) (by omega)) _


theorem trinomial_bound (r : ℕ) : 4^r * (3*r).choose r ≤ (3:ℕ)^(3*r) := by
  have h := add_pow (1:ℕ) 2 (3*r)
  have hi := single_le_sum (f := fun k : ℕ => 1^k * 2^(3*r-k) * ((3*r).choose k:ℕ))
    (fun k _ => Nat.zero_le _) (mem_range.mpr (by omega : r < 3*r+1))
  rw [one_pow,one_mul,show 3*r-r = 2*r by omega,pow_mul] at hi
  simp only [Nat.cast_id] at h
  exact hi.trans h.ge

theorem sixfold_upper (r : ℕ) :
    Chebyshev.theta ((6*r:ℕ):ℝ) ≤ 373/50*r := by
  have hd := Nat.le_of_dvd (Nat.mul_pos (primorial_pos r)
    (Nat.mul_pos (Nat.choose_pos (by omega : 3*r ≤ 6*r))
      (Nat.choose_pos (by omega : r ≤ 3*r)))) (sixfold_cover r)
  have hu : primorial (6*r) ≤ 2^(6*r) * (3:ℕ)^(3*r) := by
    apply hd.trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
      ((Nat.mul_le_mul_right _ (primorial_le_four_pow r)).trans (trinomial_bound r))
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast]
  apply (log_le_log (Nat.cast_pos.mpr (primorial_pos _)) (Nat.cast_le.mpr hu)).trans
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right log_three_lt_d9.le (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right log_two_lt_d9.le (Nat.cast_nonneg r),Nat.cast_nonneg (α := ℝ) r]


theorem central_dyadic_lower {n : ℕ} (hn : 4 ≤ n) :
    n * log 4 - (373/50) * ((n:ℝ)/9+1) - log n - (↑(2*n).sqrt:ℝ) * log ((2*n:ℕ):ℝ) ≤
      Chebyshev.theta ((2*n:ℕ):ℝ) - Chebyshev.theta n := by
  have h₁ := central_log_majorant (show 2 < n by omega)
  have h₂ := log_lt_log (by positivity : (0:ℝ) < 4^n)
    (show (4:ℝ)^n < (n:ℝ) * n.centralBinom by exact_mod_cast Nat.four_pow_lt_mul_centralBinom n hn)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [log_pow,log_mul hn₀.ne' (Nat.cast_pos.mpr (Nat.centralBinom_pos _)).ne'] at h₂
  have h₃ := (Chebyshev.theta_mono
    (Nat.cast_le.mpr (by omega : 2*n/3 ≤ 6*(n/9+1)))).trans (sixfold_upper (n/9+1))
  have ht : ((n/9+1:ℕ):ℝ) ≤ (n:ℝ)/9+1 := by
    have : ((n/9:ℕ):ℝ)*9 ≤ n := by exact_mod_cast (by omega : n/9*9 ≤ n)
    rw [Nat.cast_add_one]
    linarith
  linarith only [h₁,h₂,h₃,ht]

theorem theta_dyadic_explicit {n : ℕ} (hn : 2^40 ≤ n) :
    11/20 * (n:ℝ) < Chebyshev.theta ((2*n:ℕ):ℝ) - Chebyshev.theta n := by
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : 2^40 ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (by omega : 2^40 ≤ 2*n)
  have hr : (1:ℝ) ≤ √((2*n:ℕ):ℝ) := le_sqrt_of_sq_le (by linarith)
  have hl := small_log_at_square he
  have h₀ : log (n:ℝ) ≤ √((2*n:ℕ):ℝ)/4000 :=
    (log_le_log hn₀ (by exact_mod_cast (by omega : n ≤ 2*n))).trans hl
  have h₁ : ((2*n).sqrt:ℝ) ≤ √((2*n:ℕ):ℝ) := by
    apply le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le (2*n)
  have h₂ := mul_le_mul h₁ hl (log_nonneg (by linarith)) (by positivity)
  have h₃ := Real.sq_sqrt (Nat.cast_nonneg (2*n))
  have h₄ := mul_le_mul_of_nonneg_right hr (show 0 ≤ √((2*n:ℕ):ℝ) by positivity)
  have h₅ : ((2*n:ℕ):ℝ) = 2*n := by push_cast; rfl
  apply lt_of_lt_of_le _ (central_dyadic_lower (by omega))
  linarith only [h₀,h₂,h₃,h₄,h₅,he,mul_le_mul_of_nonneg_right log_four_bounds.1 hn₀.le, hn₀]



theorem all_hit_below {X m : ℕ} (hm : 2^40 ≤ m) (hx : 0 < (X:ℝ))
    (hl : log X ≤ 11/20 * (m:ℝ)) : everyColumnHit X m := by
  rw [everyColumnHit_iff,Finset.eq_empty_iff_forall_notMem]
  intro d hd
  have ht := sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  rw [← ht] at hd
  have hmm : 2 ≤ (m:ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  obtain ⟨_,_,hu,hw,_⟩ := silent_cost (by norm_num : (1:ℝ)<2) hx (hmm.trans ht.ge) hd
  rw [ht] at hu
  let k := ⌊(X:ℝ)/d⌋₊
  have hk : m ≤ k := Nat.le_floor hu
  have h₁ := theta_dyadic_explicit (hm.trans hk)
  have h₂ : ((2*k:ℕ):ℝ) ≤ 2*((X:ℝ)/d) := by
    push_cast
    gcongr
    exact Nat.floor_le (by positivity)
  have h₃ := Chebyshev.theta_mono h₂
  change Chebyshev.theta (2*((X:ℝ)/d)) - Chebyshev.theta ((X:ℝ)/d) ≤ log X at hw
  rw [Chebyshev.theta_eq_theta_coe_floor ((X:ℝ)/d)] at hw
  linarith only [hl,h₁,h₃,hw,(Nat.cast_le.mpr hk : (m:ℝ) ≤ k)]

end
end Goldbach
