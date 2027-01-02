module

public import Goldbach.BarrierAtSmall

/-!
# A finite interval of exponents with both conclusions

Only the digit counts are split into cases. The proof for fixed n works for all eligible X.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

set_option maxHeartbeats 800000 in
theorem binary_digit_cases {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 21701388) :
    9*n ≤ 20*(Nat.log 2 n+1)^5 ∧
    (n < 2^20 → n ≤ (Nat.log 2 n+1)^5) ∧
    (n < 2^17 → 10*n ≤ (Nat.log 2 n+1)^5) := by
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hl := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hp := Nat.log_pos (by decide : 1 < 2) hn
  have hq := Nat.log_lt_of_lt_pow (by omega : n ≠ 0) (by omega : n < 2^25)
  generalize Nat.log 2 n = j at *
  interval_cases j <;> norm_num at hi hl ⊢ <;> omega

theorem binary_digit_margin {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 21701388) :
    9*n^2 ≤ 20*integerMargin 2 n ∧
    (n < 2^20 → n^2 ≤ integerMargin 2 n) ∧
    (n < 2^17 → 10*n^2 ≤ integerMargin 2 n) := by
  obtain ⟨h₁,h₂,h₃⟩ := binary_digit_cases hn hu
  simp only [integerMargin,sq]
  constructor
  · rw [mul_left_comm 9,mul_left_comm 20]
    exact Nat.mul_le_mul_left _ h₁
  constructor
  · exact fun h => Nat.mul_le_mul_left _ (h₂ h)
  intro h
  rw [mul_left_comm 10]
  exact Nat.mul_le_mul_left _ (h₃ h)


theorem hit_of_small_argument {m X q : ℕ} (hm : 4 ≤ m) (hq : q ≤ 1)
    (hx : X ≤ integerEdge q) : everyColumnHit X m := by
  have ht : integerEdge q ≤ 2 := by interval_cases q <;> decide
  have hlt : X < m := by omega
  intro d hd hu
  rw [Nat.div_eq_of_lt hlt] at hu
  omega

theorem finite_binary_verified : finiteBinaryStatement := by
  intro n hn hu X hx
  have hx₀ : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have hm : 4 ≤ n^2 := by nlinarith
  obtain ⟨h,h₁,h₂⟩ := binary_digit_margin hn hu
  constructor
  · intro hl
    change X ≤ integerEdge (n^2-integerMargin 2 n) at hl
    by_cases ht : n^2-integerMargin 2 n ≤ 1
    · exact hit_of_small_argument hm ht hl
    have hn₀ : 2^20 ≤ n := le_of_not_gt fun hh => ht (by have := h₁ hh; omega)
    have hq := (integerEdge_bound (by omega : 2 ≤ n^2-integerMargin 2 n)).2.2
    have hk : 2^40 ≤ n^2 := by
      apply le_trans _ (Nat.pow_le_pow_left hn₀ 2)
      decide
    apply all_hit_below hk hx₀
    apply ((log_le_log hx₀ (Nat.cast_le.mpr hl)).trans hq).trans
    rw [← mul_div_right_comm,le_div_iff₀ (by norm_num),mul_comm _ (20:ℝ)]
    exact_mod_cast (by omega : 20*(n^2-integerMargin 2 n) ≤ 11*n^2)
  intro hr
  change integerEdge (n^2+integerMargin 2 n) ≤ X at hr
  obtain ⟨he,he',_⟩ := integerEdge_bound (by omega : 2 ≤ n^2+integerMargin 2 n)
  have hl := he'.trans (log_le_log he (Nat.cast_le.mpr hr))
  rw [Nat.cast_add,Nat.cast_pow] at hl
  rcases lt_or_ge n (2^17) with ht|ht
  · apply missing_above_small (Nat.ofNat_le_cast.mpr hm) hx₀
    rw [Nat.cast_pow]
    have h' : 10*(n:ℝ)^2 ≤ integerMargin 2 n := by exact_mod_cast h₂ ht
    linarith only [hl,h']
  apply missing_above_large (by exact_mod_cast ht) hx₀
  have h' : 9*(n:ℝ)^2 ≤ 20*integerMargin 2 n := by exact_mod_cast h
  linarith only [hl,h']


theorem failure_at_one (B : ℕ) : ¬ everyColumnHit (leftEdge B 1) (1^2) := by
  have he : leftEdge B 1 = 1 := by simp [leftEdge,integerMargin]
  rw [he]
  intro h
  obtain ⟨t,h₁,h₂,⟨k,hk⟩,_⟩ := h 1 le_rfl (by decide) odd_one squarefree_one
  omega

theorem column_reappears : ¬everyColumnHit 35 4 ∧ everyColumnHit 39 4 := by
  constructor
  · intro h
    obtain ⟨t,h₁,h₂,⟨k,hk⟩,hs,hd⟩ := h 7 (by decide) (by decide) (by decide)
      (by decide : Nat.Prime 7).squarefree
    have ht : t = 49 ∨ t = 63 := by omega
    rcases ht with rfl|rfl
    · exact Nat.squarefree_iff_prime_squarefree.mp hs 7 (by decide) (by decide)
    exact Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)
  intro d hd hu ho hs
  obtain ⟨k,hk⟩ := ho
  have hn : d ≠ 9 := by
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)
  have : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨41,by decide,by decide,by decide,(by decide : Nat.Prime 41).squarefree,by decide⟩
  · exact ⟨3*17,by decide,by decide,by decide,(Nat.squarefree_mul (by decide : Nat.Coprime 3 17)).mpr
      ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 17).squarefree⟩,by decide⟩
  · exact ⟨5*11,by decide,by decide,by decide,(Nat.squarefree_mul (by decide : Nat.Coprime 5 11)).mpr
      ⟨(by decide : Nat.Prime 5).squarefree,(by decide : Nat.Prime 11).squarefree⟩,by decide⟩
  · exact ⟨7*11,by decide,by decide,by decide,(Nat.squarefree_mul (by decide : Nat.Coprime 7 11)).mpr
      ⟨(by decide : Nat.Prime 7).squarefree,(by decide : Nat.Prime 11).squarefree⟩,by decide⟩

theorem fifth_below_binary {j : ℕ} (hj : 23 ≤ j) : (j+1)^5 < 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have hh := Nat.pow_le_pow_left (by omega : 9*(j+1+1) ≤ 10*(j+1)) 5
    rw [mul_pow,mul_pow] at hh
    rw [pow_succ 2 j]
    omega

set_option maxHeartbeats 800000 in
theorem binary_left_arg {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n+1)^5 < n ↔ 6436344 ≤ n := by
  have hp := Nat.log_pos (by decide : 1 < 2) hn
  by_cases h : 23 ≤ Nat.log 2 n
  · have h₁ := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) h
    exact iff_of_true ((fifth_below_binary h).trans_le h₁) (by omega)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  generalize Nat.log 2 n = j at *
  interval_cases j <;> norm_num at hi ⊢ <;> omega

theorem binary_left_active {n : ℕ} (hn : 2 ≤ n) :
    n^2 ≤ leftEdge 2 n ↔ 6436344 ≤ n := by
  rw [← binary_left_arg hn]
  change n^2 ≤ integerEdge (n^2-integerMargin 2 n) ↔ _
  by_cases h : (Nat.log 2 n+1)^5 < n
  · have hq : n ≤ n^2-integerMargin 2 n := by
      have ht := Nat.mul_le_mul_left n (show (Nat.log 2 n+1)^5+1 ≤ n from h)
      rw [mul_add,mul_one,← sq] at ht
      unfold integerMargin
      omega
    have h₀ : (6436344:ℝ) ≤ n := by exact_mod_cast (binary_left_arg hn).mp h
    have hn₀ : 0 < (n:ℝ) := by linarith
    obtain ⟨hp,hl,_⟩ := integerEdge_bound (hn.trans hq)
    apply iff_of_true _ h
    rw [← Nat.cast_le (α := ℝ),Nat.cast_pow,← log_le_log_iff (by positivity) hp,log_pow]
    have h₁ := log_le_sub_one_of_pos (show 0 < (n:ℝ)/4 by positivity)
    rw [log_div hn₀.ne' (by norm_num)] at h₁
    norm_num
    linarith only [h₁,hl,h₀,log_four_bounds.2,(Nat.cast_le.mpr hq :
      (n:ℝ) ≤ (↑(n^2-integerMargin 2 n):ℝ))]
  have h₁ := Nat.mul_le_mul_left n (le_of_not_gt h)
  rw [← sq] at h₁
  rw [integerMargin,Nat.sub_eq_zero_of_le h₁,show integerEdge 0 = 1 by decide]
  exact iff_of_false (by nlinarith) h

end
end Goldbach
