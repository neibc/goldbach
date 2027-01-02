module

public import Goldbach.IntegerWindow

/-!
# Integer growth tests for a counting function

Use the least number of bits needed for the counts up to an
additive unit. The growth test itself uses only natural numbers.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

def bitGrowth (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ a : ℕ, 1 + f n ≤ 2^a ∧ a^k ≤ n^(k+1)

theorem bits_to_log {v a : ℕ} (h : 1 + v ≤ 2^a) :
    log (1+(v:ℝ)) ≤ (a:ℝ) * log 2 := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

theorem log_to_bits (v : ℕ) : ∃ a : ℕ, 1 + v ≤ 2^a ∧
    (a:ℝ) * log 2 ≤ log (1+(v:ℝ)) + log 2 := by
  refine ⟨Nat.log 2 (1+v)+1,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le,?_⟩
  have h : (2:ℝ)^Nat.log 2 (1+v) ≤ 1+(v:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show 1+v ≠ 0 by omega)
  rw [Nat.cast_add_one,add_mul,one_mul,← log_pow]
  exact add_le_add_left (log_le_log (by positivity) h) _

theorem square_rpow (x : ℝ) (hx : 0 ≤ x) (b : ℝ) (k : ℕ) :
    ((x^2)^b)^k = x^(2*b*(k:ℝ)) := by
  rw [← Real.rpow_mul_natCast (sq_nonneg x),mul_assoc]
  simpa using (Real.rpow_natCast_mul hx 2 (b*(k:ℝ))).symm

theorem squareSmall_of_bits {f : ℕ → ℕ} (hf : bitGrowth f)
    {b : ℝ} (hb : 1/2 < b) : squareSmall f b := by
  have hp : 0 < 2*b-1 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(2*b-1))
  have hk' : 0 < k := Nat.cast_pos.mp ((div_pos zero_lt_one hp).trans hk)
  obtain ⟨N,hN⟩ := hf k hk'
  refine ⟨log 2,log_nonneg (by norm_num),?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hn'
  obtain ⟨a,ha,ha'⟩ := hN n hn
  apply (bits_to_log ha).trans
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (log_nonneg (by norm_num))
  apply le_of_pow_le_pow_left₀ hk'.ne' (by positivity)
  have he : ((k+1:ℕ):ℝ) ≤ 2*b*(k:ℝ) := by
    rw [Nat.cast_add_one]
    linarith [(div_lt_iff₀ hp).mp hk]
  rw [square_rpow _ (Nat.cast_nonneg _)]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn') he)
  rw [Real.rpow_natCast]
  exact_mod_cast ha'


theorem bits_of_squareSmall {f : ℕ → ℕ}
    (hf : ∀ b : ℝ, 1/2 < b → b < 1 → squareSmall f b) : bitGrowth f := by
  intro k hk
  have hk₁ : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk₀ := zero_lt_one.trans_le hk₁
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (by norm_num : (1:ℝ)/2 < 1)
    (show (1:ℝ)/2 < ((k:ℝ)+1)/(2*k) by rw [lt_div_iff₀ (by positivity)]; linarith))
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
  obtain ⟨K,hK,hf'⟩ := hf b hb hb₁
  let A := (K + log 2) / log 2
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ha : 0 < A := by unfold A; positivity
  have he : 0 < (k:ℝ)+1 - 2*b*k := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*(k:ℝ))).mp hb₂]
  have hlim := ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (A^k))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,hf',hlim] with n hn hf₁ hn'
  obtain ⟨a,ha',ha''⟩ := log_to_bits (f n)
  refine ⟨a,ha',?_⟩
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hn₂ : 1 ≤ ((n:ℝ)^2)^b := Real.one_le_rpow (one_le_pow₀ hn₁) (by linarith)
  have hu : (a:ℝ) ≤ A * ((n:ℝ)^2)^b := by
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith [mul_le_mul_of_nonneg_left hn₂ hl.le]
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hu k
  rw [mul_pow,square_rpow _ hn₀.le] at hh
  change A^k ≤ (n:ℝ)^((k:ℝ)+1-2*b*k) at hn'
  have hu' := hh.trans (mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg hn₀.le _))
  rw [← Real.rpow_add hn₀,sub_add_cancel,← Nat.cast_add_one,Real.rpow_natCast] at hu'
  exact_mod_cast hu'

theorem bitGrowth_iff {f : ℕ → ℕ} :
    bitGrowth f ↔ ∀ b : ℝ, 1/2 < b → b < 1 → squareSmall f b :=
  ⟨fun h _ hb _ => squareSmall_of_bits h hb,bits_of_squareSmall⟩

end
end Goldbach
