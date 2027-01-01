module

public import Goldbach.Statements
public import Goldbach.PowerInverse
public import Goldbach.Levels

/-!
# Deriving the Mathlib-only formulations from the main proofs
-/

@[expose] public section

open Finset Real Filter
open scoped Classical
namespace Goldbach
noncomputable section

theorem divisorSum_real_cutoff (c : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : 0 ≤ y) :
    divisorSum c ⌊y⌋₊ n = ∑ d ∈ n.divisors with (Nat.cast d : ℝ) ≤ y, c d := by
  rw [divisorSum, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  rw [mem_filter,mem_Icc,mem_filter,Nat.mem_divisors,Nat.le_floor_iff hy]
  constructor
  · rintro ⟨⟨_,hle⟩,hd⟩
    exact ⟨⟨hd,hn.ne'⟩,hle⟩
  · rintro ⟨⟨hd,_⟩,hle⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn,hle⟩,hd⟩

theorem rank_verified : rankStatement := by
  intro γ h₁ h₂
  obtain ⟨x,hx⟩ := eventually_atTop.mp (divisor_recovery h₁ h₂)
  refine ⟨max x 1,?_⟩
  intro X hX c h d hpos hd ho hs
  obtain ⟨hx',hx''⟩ := max_le_iff.mp hX
  have h₀ : 0 < X := zero_lt_one.trans_le hx''
  have hy : 0 ≤ X ^ γ := by positivity
  refine hx X hx' _ (Nat.floor_le hy) c ?_ d hpos ((Nat.le_floor_iff hy).mpr hd) ho hs
  intro n hn
  obtain ⟨ha,hb,hodd,hsq⟩ := (mem_oddFree h₀).mp hn
  have hp : 0 < n := by exact_mod_cast h₀.trans ha
  rw [divisorSum_real_cutoff c hp hy]
  exact h n ha hb hodd hsq


theorem gap_verified : gapStatement := by
  intro α M ha hb _ h _
  obtain ⟨ε,hε,hg⟩ := finite_level_gap ha hb M h
  obtain ⟨x,hx⟩ := eventually_atTop.mp hg
  refine ⟨ε,max x 1,hε,?_⟩
  intro X hX F c
  obtain ⟨hx',hx''⟩ := max_le_iff.mp hX
  have h₀ : 0 < X := zero_lt_one.trans_le hx''
  have hy : 0 ≤ X ^ α := by positivity
  have he : ((range (⌊2 * X⌋₊ + 1)).filter fun n : ℕ =>
      X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧ Odd n ∧ Squarefree n) = oddFree X := by
    ext n
    rw [mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity),mem_oddFree h₀]
    tauto
  dsimp only
  rw [he]
  intro hf hm herr A _ hA
  have hsemi : semiFree X = (oddFree X).filter fun n => ∃ p q : ℕ,
      2 < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ n = p * q := by
    ext n
    rw [semiFree,mem_filter,mem_filter]
    refine and_congr_right fun hn => ?_
    constructor
    · rintro ⟨p,q,hp,hq,hlt,heq⟩
      have hodd : Odd p := ((mem_oddFree h₀).mp hn).2.2.1.of_dvd_nat
        (heq ▸ dvd_mul_right p q)
      have hne : p ≠ 2 := by obtain ⟨k,hk⟩ := hodd; omega
      exact ⟨p,q,lt_of_le_of_ne hp.two_le (Ne.symm hne),hlt,hp,hq,heq.symm⟩
    · rintro ⟨p,q,_,hlt,hp,hq,heq⟩
      exact ⟨p,q,hp,hq,hlt,heq.symm⟩
  refine hx X hx' _ c F (Nat.floor_le hy) ⟨fun n hn => ⟨(hf n hn).1,(hf n hn).2.1⟩,
    fun p hp => (hf p hp).2.2⟩ ?_ ?_ A hA
  · rwa [semiMass,hsemi]
  · refine lt_of_eq_of_lt ?_ herr
    unfold approxError
    apply congrArg ((log X / X) * ·)
    apply sum_congr rfl
    intro n hn
    have hp : 0 < n := by exact_mod_cast h₀.trans ((mem_oddFree h₀).mp hn).1
    rw [divisorSum_real_cutoff c hp hy]

theorem integer_inverse_verified : integerInverseStatement := by
  intro γ C h₁ h₂ hC
  obtain ⟨x,hx⟩ := eventually_atTop.mp (integer_inverse_at_power h₁ h₂ hC)
  refine ⟨max x 1,?_⟩
  intro X hX
  dsimp only
  intro d hd hd' ho hf
  obtain ⟨hx',hx''⟩ := max_le_iff.mp hX
  have h₀ : 0 < X := zero_lt_one.trans_le hx''
  have hy : 0 ≤ X ^ γ := by positivity
  obtain ⟨c,hc⟩ := hx X hx' _ (Nat.floor_le hy) d hd (Nat.le_floor hd') ho hf
  let S := shellRows X (C*X)
  let f : ℕ → ℤ := fun n => if h : n ∈ S then c ⟨n,h⟩ else 0
  refine ⟨f,?_⟩
  intro e he he' heo hef
  change (∑ n ∈ S with e ∣ n, f n) = _
  rw [sum_filter, ← sum_attach S (fun n => if e ∣ n then f n else 0)]
  refine Eq.trans ?_ (hc e he (Nat.le_floor he') heo hef)
  change (∑ n : ↥S, if e ∣ n.val then f n.val else 0) = _
  exact sum_congr rfl fun n _ => by simp [f,n.property]

end
end Goldbach
