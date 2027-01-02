module

public import Goldbach.ZeroLower

/-!
# Sifting a short interval of candidate multipliers

Excluding finitely many prime divisors gives a two-sided estimate with
a uniform rounding error. Other divisors are then removed by a union
bound on the sifted set. The endpoints of the interval are real.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

def sift (S : Finset ℕ) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter fun n => ∀ p ∈ S, ¬p ∣ n

def siftRatio (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - 1 / (p : ℝ))

theorem mem_sift {S : Finset ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} :
    n ∈ sift S a b ↔ a < (n : ℝ) ∧ (n : ℝ) ≤ b ∧ ∀ p ∈ S, ¬p ∣ n := by
  simp only [sift,mem_filter,mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb,and_assoc]

theorem siftRatio_lower {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    1 / (2 : ℝ) ^ S.card ≤ siftRatio S := by
  rw [show 1 / (2 : ℝ)^S.card = ∏ _p ∈ S, ((1:ℝ)/2) by rw [prod_const,div_pow,one_pow],
    siftRatio]
  apply prod_le_prod₀
  · intros; norm_num
  intro p hp
  have h₂ : 2 ≤ (p : ℝ) := by exact_mod_cast (hs p hp).two_le
  have h : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h₂
  linarith

theorem sift_multiples {S : Finset ℕ} {a b : ℝ} {m : ℕ}
    (hs : ∀ p ∈ S, p.Prime) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 < m) (hc : ∀ p ∈ S, ¬p ∣ m) :
    ((sift S a b).filter fun n => m ∣ n).card = (sift S (a/m) (b/m)).card := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  symm
  apply card_bij (fun k _ => k * m)
  · intro k hk
    obtain ⟨h₁,h₂,h₃⟩ := (mem_sift (div_nonneg ha hm'.le) (div_nonneg hb hm'.le)).mp hk
    rw [mem_filter, mem_sift ha hb, Nat.cast_mul]
    refine ⟨⟨(div_lt_iff₀ hm').mp h₁, (le_div_iff₀ hm').mp h₂, ?_⟩, dvd_mul_left ..⟩
    intro p hp h
    exact ((hs p hp).dvd_mul.mp h).elim (h₃ p hp) (hc p hp)
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hm h
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂,h₃⟩ := (mem_sift ha hb).mp hn
    obtain ⟨k,rfl⟩ := hd
    rw [Nat.cast_mul,mul_comm] at h₁ h₂
    refine ⟨k,?_,mul_comm ..⟩
    rw [mem_sift (div_nonneg ha hm'.le) (div_nonneg hb hm'.le)]
    exact ⟨(div_lt_iff₀ hm').mpr h₁,(le_div_iff₀ hm').mpr h₂,
      fun p hp h => h₃ p hp (dvd_mul_of_dvd_right h _)⟩

theorem sift_error {S : Finset ℕ} {a b : ℝ} (hs : ∀ p ∈ S, p.Prime)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    |((sift S a b).card : ℝ) - (b-a) * siftRatio S| ≤ (2 : ℝ) ^ S.card := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    have h : sift ∅ a b = Ioc ⌊a⌋₊ ⌊b⌋₊ := by simp [sift]
    simp only [h, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hab), siftRatio,prod_empty,
      mul_one,card_empty,pow_zero]
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le ha,Nat.floor_le (ha.trans hab),
      Nat.lt_floor_add_one a,Nat.lt_floor_add_one b]
  | @insert p S hp ih =>
    have hpr := hs p (mem_insert_self ..)
    have hS : ∀ q ∈ S, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    have hc : ∀ q ∈ S, ¬q ∣ p := fun q h =>
      (hS q h).coprime_iff_not_dvd.mp ((Nat.coprime_primes (hS q h) hpr).mpr
        (fun he => hp (he ▸ h)))
    have hpe : 0 < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have h₁ := ih hS ha hab
    have h₂ := ih hS (div_nonneg ha hpe.le) (div_le_div_of_nonneg_right hab hpe.le)
    have he : ((sift S a b).filter fun n => ¬p ∣ n) = sift (insert p S) a b := by
      ext n
      simp only [sift,mem_filter,Finset.forall_mem_insert]
      tauto
    have he' := card_filter_add_card_filter_not (s := sift S a b) (fun n => p ∣ n)
    rw [sift_multiples hS ha (ha.trans hab) hpr.pos hc,he] at he'
    have hsum := congrArg (Nat.cast (R := ℝ)) he'
    rw [Nat.cast_add] at hsum
    rw [siftRatio,prod_insert hp,card_insert_of_notMem hp,pow_succ]
    change |_ - (b-a) * ((1-1/(p:ℝ)) * siftRatio S)| ≤ _
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> simp only [div_eq_mul_inv] at * <;> linarith

/-- First exclude the small primes and then a list of other divisors,
which need not be pairwise coprime. -/
theorem sift_union_lower {S D : Finset ℕ} {a b : ℝ}
    (hs : ∀ p ∈ S, p.Prime) (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : ∀ m ∈ D, 0 < m ∧ ∀ p ∈ S, ¬p ∣ m)
    (ht : ∑ m ∈ D, 1 / (m : ℝ) ≤ 1 / 2) :
    (b-a) / (2 * (2 : ℝ)^S.card) - (D.card + 1 : ℝ) * 2^S.card ≤
      ((sift (S ∪ D) a b).card : ℝ) := by
  let M := fun m => (sift S a b).filter fun n => m ∣ n
  have hset : sift S a b ⊆ sift (S ∪ D) a b ∪ D.biUnion M := by
    intro n hn
    by_cases h : ∀ m ∈ D, ¬m ∣ n
    · refine mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hn).1,?_⟩)
      intro m hm
      exact (mem_union.mp hm).elim ((mem_filter.mp hn).2 m) (h m)
    push Not at h
    obtain ⟨m,hm,hdv⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨m,hm,mem_filter.mpr ⟨hn,hdv⟩⟩)
  have hcard : ((sift S a b).card : ℝ) ≤
      ((sift (S ∪ D) a b).card : ℝ) + ∑ m ∈ D, ((M m).card : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_le_card hset).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_biUnion_le _)))
  have htop : ∑ m ∈ D, ((M m).card : ℝ) ≤
      (b-a) * siftRatio S * (∑ m ∈ D, 1 / (m : ℝ)) + (D.card : ℝ) * 2^S.card := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro m hm
    obtain ⟨hm',hc⟩ := hd m hm
    have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm'
    dsimp only [M]
    rw [sift_multiples hs ha (ha.trans hab) hm' hc]
    have he := (abs_le.mp (sift_error hs (div_nonneg ha hm₀.le)
      (div_le_div_of_nonneg_right hab hm₀.le))).2
    simp only [div_eq_mul_inv] at *
    linarith only [he]
  have hp : 0 ≤ b-a := by linarith
  have hratio := siftRatio_lower hs
  have hr : 0 ≤ siftRatio S := (by positivity : 0 ≤ 1 / (2 : ℝ)^S.card).trans hratio
  have h₁ := mul_le_mul_of_nonneg_left ht (mul_nonneg hp hr)
  have h₂ := mul_le_mul_of_nonneg_left hratio hp
  have h₃ := (abs_le.mp (sift_error hs ha hab)).1
  rw [show (b-a)/(2*2^S.card) = (b-a)*(1/2^S.card)/2 by ring]
  linarith only [hcard,htop,h₁,h₂,h₃]

end
end Goldbach
