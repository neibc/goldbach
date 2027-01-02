module

public import Goldbach.BinaryStatements
public import Goldbach.EnvelopeLoss
public import Goldbach.IntegerMargin
public import Goldbach.CriticalBridges

/-!
# A presence test on a single window

The same estimate works across all integer endpoints on each side of the transition.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem everyColumnHit_iff (X m : ℕ) :
    everyColumnHit X m ↔ zeroColumns X (2*(X:ℝ)) ((X:ℝ)/m) = ∅ := by
  rw [← emptyColumnsAt_eq,emptyColumnsAt,Nat.floor_div_natCast,Nat.floor_natCast]
  have he (t : ℕ) : (t:ℝ) ≤ 2*X ↔ t ≤ 2*X := by norm_cast
  simp only [everyColumnHit,Finset.eq_empty_iff_forall_notMem,mem_filter,mem_Icc,
    Nat.cast_lt,he]
  constructor
  · rintro h d ⟨⟨hd,hu⟩,ho,hs,hn⟩
    exact hn (h d hd hu ho hs)
  · intro h d hd hu ho hs
    exact of_not_not fun hn => h d ⟨⟨hd,hu⟩,ho,hs,hn⟩

theorem switch_inequalities :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, 0 < (X:ℝ) →
      (log X < minPowerCost 2 ((n:ℝ)^2) → everyColumnHit X (n^2)) ∧
      (everyColumnHit X (n^2) → log X ≤ minPowerCost 2 ((n:ℝ)^2) + 2*n) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (uniform_count (by norm_num : (1:ℝ)<2) zero_lt_one)]
    with n h
  intro X hx
  obtain ⟨hl,_,hu⟩ := h X hx
  simp only [Function.comp_apply,columnExcess,sqrt_sq (Nat.cast_nonneg _),one_mul] at hl hu
  rw [everyColumnHit_iff,Nat.cast_pow]
  constructor
  · intro hp
    exact hu (by linarith)
  intro hem
  rw [hem,card_empty,Nat.cast_zero,add_zero,log_one,zero_sub,abs_neg,abs_of_nonneg
    (le_max_right _ _)] at hl
  linarith only [hl,le_max_left (log X - minPowerCost 2 ((n:ℝ)^2) - n) 0]

theorem twoRanges_of_RH {B : ℕ} (hB : 2 ≤ B) (hrh : RiemannHypothesis) : twoRanges B := by
  obtain ⟨K,_,hk⟩ := envelope_log_four hrh
  unfold twoRanges
  rw [← eventually_atTop]
  filter_upwards [switch_inequalities,edge_bounds hB,integerMargin_large hB K,
    tendsto_natCast_atTop_atTop.eventually hk] with n hn he hm hu
  intro X hx
  have hx₀ : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  constructor
  · intro h
    apply (hn X hx₀).1
    have h₁ := log_le_log hx₀ (Nat.cast_le.mpr h)
    linarith only [hl,h₁,he.2.2.1,hm,Nat.cast_nonneg (α := ℝ) n]
  intro h hh
  have h₁ := log_le_log he.2.2.2.1 (Nat.cast_le.mpr h)
  have h₂ := (hn X hx₀).2 hh
  linarith only [h₁,h₂,he.2.2.2.2,hm,hr]

theorem singleTest_of_twoRanges {B : ℕ} (hB : 2 ≤ B) (h : twoRanges B) : singleTest B := by
  rw [twoRanges,← eventually_atTop] at h
  rw [singleTest,← eventually_atTop]
  filter_upwards [edge_bounds hB,h] with n hn ht
  exact (ht (leftEdge B n) (Nat.cast_pos.mp hn.1)).1 le_rfl

theorem envelope_lower_of_singleTest {B : ℕ} (hB : 2 ≤ B) (h : singleTest B) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 - minPowerCost 2 ((n:ℝ)^2) ≤
      integerMargin B n + 2*(n:ℝ) + 2 := by
  rw [singleTest,← eventually_atTop] at h
  filter_upwards [edge_bounds hB,h,switch_inequalities] with n he ht hs
  linarith only [(hs _ he.1).2 ht,he.2.1]


theorem RH_of_singleTest {B : ℕ} (hB : 2 ≤ B) (h : singleTest B) : RiemannHypothesis := by
  have hc : (1:ℝ) < 2 := by norm_num
  apply RH_of_smallOn (ys := squareGrid 1) hc
  intro b hb _
  refine ⟨square_coverage zero_lt_one hb.le,6,by norm_num,?_⟩
  filter_upwards [envelope_lower_of_singleTest hB h,integerMargin_small hB hb zero_lt_one,
    (squareGrid_limit zero_lt_one).eventually (logCritical_bound hc),eventually_ge_atTop 1]
    with n he hm ht hn
  simp only [squareGrid,one_mul,sqrt_sq (Nat.cast_nonneg _)] at ht hm ⊢
  have hn₁ : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hp := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hn₁ (n := 2)) hb.le
  rw [← sqrt_eq_rpow,sqrt_sq (Nat.cast_nonneg _)] at hp
  apply ht.2.trans
  rw [show (2:ℝ)-1=1 by norm_num,one_mul]
  rw [← le_sub_iff_add_le]
  exact max_le (by linarith) (by linarith)

theorem single_test_verified : singleTestStatement :=
  fun _ hB => ⟨RH_of_singleTest hB,fun hrh => singleTest_of_twoRanges hB (twoRanges_of_RH hB hrh)⟩

theorem two_ranges_verified : twoRangesStatement :=
  fun _ hB => ⟨fun h => RH_of_singleTest hB (singleTest_of_twoRanges hB h),twoRanges_of_RH hB⟩

end
end Goldbach
