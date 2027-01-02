module

public import Goldbach.Statements
public import Goldbach.ZeroLower
public import Goldbach.GapTail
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

theorem zero_column_verified : zeroColumnStatement := by
  intro C c hC hc β hb
  have hlow : ∀ᶠ X : ℝ in atTop, β < 1 - c*(C-1) →
      X^β < ((zeroColumns X (C*X) (X/(c*log X))).card : ℝ) := by
    by_cases h : β < 1 - c*(C-1)
    · exact (zeroColumns_lower hC hc hb h).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hupp : ∀ᶠ X : ℝ in atTop, 1 - c*(C-1) < β →
      ((zeroColumns X (C*X) (X/(c*log X))).card : ℝ) < X^β := by
    by_cases h : 1 - c*(C-1) < β
    · exact (zeroColumns_upper hC hc h).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨x,hx⟩ := (hlow.and hupp).exists_forall_of_atTop
  refine ⟨x,fun X hX => ?_⟩
  have he : ((Icc 1 ⌊X / (c * log X)⌋₊).filter fun d : ℕ =>
      Odd d ∧ Squarefree d ∧
      ¬∃ n : ℕ, X < (n : ℝ) ∧ (n : ℝ) ≤ C * X ∧ Odd n ∧ Squarefree n ∧ d ∣ n) =
      zeroColumns X (C*X) (X/(c * log X)) := by
    ext d
    simp only [zeroColumns,mem_filter,silent,mem_shellRows]
    constructor
    · rintro ⟨hm,ho,hs,hn⟩
      exact ⟨hm,ho,hs,fun n h hd =>
        hn ⟨n,h.1,h.2.1,h.2.2.1,h.2.2.2,hd⟩⟩
    · rintro ⟨hm,ho,hs,hn⟩
      refine ⟨hm,ho,hs,?_⟩
      rintro ⟨n,h₁,h₂,h₃,h₄,hd⟩
      exact hn n ⟨h₁,h₂,h₃,h₄⟩ hd
  dsimp only
  rw [he]
  exact hx X hX

theorem short_input_internal (H : shortIntervalInput) :
    ∀ δ : ℝ, 0 < δ → ∃ θ : ℝ, 1/20 < θ ∧ θ < 1/20 + δ ∧
      sparseExceptions (primeMiss θ) := by
    intro δ hδ
    obtain ⟨θ,hθ,hθ',A,hA,N₀,hN⟩ := H δ hδ
    refine ⟨θ,hθ,hθ',A,hA,eventually_atTop.mpr ⟨N₀,?_⟩⟩
    intro N h
    have heq : ((Ioo N (2*N)).filter (primeMiss θ)) =
        ((Ioo N (2*N)).filter fun n : ℕ =>
          ¬∃ p : ℕ, p.Prime ∧ n ≤ p ∧ (p : ℝ) ≤ n + (n : ℝ)^θ) := by
      ext n
      simp only [mem_filter,primeMiss]
    rw [heq]
    exact hN N h

/-- The analytic input is an ordinary mathematical hypothesis. -/
theorem short_interval_recovery_verified : shortIntervalRecoveryStatement := by
  intro H C ε hC he
  have hj := short_input_internal H
  obtain ⟨x,hx⟩ := (integer_inverse_jia_reduction hC he hj).exists_forall_of_atTop
  refine ⟨max x 2,?_⟩
  intro X hX
  obtain ⟨hx',hx₂⟩ := max_le_iff.mp hX
  have hp : 0 < log X := log_pos (by linarith)
  let D := X/(log X)^(20/19 + ε)
  have h₀ : 0 ≤ D := by
    have hx₀ : 0 < X := by linarith
    unfold D
    positivity
  dsimp only
  intro d hd hd' ho hf
  obtain ⟨c,hc⟩ := hx X hx' _ (Nat.floor_le h₀) d hd (Nat.le_floor hd') ho hf
  let S := shellRows X (C*X)
  let f : ℕ → ℤ := fun n => if h : n ∈ S then c ⟨n,h⟩ else 0
  refine ⟨f,?_⟩
  intro e he he' heo hef
  change (∑ n ∈ S with e ∣ n, f n) = _
  refine Eq.trans ?_ (hc e he (Nat.le_floor he') heo hef)
  rw [sum_filter, ← sum_attach S (fun n => if e ∣ n then f n else 0)]
  change (∑ n : ↥S, if e ∣ n.val then f n.val else 0) = _
  exact sum_congr rfl fun n _ => by simp [f,n.property]


theorem recovery_of_except {X C D L : ℝ} {B : Finset ℕ} (hD : 1 ≤ D)
    (hB : B ⊆ Icc 1 ⌊D⌋₊) (hc : (B.card : ℝ) ≤ L)
    (hi : InverseExcept X (C*X) ⌊D⌋₊ B) : recoveryAfterRemoval X C D L := by
  let T := B.filter fun d => Odd d ∧ Squarefree d
  dsimp only [recoveryAfterRemoval]
  refine ⟨T,?_,(Nat.cast_le.mpr (card_filter_le ..)).trans hc,?_⟩
  · intro d hd
    obtain ⟨hb,ho,hf⟩ := mem_filter.mp hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hB hb)
    exact ⟨h₁,(Nat.le_floor_iff (by linarith : 0 ≤ D)).mp h₂,ho,hf⟩
  intro d hd hd' ho hf hn
  obtain ⟨c,hc⟩ := hi d hd (Nat.le_floor hd') ho hf
    (fun h => hn (mem_filter.mpr ⟨h,ho,hf⟩))
  let S := shellRows X (C*X)
  let f : ℕ → ℤ := fun n => if h : n ∈ S then c ⟨n,h⟩ else 0
  refine ⟨f,?_⟩
  intro e he he' heo hef heB
  change (∑ n ∈ S with e ∣ n, f n) = _
  refine Eq.trans ?_ (hc e he (Nat.le_floor he') heo hef
    (fun h => heB (mem_filter.mpr ⟨h,heo,hef⟩)))
  rw [sum_filter, ← sum_attach S (fun n => if e ∣ n then f n else 0)]
  change (∑ n : ↥S, if e ∣ n.val then f n.val else 0) = _
  exact sum_congr rfl fun n _ => by simp [f,n.property]

theorem almost_inverse_verified : almostInverseStatement := by
  intro C A hC hA
  obtain ⟨y,hy⟩ := (integer_inverse_almost hC hA).exists_forall_of_atTop
  refine ⟨y,?_⟩
  intro X D hD hDX hY
  have hd₀ := zero_lt_one.trans_le hD
  have hx := hd₀.trans_le hDX
  have hle : (⌊D⌋₊ : ℝ) ≤ X / (X/D) := by
    rw [show X/(X/D) = D by field_simp]
    exact Nat.floor_le hd₀.le
  obtain ⟨B,hB,hcard,hi⟩ := hy (X/D) hY X hx _ hle
  exact recovery_of_except hD hB
    (hcard.trans (div_le_div_of_nonneg_right (Nat.floor_le hd₀.le) (by positivity))) hi

theorem short_interval_removal_verified : shortIntervalRemovalStatement := by
  intro H C ε hC he
  obtain ⟨y,hy⟩ := (integer_inverse_almost_jia_reduction hC he
    (short_input_internal H)).exists_forall_of_atTop
  refine ⟨y,?_⟩
  intro X D hD hDX hY
  have hd₀ := zero_lt_one.trans_le hD
  have hx := hd₀.trans_le hDX
  have hle : (⌊D⌋₊ : ℝ) ≤ X / (X/D) := by
    rw [show X/(X/D) = D by field_simp]
    exact Nat.floor_le hd₀.le
  obtain ⟨B,hB,hcard,hi⟩ := hy (X/D) hY X hx _ hle
  exact recovery_of_except hD hB
    (hcard.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hd₀.le) (Real.exp_pos _).le)) hi

end
end Goldbach
