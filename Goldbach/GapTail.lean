module

public import Goldbach.PrimeMoment
public import Goldbach.LogRecovery

/-!
# Removing the columns that fail the prime test

The sum of log(p⁺/p) divided by p telescopes after a pointwise
comparison. Combined with the finite moment inequality this makes
large total costs rare. The primes not charged to the moment may
carry a small total cost, uniformly over all eligible columns.
-/

@[expose] public section

open Finset Filter Real Topology
open scoped Classical
namespace Goldbach
noncomputable section

theorem gapCost_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ gapCost p :=
  sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (nextAfter_spec p).1.le))

theorem gapCost_telescope {p : ℕ} (hp : p.Prime) :
    gapCost p / p ≤ 2/(p : ℝ) - 2/nextAfter p := by
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hs₀ : 0 < (nextAfter p : ℝ) := Nat.cast_pos.mpr (nextAfter_spec p).2.pos
  have hps : (p : ℝ) ≤ nextAfter p := Nat.cast_le.mpr (nextAfter_spec p).1.le
  have hsp : (nextAfter p : ℝ) ≤ 2*p := by exact_mod_cast nextAfter_double hp.pos
  refine (div_le_div_of_nonneg_right (gapCost_linear hp.pos) hp₀.le).trans ?_
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hps) (sub_nonneg.mpr hsp)]

theorem gaps_weighted_sum (P : Finset ℕ) {Y : ℝ} (hY : 0 < Y)
    (hp : ∀ p ∈ P, p.Prime ∧ Y ≤ (p : ℝ)) :
    (∑ p ∈ P, gapCost p / p) ≤ 2/Y := by
  induction P using Finset.induction_on_min generalizing Y with
  | empty => simp only [sum_empty]; positivity
  | insert p P hmin ih =>
    have hnot : p ∉ P := fun h => (hmin _ h).false
    obtain ⟨hp',hle⟩ := hp p (mem_insert_self _ _)
    rw [sum_insert hnot]
    have htail := ih (Nat.cast_pos.mpr (nextAfter_spec p).2.pos) (by
      intro q hq
      have hq' := (hp q (mem_insert_of_mem hq)).1
      exact ⟨hq',Nat.cast_le.mpr (nextAfter_le hq' (hmin q hq))⟩)
    exact (add_le_add (gapCost_telescope hp') htail).trans
      (by rw [sub_add_cancel]; exact div_le_div_of_nonneg_left (by norm_num) hY hle)

/-- Equality between the sum over prime factors and a divisibility sum
over a fixed common set of primes. -/
theorem gap_prime_cost {D d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ D)
    (Y : ℝ) (g : ℕ → ℝ) :
    primeCost (primeSlice Y D) g d =
      ∑ p ∈ d.primeFactors with Y < (Nat.cast p : ℝ), g p := by
  unfold primeCost
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  rw [mem_filter,mem_filter,mem_primeSlice,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hpr,hy,_⟩,hpd⟩
    exact ⟨⟨hpr,hpd,Nat.ne_of_gt hd⟩,hy⟩
  · rintro ⟨⟨hpr,hpd,_⟩,hy⟩
    exact ⟨⟨hpr,hy,Nat.cast_le.mpr ((Nat.le_of_dvd hd hpd).trans hd')⟩,hpd⟩

theorem gapTest_of_total {C X Y : ℝ} {D d : ℕ} (hC : 1 < C)
    (hY : 2 ≤ Y) (hp : primeSupply 1 Y (√C)) (hD : (D : ℝ) ≤ X/Y)
    (hd : 1 ≤ d) (hd' : d ≤ D) (hf : Squarefree d)
    (ht : primeCost (primeSlice Y D) gapCost d ≤ log C / 2) :
    gapTest X (C*X) Y nextAfter d := by
  have hY₀ : 0 < Y := by linarith
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc := zero_lt_one.trans hC
  have hdy := (le_div_iff₀ hY₀).mp ((Nat.cast_le.mpr hd').trans hD)
  have hYd := (le_div_iff₀' hd₀).mpr hdy
  obtain ⟨q,hq,_,hl,hu⟩ := hp _ hYd ∅ (by simp)
  refine ⟨q,hq,hYd.trans_lt hl,(div_lt_iff₀' hd₀).mp hl,?_⟩
  have hp₀ : 0 < (raisedProduct Y nextAfter d.primeFactors : ℝ) :=
    Nat.cast_pos.mpr (raisedProduct_positive fun p h => (Nat.mem_primeFactors.mp h).1)
  have hprod : (raisedProduct Y nextAfter d.primeFactors : ℝ) ≤ √C * d := by
    rw [gap_prime_cost hd hd', ← raisedProduct_log _ hf] at ht
    have ht₀ := Real.sqrt_pos.mpr hc
    rw [← log_le_log_iff hp₀ (mul_pos ht₀ hd₀),log_mul ht₀.ne' hd₀.ne',Real.log_sqrt hc.le]
    linarith
  calc
    _ ≤ (√C * d) * (√C * (X/d)) :=
      mul_le_mul hprod hu (Nat.cast_nonneg _) (by positivity)
    _ = (√C)^2 * X := by field_simp
    _ = C * X := by rw [Real.sq_sqrt hc.le]

/-- A cost g, bounded by b, may leave a small remainder. The columns
where its sum exceeds the threshold are discarded. -/
theorem inverse_except_cost {C X Y b : ℝ} {D : ℕ} (hC : 1 < C) (hx : 0 < X)
    (hY : 2 ≤ Y) (hp : primeSupply 1 Y (√C)) (hD : (D : ℝ) ≤ X/Y)
    (hb : 0 < b) (ha : 4 ≤ (log C / 4) * log Y) (g : ℕ → ℝ)
    (hg : ∀ p ∈ primeSlice Y D, 0 ≤ g p ∧ g p ≤ b ∧ g p ≤ gapCost p)
    (hr : ∀ d : ℕ, 1 ≤ d → d ≤ D → Odd d → Squarefree d →
      primeCost (primeSlice Y D) gapCost d ≤ primeCost (primeSlice Y D) g d + log C / 4) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 D ∧
      (B.card : ℝ) ≤ D * exp (-(log C / 4 / 2) * log Y / b) ∧
      InverseExcept X (C*X) D B := by
  let P := primeSlice Y D
  have hpf : ∀ p ∈ P, p.Prime ∧ Y ≤ (p : ℝ) :=
    fun p h => ⟨(mem_primeSlice.mp h).1,(mem_primeSlice.mp h).2.1.le⟩
  have hs : (∑ p ∈ P, g p / p) ≤ 2/Y :=
    (sum_le_sum (s := P) fun p h =>
      div_le_div_of_nonneg_right (hg p h).2.2 (Nat.cast_nonneg p)).trans
        (gaps_weighted_sum P (by linarith) hpf)
  let B := aboveCost P g D (log C / 4)
  refine ⟨B,filter_subset _ _,few_above_cost (fun p h => (hpf p h).1) D
    (by linarith : 1 < Y) hb ha (fun p h => ⟨(hg p h).1,(hg p h).2.1⟩) hs,?_⟩
  apply integer_inverse_selected hY (hD.trans (div_le_self hx.le (by linarith)))
    (s := nextAfter) (fun x _ _ => ⟨(nextAfter_spec x).2,(nextAfter_spec x).1⟩)
  intro d hd hd' ho hf he
  apply gapTest_of_total hC hY hp hD hd hd' hf
  have hh : primeCost (primeSlice Y D) g d ≤ log C / 4 :=
    le_of_not_gt fun h => he (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hd'⟩,h⟩)
  linarith [hr d hd hd' ho hf]

theorem fixed_gap_limit {b : ℝ} (hb : 0 < b) :
    ∀ᶠ Y : ℝ in atTop, ∀ p : ℕ, p.Prime → Y < (p : ℝ) → gapCost p ≤ b := by
  filter_upwards [eventual_primeSupply 1 (Real.one_lt_exp_iff.mpr hb)] with Y h
  intro p hp hy
  obtain ⟨q,hq,_,hl,hu⟩ := h _ hy.le ∅ (by simp)
  have hq' : (nextAfter p : ℝ) ≤ q :=
    Nat.cast_le.mpr (nextAfter_le hq (by exact_mod_cast hl))
  have hs₀ : 0 < (nextAfter p : ℝ) := Nat.cast_pos.mpr (nextAfter_spec p).2.pos
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have he := log_le_log hs₀ (hq'.trans hu)
  rw [log_mul (exp_pos _).ne' hp₀.ne', log_exp] at he
  exact sub_le_iff_le_add.mpr he

theorem supplied_cost_scale {C : ℝ} (hC : 1 < C) :
    ∀ᶠ Y : ℝ in atTop, 2 ≤ Y ∧ primeSupply 1 Y (√C) ∧ 4 ≤ (log C / 4) * log Y := by
  have h₁ : 1 < √C := by
    have h := Real.sq_sqrt (zero_lt_one.trans hC).le
    nlinarith [Real.sqrt_nonneg C]
  have hp := log_pos hC
  exact (eventually_ge_atTop 2).and ((eventual_primeSupply 1 h₁).and
    ((tendsto_log_atTop.const_mul_atTop (by positivity : 0 < log C / 4)).eventually
      (eventually_ge_atTop 4)))

/-- Unconditional. For every fixed A > 0 the number of removed columns
is at most D / Y^A, uniformly once Y is large in terms of A and C. -/
theorem integer_inverse_almost {C A : ℝ} (hC : 1 < C) (hA : 0 < A) :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ, 0 < X → ∀ D : ℕ, (D : ℝ) ≤ X/Y →
      ∃ B : Finset ℕ, B ⊆ Icc 1 D ∧
        (B.card : ℝ) ≤ D / Y^A ∧ InverseExcept X (C*X) D B := by
  have hlog := log_pos hC
  let b := (log C / 4 / 2) / A
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [supplied_cost_scale hC, fixed_gap_limit hb] with Y hY hgap
  obtain ⟨hY,hp,ha⟩ := hY
  intro X hX D hD
  have hg : ∀ p ∈ primeSlice Y D, 0 ≤ gapCost p ∧ gapCost p ≤ b ∧ gapCost p ≤ gapCost p := by
    intro p h
    obtain ⟨hp,hy,_⟩ := mem_primeSlice.mp h
    exact ⟨gapCost_nonneg hp,hgap p hp hy,le_rfl⟩
  obtain ⟨B,hB,hcard,hInv⟩ := inverse_except_cost hC hX hY hp hD hb ha gapCost hg
    (fun _ _ _ _ _ => le_add_of_nonneg_right (by positivity))
  refine ⟨B,hB,?_,hInv⟩
  have hy : 0 < Y := by linarith
  rw [show -(log C / 4 / 2) * log Y / b = -(log Y * A) by
    unfold b; field_simp, Real.exp_neg, ← Real.rpow_def_of_pos hy,← div_eq_mul_inv] at hcard
  exact hcard

def shortCost (θ : ℝ) (p : ℕ) : ℝ :=
  if largeGap θ p then 0 else gapCost p

theorem shortCost_remainder {θ C : ℝ} (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hC : 1 < C) (hs : reciprocalTail (primeMiss θ)) :
    ∀ᶠ Y : ℝ in atTop, ∀ D d : ℕ,
      primeCost (primeSlice Y D) gapCost d ≤
      primeCost (primeSlice Y D) (shortCost θ) d + log C / 4 := by
  have hlog := log_pos hC
  obtain ⟨M,hM⟩ := largeGap_total ht ht' hs (show 0 < log C/4 by positivity)
  filter_upwards [eventually_ge_atTop (M : ℝ)] with Y hy
  intro D d
  let P := (primeSlice Y D).filter fun p => p ∣ d
  have hsum : (∑ p ∈ P with largeGap θ p, gapCost p) < log C/4 := by
    apply hM
    intro p h
    obtain ⟨hp,hg⟩ := mem_filter.mp h
    obtain ⟨hpp,hpY,_⟩ := mem_primeSlice.mp (mem_filter.mp hp).1
    exact ⟨hpp,by exact_mod_cast hy.trans_lt hpY,hg⟩
  have he : (∑ p ∈ P, shortCost θ p) =
      ∑ p ∈ P with ¬largeGap θ p, gapCost p := by
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : largeGap θ p <;> simp [shortCost,h]
  change (∑ p ∈ P, gapCost p) ≤ (∑ p ∈ P, shortCost θ p) + _
  rw [he,← sum_filter_add_sum_filter_not P (largeGap θ)]
  linarith

theorem integer_inverse_almost_of_tail {C θ : ℝ} (hC : 1 < C)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hs : reciprocalTail (primeMiss θ)) :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ, 0 < X → ∀ D : ℕ, (D : ℝ) ≤ X/Y →
      ∃ B : Finset ℕ, B ⊆ Icc 1 D ∧
        (B.card : ℝ) ≤ D * exp (-(log C / 32) * Y^(1-θ) * log Y) ∧
        InverseExcept X (C*X) D B := by
  filter_upwards [supplied_cost_scale hC,shortCost_remainder ht ht' hC hs] with Y hY hrem
  obtain ⟨hY,hp,ha⟩ := hY
  have hy : 0 < Y := by linarith
  intro X hx D hd
  let b := 4 * Y^(θ-1)
  have hb : 0 < b := by unfold b; positivity
  have hg : ∀ p ∈ primeSlice Y D, 0 ≤ shortCost θ p ∧
      shortCost θ p ≤ b ∧ shortCost θ p ≤ gapCost p := by
    intro p h
    obtain ⟨hpp,hpy,_⟩ := mem_primeSlice.mp h
    unfold shortCost
    split
    · exact ⟨le_rfl,hb.le,gapCost_nonneg hpp⟩
    · rename_i hn
      exact ⟨gapCost_nonneg hpp,smallGap_bound ht' hy hpy hn,le_rfl⟩
  obtain ⟨B,hB,hcard,hInv⟩ := inverse_except_cost hC hx hY hp hd hb ha (shortCost θ) hg
    (fun d _ _ _ _ => hrem D d)
  refine ⟨B,hB,?_,hInv⟩
  have he : -(log C / 4 / 2) * log Y / b = -(log C / 32) * Y^(1-θ) * log Y := by
    unfold b
    rw [show θ-1 = -(1-θ) by ring,Real.rpow_neg hy.le,div_mul_eq_div_div,div_inv_eq_mul]
    ring
  rwa [he] at hcard

/-- With the same hypothesis on almost all short intervals as in the
full recovery result, the number of discarded columns has the stronger
exponential estimate for every fixed ε > 0. -/
theorem integer_inverse_almost_jia_reduction {C ε : ℝ} (hC : 1 < C) (he : 0 < ε)
    (hj : ∀ δ : ℝ, 0 < δ → ∃ θ : ℝ, 1/20 < θ ∧ θ < 1/20 + δ ∧
      sparseExceptions (primeMiss θ)) :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ, 0 < X → ∀ D : ℕ, (D : ℝ) ≤ X/Y →
      ∃ B : Finset ℕ, B ⊆ Icc 1 D ∧
        (B.card : ℝ) ≤ D * exp (-(Y^(19/20 - ε) * log Y)) ∧
        InverseExcept X (C*X) D B := by
  obtain ⟨θ,ht,hθ,hs⟩ := hj (min ε (1/2)) (by positivity)
  have h₁ := min_le_right ε (1/2)
  have h₂ := min_le_left ε (1/2)
  have hcoef := log_pos hC
  let u := (1-θ)-(19/20-ε)
  have hu : 0 < u := by unfold u; linarith
  filter_upwards [integer_inverse_almost_of_tail hC (by linarith : 0 ≤ θ)
    (by linarith : θ ≤ 1) (reciprocalTail_of_sparse hs),
    (tendsto_rpow_atTop hu).eventually (eventually_ge_atTop (32 / log C)),
    eventually_gt_atTop 1] with Y h hY hy
  intro X hx D hd
  obtain ⟨B,hB,hcard,hInv⟩ := h X hx D hd
  refine ⟨B,hB,hcard.trans ?_,hInv⟩
  change 32 / log C ≤ Y ^ u at hY
  have hpow : 1 ≤ (log C/32)*Y^u := by linarith [(div_le_iff₀ hcoef).mp hY]
  have hpy := zero_lt_one.trans hy
  have hys : Y^(19/20-ε) ≤ log C / 32 * Y^(1-θ) := by
    have he' : (1-θ) = u + (19/20-ε) := by unfold u; ring
    rw [he', Real.rpow_add hpy,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hpow
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hys (log_nonneg hy.le)

end
end Goldbach
