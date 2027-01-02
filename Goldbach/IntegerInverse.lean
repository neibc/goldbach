module

public import Goldbach.GapRecovery
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A left inverse over the integers

Apply coefficient recovery with values in the additive group obtained by
quotienting integer sequences by the span of the incidence rows. The
columns are recovered even in this quotient, so each unit vector is an
integer combination of rows.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

def shellRows (X Z : ℝ) : Finset ℕ :=
  (range (⌊Z⌋₊+1)).filter fun n => X < (n : ℝ) ∧ (n : ℝ) ≤ Z ∧ Odd n ∧ Squarefree n

theorem mem_shellRows {X Z : ℝ} {n : ℕ} :
    n ∈ shellRows X Z ↔ X < (n : ℝ) ∧ (n : ℝ) ≤ Z ∧ Odd n ∧ Squarefree n := by
  rw [shellRows, mem_filter]
  exact ⟨And.right,fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.2.1)),h⟩⟩

def unitColumn (B : Finset ℕ) (d : ℕ) : ℕ → ℤ :=
  fun e => if d = e ∧ e ∉ B then 1 else 0

def incidenceRow (B : Finset ℕ) (D n : ℕ) : ℕ → ℤ :=
  ∑ d ∈ Icc 1 D, if d ∣ n then unitColumn B d else 0

theorem incidenceRow_apply {e D : ℕ} {B : Finset ℕ} (hB : e ∉ B) (he : 1 ≤ e) (he' : e ≤ D) (n : ℕ) :
    incidenceRow B D n e = if e ∣ n then 1 else 0 := by
  rw [incidenceRow, Finset.sum_apply (M := fun _ : ℕ => ℤ) e, sum_eq_single_of_mem e (mem_Icc.mpr ⟨he,he'⟩)]
  · split <;> simp [unitColumn, *]
  · intro d _ h
    split <;> simp [unitColumn, h]

/-- For each column there is an integer combination of rows evaluating
to 1 on that column and 0 on every other column. The left inverse is
allowed to depend on the interval and cutoff. -/
def IntegerInverse (X Z : ℝ) (D : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ D → Odd d → Squarefree d →
    ∃ c : ↥(shellRows X Z) → ℤ, ∀ e : ℕ, 1 ≤ e → e ≤ D → Odd e → Squarefree e →
      (∑ n : ↥(shellRows X Z), if e ∣ n.val then c n else 0) =
        if d = e then 1 else 0

/-- Retain all the odd squarefree columns outside B. -/
def InverseExcept (X Z : ℝ) (D : ℕ) (B : Finset ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ D → Odd d → Squarefree d → d ∉ B →
    ∃ c : ↥(shellRows X Z) → ℤ, ∀ e : ℕ, 1 ≤ e → e ≤ D → Odd e → Squarefree e → e ∉ B →
      (∑ n : ↥(shellRows X Z), if e ∣ n.val then c n else 0) =
        if d = e then 1 else 0

theorem integer_inverse_selected {B : Finset ℕ} {X Z Y : ℝ} {D : ℕ} {s : ℕ → ℕ}
    (hY : 2 ≤ Y) (hdx : (D : ℝ) ≤ X)
    (hs : ∀ x : ℕ, x.Prime → Y < (x : ℝ) → (s x).Prime ∧ x < s x)
    (hq : ∀ d : ℕ, 1 ≤ d → d ≤ D → Odd d → Squarefree d → d ∉ B → gapTest X Z Y s d) :
    InverseExcept X Z D B := by
  let v : ↥(shellRows X Z) → ℕ → ℤ := fun n => incidenceRow B D n.val
  let P : Submodule ℤ (ℕ → ℤ) := Submodule.span ℤ (Set.range v)
  let b := fun d => P.mkQ (unitColumn B d)
  have hz (n : ℕ) (hlo : X < (n : ℝ)) (hhi : (n : ℝ) ≤ Z)
      (ho : Odd n) (hf : Squarefree n) :
      (∑ d ∈ Icc 1 D, if d ∣ n then b d else 0) = 0 := by
    have hn : n ∈ shellRows X Z := mem_shellRows.mpr ⟨hlo,hhi,ho,hf⟩
    have hm : incidenceRow B D n ∈ P :=
      Submodule.subset_span (show incidenceRow B D n ∈ Set.range v from ⟨⟨n,hn⟩,rfl⟩)
    have hrow : P.mkQ (incidenceRow B D n) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hm
    rw [incidenceRow, map_sum] at hrow
    refine Eq.trans ?_ hrow
    refine sum_congr rfl fun d _ => ?_
    by_cases h : d ∣ n <;> simp [b, h]
  intro d hd hd' ho hf hdB
  have hsupport : ∀ e : ℕ, 1 ≤ e → e ≤ D → Odd e → Squarefree e → b e ≠ 0 →
      gapTest X Z Y s e := by
    intro e he he' ho hf hn
    apply hq e he he' ho hf
    intro heB
    have hz' : unitColumn B e = 0 := by
      funext j
      by_cases hj : e = j
      · subst j
        simp [unitColumn,heB]
      · simp [unitColumn,hj]
    exact hn (by simp [b,hz'])
  have h := divisor_recovery_selected hY hdx hs b hsupport hz d hd hd' ho hf
  have hm : unitColumn B d ∈ Submodule.span ℤ (Set.range v) :=
    (Submodule.Quotient.mk_eq_zero P).mp h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  refine ⟨c, ?_⟩
  intro e he he' _ _ heB
  have hval := congrFun hc e
  simp only [unitColumn,heB,not_false_eq_true,and_true] at hval
  rw [Finset.sum_apply (M := fun _ : ℕ => ℤ) e] at hval
  refine Eq.trans (sum_congr rfl fun n _ => ?_) hval
  rw [Pi.smul_apply (M := fun _ : ℕ => ℤ)]
  change (if e ∣ n.val then c n else 0) = c n • incidenceRow B D n.val e
  rw [incidenceRow_apply heB he he']
  split <;> simp

theorem integer_inverse_of_gaps {X Z Y : ℝ} {D : ℕ} {s : ℕ → ℕ}
    (hY : 2 ≤ Y) (hdx : (D : ℝ) ≤ X)
    (hs : ∀ x : ℕ, x.Prime → Y < (x : ℝ) → (s x).Prime ∧ x < s x)
    (hq : gapSupply X Z Y D s) : IntegerInverse X Z D := by
  have h := integer_inverse_selected (B := ∅) hY hdx hs
    (fun d h₁ h₂ h₃ h₄ _ => hq d h₁ h₂ h₃ h₄)
  intro d hd hd' ho hf
  obtain ⟨c,hc⟩ := h d hd hd' ho hf (notMem_empty d)
  exact ⟨c,fun e h₁ h₂ h₃ h₄ => hc e h₁ h₂ h₃ h₄ (notMem_empty e)⟩

end
end Goldbach
