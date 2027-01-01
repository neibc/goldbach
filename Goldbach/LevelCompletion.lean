module

public import Goldbach.LevelSelection
public import Goldbach.Completion

/-!
# A local tolerance and a count of exceptions

A small number of exceptional values on the original dyadic interval
becomes a small reciprocal error on the squarefree products. The common
tolerance is subtracted before summing, so it incurs no logarithmic loss.
-/

@[expose] public section

open Filter Finset Real
open scoped Classical
namespace Goldbach
noncomputable section

def IsBoundedCover (X : ℝ) (F : ℕ → ℝ) : Prop :=
  (∀ n ∈ oddFree X, 0 ≤ F n ∧ F n ≤ 1) ∧ (∀ p ∈ oddFree X, p.Prime → F p = 1)

def farTerms (X : ℝ) (F : ℕ → ℝ) (A : Finset ℝ) (τ : ℝ) :=
  (oddFree X).filter fun n => ∀ a ∈ A, τ ≤ |F n - a|

def farMass (X : ℝ) (F : ℕ → ℝ) (A : Finset ℝ) (τ : ℝ) :=
  log X / X * (farTerms X F A τ).card

/-- Move the finite-level error through prime completion. -/
theorem completion_fit {X ε : ℝ} {A : Finset ℝ} {c F : ℕ → ℝ} {D : ℕ}
    (hx : 4 ≤ X) (hd : (D:ℝ) ≤ √X) (hF : IsBoundedCover X F)
    (hcount : ∀ m ∈ smallFree X, (1/4 : ℝ) / m ≤ log X / X * (completionPrimes (X / m)).card)
    (hA : 0 ∈ A) (hε : 0 < ε) (he : approxError X c D F < ε / 8)
    (hn : farMass X F A ε < ε / 8) :
    LevelFit X c D A ε := by
  have hbase := (completion_cost (c := c) hx hcount hd
    ⟨fun n h => (hF.1 n h).1, hF.2⟩).1
  have hmin : ∀ m : ℕ, ∃ a ∈ A, ∀ b ∈ A,
      |divisorSum c D m - a| ≤ |divisorSum c D m - b| :=
    fun m => exists_min_image A (fun a => |divisorSum c D m - a|) ⟨0,hA⟩
  choose g hg hbest using hmin
  let s := fun m => max 0 (|divisorSum c D m - g m| - ε)
  let bad := fun n => ∀ a ∈ A, ε ≤ |F n - a|
  let e := fun n => |F n - divisorSum c D n|
  let r := fun n => e n + if bad n then (1 : ℝ) else 0
  have hr : ∀ n ∈ oddFree X, 0 ≤ r n := by
    intro n _
    unfold r e
    split <;> positivity
  have hs : ∀ m, 0 ≤ s m := fun _ => le_max_left _ _
  have ht : ∀ m ∈ smallFree X, ∀ q : ℕ, q.Prime → D < q → m < q → m * q ∈ oddFree X →
      m * q ∈ oddFree X ∧ s m ≤ r (m * q) := by
    intro m _ q hp hq _ hm
    refine ⟨hm, max_le (hr _ hm) ?_⟩
    unfold r e
    rw [completion_divisorSum c hp hq,abs_sub_comm (F _)]
    split
    · have h0 := hbest m 0 hA
      have htr := abs_sub_le (divisorSum c D m) (F (m*q)) 0
      rw [sub_zero,sub_zero,abs_of_nonneg (hF.1 _ hm).1] at htr
      rw [sub_zero] at h0
      linarith only [h0, htr, (hF.1 _ hm).2, hε]
    · rename_i h
      unfold bad at h
      push Not at h
      obtain ⟨a,ha,hclose⟩ := h
      linarith only [hbest m a ha, abs_sub_le (divisorSum c D m) (F (m*q)) a, hclose]
  have hsum := completion_transfer hx hd hcount (Subset.refl (smallFree X)) s r
    (fun m _ => hs m) hr ht
  have hcost : log X / X * ∑ n ∈ oddFree X, r n =
      approxError X c D F + farMass X F A ε := by
    unfold r
    rw [sum_add_distrib, sum_boole, mul_add]
    rfl
  rw [hcost] at hsum
  refine ⟨by linarith only [hbase,he,hε],g,s,hg,?_,by linarith only [hsum,he,hn]⟩
  intro m _
  have h : |divisorSum c D m - g m| - ε ≤ s m := le_max_right _ _
  exact ⟨hs m, by linarith only [h]⟩

end
end Goldbach
