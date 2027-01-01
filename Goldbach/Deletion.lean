module

public import Goldbach.PrimeShell
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-!
# Injectivity of the deletion sum

On at least 2j+1 points the sums over the j-subsets of every
(j+1)-subset determine the coefficients on the j-subsets. The
difference between exchanging two points reduces the dimension.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

theorem deletion_injective (j : ℕ) {W : Finset ℕ} (hw : 2*j+1 ≤ W.card)
    (b : Finset ℕ → ℝ)
    (hz : ∀ U ⊆ W, U.card = j+1 → deletionSum b U = 0) :
    ∀ I ⊆ W, I.card = j → b I = 0 := by
  induction j generalizing W b with
  | zero =>
    intro I _ hi
    obtain rfl := card_eq_zero.mp hi
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
    have he := hz {x} (singleton_subset_iff.mpr hx) (by simp)
    simpa only [deletionSum,sum_singleton,erase_singleton] using he
  | succ j ih =>
    intro I hi hc
    obtain ⟨x,hx,hxi⟩ := exists_mem_notMem_of_card_lt_card (show I.card < W.card by omega)
    have hsum := hz (insert x I) (insert_subset_iff.mpr ⟨hx,hi⟩)
      (by rw [card_insert_of_notMem hxi,hc])
    rw [deletionSum_insert b hxi] at hsum
    have hconst : ∀ y ∈ I, b (insert x (I.erase y)) = b I := by
      intro y hy
      have hxy : y ≠ x := by rintro rfl; contradiction
      let V := (W.erase x).erase y
      have hw' : 2*j+1 ≤ V.card := by
        unfold V
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxy,hi hy⟩),card_erase_of_mem hx]
        omega
      let c := fun J => b (insert x J) - b (insert y J)
      have hz' : ∀ U ⊆ V, U.card = j+1 → deletionSum c U = 0 := by
        intro U hu hu'
        obtain ⟨h₁,h₂⟩ := subset_erase.mp hu
        obtain ⟨h₃,h₄⟩ := subset_erase.mp h₁
        rw [show c = _ from (rfl : c = fun J => b (insert x J) - b (insert y J)),
          deletionSum_difference b h₄ h₂,
          hz _ (insert_subset_iff.mpr ⟨hx,h₃⟩) (by rw [card_insert_of_notMem h₄,hu']),
          hz _ (insert_subset_iff.mpr ⟨hi hy,h₃⟩) (by rw [card_insert_of_notMem h₂,hu']),
          sub_zero]
      have hs : I.erase y ⊆ V :=
        erase_subset_erase y (subset_erase.mpr ⟨hi,hxi⟩)
      have ht := ih hw' c hz' (I.erase y) hs (by rw [card_erase_of_mem hy,hc]; omega)
      dsimp only [c] at ht
      rwa [insert_erase hy,sub_eq_zero] at ht
    rw [sum_congr rfl hconst,sum_const,nsmul_eq_mul,← one_add_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (by positivity)

end
end Goldbach
