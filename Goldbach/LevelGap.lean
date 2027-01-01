module

public import Goldbach.LevelBands
public import Goldbach.LevelCompletion

/-!
# Uniform separation from a bounded number of levels

The fixed-grid input is needed for each fixed finite alphabet. Compactness
makes the final separation uniform over all choices of h real levels.
There is no minimum-spacing hypothesis on the levels.
-/

@[expose] public section

open Filter Finset Real
open scoped Classical
namespace Goldbach
noncomputable section

theorem farMass_mono {X ε η : ℝ} (hx : 1 ≤ X) (F : ℕ → ℝ) {A B : Finset ℝ}
    (hab : ∀ x ∈ A, ∃ y ∈ B, ε + |x - y| ≤ η) :
    farMass X F B η ≤ farMass X F A ε := by
  have hsub : farTerms X F B η ⊆ farTerms X F A ε := by
    intro n hn
    obtain ⟨ho,hfar⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨ho,?_⟩
    intro x h
    obtain ⟨y,hy,hclose⟩ := hab x h
    linarith only [hclose, hfar y hy, abs_sub_le (F n) x y]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
    (div_nonneg (log_nonneg hx) (zero_le_one.trans hx))

/-- Fixed levels. The event is uniform over all coefficient vectors and
covers of bounded semiprime mass. Including 0 simplifies the fallback
label on exceptional inputs. -/
theorem fixed_levels {α β : ℝ} {A : Finset ℝ} (ha : 0 < α) (hb : α < 1/2)
    (hβ : 0 < β) (hβ' : β < 1/2) (hg : RigidGrid A (α / β)) (hA : 0 ∈ A) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (c F : ℕ → ℝ),
      (D : ℝ) ≤ X ^ α → IsBoundedCover X F → semiMass X F ≤ M →
      approxError X c D F < ε → ε ≤ farMass X F A ε := by
  obtain ⟨η,hη,hp⟩ := level_prime_mass ha hβ hβ' hg (4 * (M + 1))
  let ε := min 1 (η / 8)
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have heη : ε ≤ η / 8 := min_le_right _ _
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), completion_count, hp] with X hx hcount hmass
  intro D c F hd hF hM he
  by_contra! hfar
  have hx' : 1 ≤ X := by linarith
  have hd' : (D : ℝ) ≤ √X := by
    rw [sqrt_eq_rpow]
    exact hd.trans (rpow_le_rpow_of_exponent_le hx' hb.le)
  have he' := he.trans_le heη
  have hfar' : farMass X F A η < η / 8 := by
    refine lt_of_le_of_lt (farMass_mono hx' F ?_) (hfar.trans_le heη)
    intro a ha'
    exact ⟨a,ha',by rw [sub_self,abs_zero]; linarith⟩
  have hfit := completion_fit hx hd' hF hcount hA hη he' hfar'
  have hlow := hmass D c hd hfit
  have hu := (completion_cost (c := c) hx hcount hd'
    ⟨fun n h => (hF.1 n h).1,hF.2⟩).2
  unfold pWeight at hlow
  linarith only [hlow,hu,hM,he,show ε ≤ 1 from min_le_left _ _]

/-- Reduce arbitrary real centers to the compact unit cube. -/
def clampLevel (a : ℝ) : ℝ := min 1 (max 0 a)

theorem clampLevel_nearer {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (a : ℝ) :
    |x - clampLevel a| ≤ |x - a| := by
  unfold clampLevel
  rcases le_total a 0 with ha | ha
  · rw [max_eq_left ha,min_eq_right zero_le_one,sub_zero,abs_of_nonneg h.1]
    linarith [le_abs_self (x - a)]
  · rw [max_eq_right ha]
    rcases le_total a 1 with hb | hb
    · rw [min_eq_right hb]
    · rw [min_eq_left hb,abs_of_nonpos (by linarith [h.2] : x - 1 ≤ 0)]
      linarith [neg_le_abs (x - a)]


theorem clampLevel_mass {X ε : ℝ} (hx : 1 ≤ X) {F : ℕ → ℝ} (hf : IsBoundedCover X F)
    {h : ℕ} (z : Fin h → ℝ) :
    farMass X F (univ.image fun i => clampLevel (z i)) ε ≤ farMass X F (univ.image z) ε := by
  have hsub : farTerms X F (univ.image fun i => clampLevel (z i)) ε ⊆
      farTerms X F (univ.image z) ε := by
    intro n hn
    obtain ⟨ho,hfar⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨ho,?_⟩
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (hfar _ (mem_image_of_mem _ hi)).trans (clampLevel_nearer (hf.1 n ho) _)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
    (div_nonneg (log_nonneg hx) (zero_le_one.trans hx))

/-- A single positive tolerance is enough even though the level positions
can be completely different on every interval. -/
theorem uniform_levels {α β : ℝ} (ha : 0 < α) (hb : α < 1/2)
    (hβ : 0 < β) (hβ' : β < 1/2) (hg : ∀ A : Finset ℝ, RigidGrid A (α / β))
    (M : ℝ) (h : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (c F : ℕ → ℝ),
      (D : ℝ) ≤ X ^ α → IsBoundedCover X F → semiMass X F ≤ M →
      approxError X c D F < ε → ∀ z : Fin h → ℝ, ε ≤ farMass X F (univ.image z) ε := by
  let A := fun z : Fin h → ℝ => insert 0 (univ.image z)
  have hfix := fun z : Fin h → ℝ =>
    fixed_levels ha hb hβ hβ' (hg (A z)) (mem_insert_self _ _) M
  choose τ hτ hs using hfix
  let U := fun z : Fin h → ℝ =>
    ⋂ i : Fin h, {y : Fin h → ℝ | |y i - z i| < τ z / 2}
  let K := {z : Fin h → ℝ | ∀ i, z i ∈ Set.Icc (0:ℝ) 1}
  have hc : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have ho : ∀ z, IsOpen (U z) := by
    intro z
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hcov : K ⊆ ⋃ z, U z := by
    intro z _
    refine Set.mem_iUnion.mpr ⟨z,Set.mem_iInter.mpr ?_⟩
    intro i
    change |z i - z i| < τ z / 2
    rw [sub_self,abs_zero]
    exact half_pos (hτ z)
  obtain ⟨T,hT⟩ := hc.elim_finite_subcover U ho hcov
  have hnon : T.Nonempty := by
    have h0 : (fun _ : Fin h => (0:ℝ)) ∈ K := fun _ => ⟨le_rfl,zero_le_one⟩
    obtain ⟨z,hz,_⟩ := Set.mem_iUnion₂.mp (hT h0)
    exact ⟨z,hz⟩
  obtain ⟨v,_,hmin⟩ := T.exists_min_image τ hnon
  let ε := τ v / 2
  have hε : 0 < ε := half_pos (hτ v)
  refine ⟨ε,hε,?_⟩
  have hall := (eventually_all_finset T).mpr (fun z _ => hs z)
  filter_upwards [eventually_ge_atTop (1:ℝ), hall] with X hx hX
  intro D c F hD hF hM he z
  let y := fun i => clampLevel (z i)
  have hy : y ∈ K := by
    intro i
    exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  obtain ⟨u,hu,hnear⟩ := Set.mem_iUnion₂.mp (hT hy)
  have hsmall : ε ≤ τ u / 2 := div_le_div_of_nonneg_right (hmin u hu) (by norm_num)
  have hsmall' : ε ≤ τ u := hsmall.trans (half_le_self (hτ u).le)
  apply le_trans _ (clampLevel_mass hx hF z)
  refine (hsmall'.trans (hX u hu D c F hD hF hM (he.trans_le hsmall'))).trans ?_
  apply farMass_mono hx
  intro a ha'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
  have hclose : |y i - u i| < τ u / 2 := Set.mem_iInter.mp hnear i
  exact ⟨u i, mem_insert_of_mem (mem_image_of_mem _ hi), by linarith only [hsmall,hclose]⟩

end
end Goldbach
