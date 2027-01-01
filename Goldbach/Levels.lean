module

public import Goldbach.GridRigidity
public import Goldbach.LevelGap

/-!
# A uniform obstruction for a bounded number of levels

The real levels may vary with the interval. Only their number is fixed.
For a good divisor approximation of a cover with bounded semiprime mass,
there are at least ε X / log X values at distance at least ε from every
one of the chosen levels. The conclusion is unconditional.
-/

@[expose] public section

open Filter Finset Real
open scoped Classical
namespace Goldbach
noncomputable section

theorem pad_levels {h : ℕ} {A : Finset ℝ} (ha : A.card ≤ h) :
    ∃ z : Fin h → ℝ, A ⊆ univ.image z := by
  let f := fun x : A => Fin.castLE ha (A.equivFin x)
  have hf : Function.Injective f := by
    intro x y he
    exact A.equivFin.injective (Fin.ext (congrArg (fun j : Fin h => j.val) he))
  let g := fun x : A => (x : ℝ)
  refine ⟨Function.extend f g (fun _ => 0), ?_⟩
  intro a h
  exact mem_image.mpr ⟨f ⟨a,h⟩, mem_univ _, hf.extend_apply _ _ _⟩

/-- Quantitative separation, with all the uniformities in the statement. -/
theorem finite_level_gap {α : ℝ} (ha : 0 < α) (hb : α < 1/2) (M : ℝ) (h : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (c F : ℕ → ℝ),
      (D : ℝ) ≤ X ^ α → IsBoundedCover X F → semiMass X F ≤ M →
      approxError X c D F < ε → ∀ A : Finset ℝ, A.card ≤ h → ε ≤ farMass X F A ε := by
  let β := (α + 1/2)/2
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : β < 1/2 := by unfold β; linarith
  have ha' : α / β < 1 := (div_lt_one hβ).mpr (by unfold β; linarith)
  obtain ⟨ε,hε,ht⟩ := uniform_levels ha hb hβ hβ'
    (fun A => finite_grid_rigidity A (div_pos ha hβ) ha') M h
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht] with X hx hX
  intro D c F hd hF hM he A hA
  obtain ⟨z,hz⟩ := pad_levels hA
  exact (hX D c F hd hF hM he z).trans
    (farMass_mono hx F fun a h => ⟨a,hz h,by simp⟩)

/-- A family with at most h values on the relevant integers necessarily
has unbounded normalized semiprime mass, tending to positive infinity. -/
theorem finite_level_divergence {α : ℝ} (ha : 0 < α) (hb : α < 1/2) (h : ℕ)
    {ι : Type*} {f : Filter ι} {X : ι → ℝ} {D : ι → ℕ} {c F : ι → ℕ → ℝ}
    (ht : Tendsto X f atTop) (hd : ∀ᶠ i in f, (D i : ℝ) ≤ X i ^ α)
    (hf : ∀ᶠ i in f, IsBoundedCover (X i) (F i))
    (hv : ∀ᶠ i in f, ((oddFree (X i)).image (F i)).card ≤ h)
    (he : Tendsto (fun i => approxError (X i) (c i) (D i) (F i)) f (nhds 0)) :
    Tendsto (fun i => semiMass (X i) (F i)) f atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  obtain ⟨ε,hε,hu⟩ := finite_level_gap ha hb M h
  filter_upwards [ht.eventually hu,hd,hf,hv,he.eventually (gt_mem_nhds hε)]
    with i hi hD hF hcard herr
  by_contra! hsmall
  have hfar := hi (D i) (c i) (F i) hD hF hsmall.le herr _ hcard
  have hempty : farTerms (X i) (F i) ((oddFree (X i)).image (F i)) ε = ∅ := by
    refine filter_eq_empty_iff.mpr ?_
    intro n hn hn'
    have hbad := hn' _ (mem_image_of_mem _ hn)
    rw [sub_self, abs_zero] at hbad
    exact hε.not_ge hbad
  rw [farMass,hempty,card_empty,Nat.cast_zero,mul_zero] at hfar
  exact hε.not_ge hfar

end
end Goldbach
