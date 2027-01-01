module

public import Goldbach.LevelSelection
public import Goldbach.CubeInterpolation

/-!
# Persistence on prime bands for an arbitrary fixed finite set

In the band from X^(β/l) to X^(1/(2l)) we use the degree bound
floor((α/β) l). Taking α < β < 1/2 gives a fixed proportional gap.
-/

@[expose] public section

open Filter Finset Real Polynomial
open scoped Classical
namespace Goldbach
noncomputable section

theorem level_cutoff {X α β : ℝ} {l D : ℕ} {U : Finset ℕ}
    (hx : 1 < X) (ha : 0 < α) (hb : 0 < β) (hl : 0 < l)
    (hz : primeBlock X β l U) (hd : (D : ℝ) ≤ X ^ α)
    (hU : ⌊α / β * l⌋₊ < U.card) : D < ∏ p ∈ U, p := by
  have hX : 0 < X := one_pos.trans hx
  have hl' : 0 < (l : ℝ) := by positivity
  have hc : α / β * l < U.card := (Nat.floor_lt (by positivity)).mp hU
  have hu := card_pos.mp (show 0 < U.card by omega)
  have hreal : (D : ℝ) < ↑(∏ p ∈ U, p) := by
    rw [Nat.cast_prod]
    apply hd.trans_lt
    calc
      X ^ α ≤ X ^ (β / (l : ℝ) * U.card) := by
        apply rpow_le_rpow_of_exponent_le hx.le
        apply le_of_lt
        field_simp at hc ⊢
        linarith only [hc]
      _ = ∏ _p ∈ U, X ^ (β / (l : ℝ)) := by
        rw [prod_const, rpow_mul_natCast hX.le]
      _ < _ := prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity)
        (fun p hp => (hz p hp).2.2.1) hu
  exact_mod_cast hreal

def RigidGrid (A : Finset ℝ) (a : ℝ) : Prop :=
  ∀ᶠ l : ℕ in atTop, ∀ H : ℝ[X], (H.natDegree : ℝ) ≤ a * l →
    (∀ k : ℕ, k ≤ l → H.eval (k : ℝ) ∈ A) → H = C (H.eval 0)

/-- Every sufficiently large fixed grid size gives a band with a
positive lower bound independent of that size. -/
theorem level_band {α β : ℝ} {A : Finset ℝ} (ha : 0 < α) (hb : 0 < β)
    (hb' : β < 1/2) (hg : RigidGrid A (α / β)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ l : ℕ in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (c : ℕ → ℝ), (D : ℝ) ≤ X ^ α →
        LevelFit X c D A ε → ρ ≤ ∑ p ∈ primeWindow X β l, pWeight c D p := by
  obtain ⟨δ,hδ,hm⟩ := prime_band_mass hb hb'
  refine ⟨δ/4,by positivity,?_⟩
  unfold RigidGrid at hg
  filter_upwards [hg,eventually_gt_atTop 0] with l hgrid hl
  obtain ⟨τ,hτ,hint⟩ := cube_interpolation A l
  let r := min τ (1/8)
  have hr : 0 < r := lt_min hτ (by norm_num)
  obtain ⟨η,hη,hselect⟩ := select_profile A hl (show 0 < δ / 2 by positivity) hr
  refine ⟨min η r, lt_min hη hr, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),primeWindow_large hb hη l hl,hm l hl]
    with X hx hwin hmass
  intro D c hD hfit
  apply weight_of_few_drops _ _ _ hmass
  by_contra! hmany
  let Z := drops (primeWindow X β l) c D
  have hz : Z ⊆ primeWindow X β l := filter_subset _ _
  have hZ := block_sub hwin.1 hz
  obtain ⟨S,hs,hcard,b,hbA,herr⟩ := hselect hx hZ (fun p hp => hwin.2 p (hz hp))
    hmany (LevelFit_mono hfit (min_le_left _ _))
  let d := ⌊α / β * l⌋₊
  obtain ⟨H,hd,hH⟩ := hint S c D d b hcard (fun p hp => (hZ p (hs hp)).1)
    (fun U hu => level_cutoff hx ha hb hl (block_sub hZ (hu.trans hs)) hD)
    hbA (fun U hu => (herr U hu).trans_le (min_le_left _ _))
  have hdeg : (H.natDegree : ℝ) ≤ α / β * l :=
    (Nat.cast_le.mpr hd).trans (Nat.floor_le (by positivity))
  have hconst := hgrid H hdeg (fun i hi => hH i hi ▸ hbA i hi)
  have h01 : b 1 = b 0 := by
    rw [← hH 1 (by omega), hconst, eval_C, ← hH 0 (Nat.zero_le l), Nat.cast_zero]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  have hdro : divisorSum c D p < 1/2 := (mem_filter.mp (hs hp)).2
  have he₁ := herr {p} (singleton_subset_iff.mpr hp)
  have he₀ := herr ∅ (empty_subset S)
  rw [prod_empty,card_empty] at he₀
  rw [prod_singleton,card_singleton,h01] at he₁
  have hrr : r ≤ 1 / 8 := min_le_right _ _
  linarith only [hrr, hdro, (abs_lt.mp he₁).1, (abs_lt.mp he₀).2,
    (abs_lt.mp (hfit.1.trans_le (min_le_right _ _))).1]


/-- Each additional band fits above the preceding bands. All choices of
indices are finite and precede the limit in X. -/
theorem level_accumulation {α β : ℝ} {A : Finset ℝ} (ha : 0 < α) (hb : 0 < β)
    (hb' : β < 1/2) (hg : RigidGrid A (α / β)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ, ∀ u : ℝ, 0 < u →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (c : ℕ → ℝ),
        (D : ℝ) ≤ X ^ α → LevelFit X c D A ε →
        (n : ℝ) * ρ ≤ ∑ p ∈ under X u, pWeight c D p := by
  obtain ⟨ρ,hρ,hw⟩ := level_band ha hb hb' hg
  refine ⟨ρ,hρ,?_⟩
  intro n
  induction n with
  | zero =>
    intro u _
    refine ⟨1, one_pos, Eventually.of_forall ?_⟩
    intro X D c _ _
    rw [Nat.cast_zero,zero_mul]
    exact sum_nonneg fun _ _ => pWeight_nonneg _ _ _
  | succ n ih =>
    intro u hu
    obtain ⟨j,hj⟩ := exists_nat_gt ((1/2 : ℝ) / u)
    obtain ⟨l,hw',hl,hj'⟩ := (hw.and ((eventually_gt_atTop 0).and
      (eventually_ge_atTop j))).exists
    have hlu : (1/2 : ℝ) / l ≤ u := by
      rw [div_le_iff₀ (by positivity : 0 < (l:ℝ)),mul_comm]
      exact (div_le_iff₀ hu).mp (hj.le.trans (Nat.cast_le.mpr hj'))
    obtain ⟨ε,hε,hsmall⟩ := ih (β / (l:ℝ)) (by positivity)
    obtain ⟨η,hη,hbig⟩ := hw'
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ), primeWindow_large hb one_pos l hl,
      hsmall, hbig] with X hx hz hs hg'
    intro D c hD hfit
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add (hs D c hD (LevelFit_mono hfit (min_le_left _ _)))
      (hg' D c hD (LevelFit_mono hfit (min_le_right _ _)))).trans
        (add_window c D hx hb' hl hlu hz.1)

/-- A fixed finite set of levels is incompatible with a bounded
reciprocal prime sum. -/
theorem level_prime_mass {α β : ℝ} {A : Finset ℝ} (ha : 0 < α) (hb : 0 < β)
    (hb' : β < 1/2) (hg : RigidGrid A (α / β)) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) (c : ℕ → ℝ),
      (D : ℝ) ≤ X ^ α → LevelFit X c D A ε →
      M ≤ ∑ p ∈ (smallFree X).filter Nat.Prime, pWeight c D p := by
  obtain ⟨ρ,hρ,hm⟩ := level_accumulation ha hb hb' hg
  obtain ⟨n,hn⟩ := exists_nat_gt (M / ρ)
  obtain ⟨ε,hε,h⟩ := hm n (1/2) (by norm_num)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with X hx
  intro D c hD hfit
  have hsub : under X (1/2) ⊆ (smallFree X).filter Nat.Prime := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  exact ((div_lt_iff₀ hρ).mp hn).le.trans ((hx D c hD hfit).trans
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pWeight_nonneg _ _ _))

end
end Goldbach
