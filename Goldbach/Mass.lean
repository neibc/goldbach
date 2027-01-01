module

public import Goldbach.Pairs
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# A lower bound from the prime number theorem
No Goldbach assertion or hypothesis on primes in arithmetic progressions is used.
-/

@[expose] public section

open Finset Filter Real Topology
open scoped Classical
namespace Goldbach
noncomputable section

def band (a b : ℝ) (X : ℕ) : Finset ℕ :=
  ⌊b * (X : ℝ)⌋₊.primesLE \ ⌊a * (X : ℝ)⌋₊.primesLE

theorem mem_band {a b : ℝ} {p X : ℕ} (ha : 0 < a) (hab : a < b) :
    p ∈ band a b X ↔ p.Prime ∧ a * X < p ∧ (p : ℝ) ≤ b * X := by
  have hb := ha.trans hab
  rw [band, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE,
      Nat.le_floor_iff (by positivity : 0 ≤ b * X),
      Nat.le_floor_iff (by positivity : 0 ≤ a * X)]
  constructor
  · rintro ⟨⟨hp,pr⟩, hn⟩
    exact ⟨pr, lt_of_not_ge fun h => hn ⟨h,pr⟩, hp⟩
  · rintro ⟨pr,hl,hr⟩
    exact ⟨⟨hr,pr⟩, fun h => hl.not_ge h.1⟩

theorem theta_scale {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X : ℕ => Chebyshev.theta (a * X) / X) atTop (𝓝 a) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
  have hs := (Chebyshev.tendsto_theta_div_atTop.comp ht).mul_const a
  rw [one_mul] at hs
  refine hs.congr' (Eventually.of_forall fun X => ?_)
  change Chebyshev.theta (a * X) / (a * X) * a = Chebyshev.theta (a * X) / X
  rw [mul_comm a (X : ℝ), ← div_div, div_mul_cancel₀ _ ha.ne']

theorem tendsto_band {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℕ => (∑ p ∈ band a b X, log p) / X) atTop (𝓝 (b - a)) := by
  refine ((theta_scale (ha.trans hab)).sub (theta_scale ha)).congr'
    (Eventually.of_forall fun X => ?_)
  rw [← sub_div, Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  have hs : ⌊a * X⌋₊.primesLE ⊆ ⌊b * X⌋₊.primesLE :=
    Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le (by positivity)))
  rw [← sum_sdiff (f := fun p : ℕ => log p) hs, add_sub_cancel_right]
  rfl

theorem band_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ X : ℕ in atTop, (b - a) / 2 * X ≤ ∑ p ∈ band a b X, log p := by
  filter_upwards [(tendsto_band ha hab).eventually_const_lt
    (show (b - a) / 2 < b - a by linarith), eventually_gt_atTop 0] with X h hx
  exact ((lt_div_iff₀ (by positivity : 0 < (X : ℝ))).mp h).le

/-- A rectangle of prime pairs that lies in a dyadic sum interval. -/
structure Box (w : ℝ → ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  h : ℝ
  a_pos : 0 < a
  ab : a < b
  bc : b < c
  cd : c < d
  lower : 1 ≤ a + c
  upper : b + d ≤ 2
  h_pos : 0 < h
  weight : ∀ s ∈ Set.Ioc a b, ∀ t ∈ Set.Ioc c d, h ≤ w (s / (s + t))

theorem box_exists {w : ℝ → ℝ} {r : ℝ}
    (hw : ContinuousAt w r) (hr : 0 < r) (hhalf : r < 1 / 2) (hp : 0 < w r) :
    Nonempty (Box w) := by
  let a := 3 * r / 2
  let c := 3 * (1 - r) / 2
  have hs : a + c = 3 / 2 := by dsimp [a,c]; ring
  have ht : a / (a + c) = r := by rw [hs]; dsimp [a]; ring
  have hf : ContinuousAt (fun z : ℝ × ℝ => z.1 / (z.1 + z.2)) (a,c) :=
    continuousAt_fst.div (continuousAt_fst.add continuousAt_snd) (by
      change a + c ≠ 0
      linarith)
  have hw' : ContinuousAt w ((fun z : ℝ × ℝ => z.1 / (z.1 + z.2)) (a,c)) := by
    change ContinuousAt w (a / (a + c))
    rwa [ht]
  have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,c), w r / 2 < w (z.1 / (z.1 + z.2)) :=
    (hw'.comp (f := fun z : ℝ × ℝ => z.1 / (z.1 + z.2)) hf).tendsto.eventually_const_lt
      (show w r / 2 < w (a / (a + c)) by rw [ht]; linarith)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hnear
  let l := min (min (ε / 2) (1 / 4)) ((c - a) / 2)
  have hl : 0 < l := by
    have : 0 < c - a := by dsimp [a,c]; linarith
    dsimp [l]
    positivity
  have hsep : l ≤ (c - a) / 2 := min_le_right _ _
  have hlen : l ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : l < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  refine ⟨⟨a, a+l, c, c+l, w r / 2, by dsimp [a]; positivity, by linarith, by linarith,
    by linarith, by linarith, by linarith, by positivity, ?_⟩⟩
  rintro s ⟨hsa,hsb⟩ t ⟨htc,htd⟩
  have hd : dist (s,t) (a,c) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
      (abs_lt.mpr ⟨by linarith, by linarith⟩)
  exact (he hd).le


theorem box_points {w : ℝ → ℝ} (B : Box w) {X p q : ℕ}
    (hx : 0 < (X : ℝ)) (hmin : 2 ≤ B.a * X)
    (hp : p ∈ band B.a B.b X) (hq : q ∈ band B.c B.d X) :
    p + q ∈ targets X ∧ (p,q) ∈ pairs (p+q) ∧
    B.h * (log p * log q) ≤ summand w primeLog primeLog (p,q) := by
  have hc := (B.a_pos.trans B.ab).trans B.bc
  obtain ⟨pp, lp, up⟩ := (mem_band B.a_pos B.ab).mp hp
  obtain ⟨pq, lq, uq⟩ := (mem_band hc B.cd).mp hq
  have hpq : (p : ℝ) < q := up.trans_lt ((mul_lt_mul_of_pos_right B.bc hx).trans lq)
  have hp2 : 2 < p := by exact_mod_cast hmin.trans_lt lp
  have hpqn : p < q := by exact_mod_cast hpq
  refine ⟨?_, mem_pairs.mpr ⟨pp.one_le, pq.one_le, rfl,
    (Nat.coprime_primes pp pq).mpr hpqn.ne⟩, ?_⟩
  · refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩,
      (pp.odd_of_ne_two (by omega)).add_odd (pq.odd_of_ne_two (by omega))⟩
    · have hxlo := mul_le_mul_of_nonneg_right B.lower hx.le
      have hy : (X : ℝ) < (p : ℝ) + q := by linarith
      exact_mod_cast hy
    · have hxup := mul_le_mul_of_nonneg_right B.upper hx.le
      have hy : (p : ℝ) + q ≤ 2 * X := by linarith
      exact_mod_cast hy
  · have ht := B.weight (p / (X : ℝ)) ⟨(lt_div_iff₀ hx).mpr lp, (div_le_iff₀ hx).mpr up⟩
      (q / (X : ℝ)) ⟨(lt_div_iff₀ hx).mpr lq, (div_le_iff₀ hx).mpr uq⟩
    rw [← add_div, div_div_div_cancel_right₀ hx.ne'] at ht
    simp only [summand, primeLog, ratio, pp, pq, ↓reduceIte, mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (mul_nonneg
      (log_nonneg (by exact_mod_cast pp.one_le)) (log_nonneg (by exact_mod_cast pq.one_le)))


theorem box_sum {w : ℝ → ℝ} (B : Box w) (hw : ∀ t, 0 ≤ w t)
    {X : ℕ} (hx : 0 < (X : ℝ)) (hmin : 2 ≤ B.a * X) :
    B.h * ((∑ p ∈ band B.a B.b X, log p) * ∑ q ∈ band B.c B.d X, log q) ≤
      ∑ N ∈ targets X, primeMass w N := by
  let s := band B.a B.b X ×ˢ band B.c B.d X
  let g := fun z : ℕ × ℕ => z.1 + z.2
  have ht : ∀ z ∈ s, g z ∈ targets X ∧ z ∈ pairs (g z) ∧
      B.h * (log z.1 * log z.2) ≤ summand w primeLog primeLog z := by
    rintro ⟨p,q⟩ h
    exact box_points B hx hmin (mem_product.mp h).1 (mem_product.mp h).2
  calc
    _ = ∑ z ∈ s, B.h * (log z.1 * log z.2) := by
      rw [sum_mul_sum, mul_sum, sum_product]
      exact sum_congr rfl fun p _ => by rw [mul_sum]
    _ ≤ ∑ z ∈ s, summand w primeLog primeLog z := sum_le_sum fun z h => (ht z h).2.2
    _ = ∑ N ∈ targets X, ∑ z ∈ s with g z = N, summand w primeLog primeLog z :=
      (sum_fiberwise_of_maps_to (g := g) (fun z hz => (ht z hz).1) _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro N _
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => prime_summand_nonneg hw z)
      intro z hz
      obtain ⟨hs,he⟩ := mem_filter.mp hz
      exact he ▸ (ht z hs).2.1


/-- The logarithmic prime mass, summed over even targets, has order at least X². -/
theorem mass_lower_bound {w : ℝ → ℝ} {r : ℝ} (hw : ∀ t, 0 ≤ w t)
    (hc : ContinuousAt w r) (hr : 0 < r) (hhalf : r < 1 / 2) (hp : 0 < w r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
      δ * X ^ 2 ≤ ∑ N ∈ targets X, primeMass w N := by
  obtain ⟨B⟩ := box_exists hc hr hhalf hp
  have hab := sub_pos.mpr B.ab
  have hcd := sub_pos.mpr B.cd
  have hh := B.h_pos
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop B.a_pos
  refine ⟨B.h * ((B.b - B.a) / 2 * ((B.d - B.c) / 2)), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 2),
    band_lower B.a_pos B.ab, band_lower ((B.a_pos.trans B.ab).trans B.bc) B.cd]
    with X hx hmin h₁ h₂
  have hxr : 0 < (X : ℝ) := by exact_mod_cast hx
  refine le_trans ?_ (box_sum B hw hxr hmin)
  calc
    _ = B.h * (((B.b - B.a) / 2 * X) * ((B.d - B.c) / 2 * X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁)) hh.le

end
end Goldbach
