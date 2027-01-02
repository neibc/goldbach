module

public import Goldbach.RoughCompletion

/-!
# A lower bound from a block of multipliers

Each admissible completion contributes a distinct zero column. The
temporary parameter R absorbs the endpoint, sieve and rounding losses.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem completion_estimate {b u v R E : ℝ} (hr : 8 ≤ R)
    (hu : 0 < u) (hu' : u + 1 ≤ R) (hv' : v+1 ≤ R)
    (he : 0 < E) (he' : E ≤ R) (hb : R^8 ≤ b) :
    b/R^3 ≤ b/(u+1)/(2*E) - (v + √b + 1)*E := by
  have hr₀ : 0 < R := by linarith
  have hb₀ : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hs : R^4 ≤ √b := le_sqrt_of_sq_le (by rw [← pow_mul]; exact hb)
  have hs' : 8 * R^3 ≤ √b := le_trans
    (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ R^3)) (by convert hs using 1; ring)
  have hsr : R ≤ √b := le_trans
    (le_self_pow₀ (by linarith : 1 ≤ R) (by decide : 4 ≠ 0)) hs
  have ha : b/(4*R^2) ≤ b/(u+1)/(2*E) / 2 := by
    rw [← div_mul_eq_div_div, ← div_mul_eq_div_div]
    apply div_le_div_of_nonneg_left hb₀.le (by positivity)
    nlinarith [mul_le_mul hu' he' he.le hr₀.le]
  have hc : (v + √b + 1)*E ≤ b/(4*R^2) := by
    refine le_trans (mul_le_mul (show v + √b + 1 ≤ 2*√b by linarith) he' he.le
      (by positivity)) ?_
    rw [le_div_iff₀ (by positivity : 0 < 4*R^2)]
    calc
      2 * √b * R * (4 * R^2) = √b * (8*R^3) := by ring
      _ ≤ √b * √b := mul_le_mul_of_nonneg_left hs' (sqrt_nonneg _)
      _ = b := Real.mul_self_sqrt hb₀.le
  have hd : b/R^3 ≤ b/(4*R^2) := by
    apply div_le_div_of_nonneg_left hb₀.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ R by linarith) (sq_nonneg R)]
  linarith only [ha,hc,hd]

theorem completions_many {z u v b R : ℝ} (hz : 4 ≤ z) (hzu : z ≤ u)
    (hu : u + 1 ≤ R) (hv : 0 ≤ v) (hv' : v+1 ≤ R)
    (hs : (⌊v⌋₊.primesLE.card : ℝ) ≤ u/4) (hr : 8 ≤ R)
    (he : (2 : ℝ)^⌊z⌋₊.primesLE.card ≤ R) (hb : R^8 ≤ b) :
    b/R^3 ≤ ((completions z u v (b-b/(u+1)) b).card : ℝ) := by
  have hu₀ : 0 < u := by linarith
  have hb₀ : 0 < b := lt_of_lt_of_le (by positivity) hb
  have ha : 0 ≤ b - b/(u+1) := sub_nonneg.mpr
    (div_le_self hb₀.le (by linarith))
  have hab : b-b/(u+1) ≤ b := sub_le_self _ (by positivity)
  apply le_trans _ (completions_count ha hab hz hzu hv hs)
  rw [sub_sub_cancel]
  exact completion_estimate hr hu₀ hu hv' (by positivity) he hb

def barrierProduct (u v z : ℝ) : ℕ :=
  ∏ p ∈ primeSlice u v ∪ primeSlice 2 z, p

theorem barrier_eq (u v z : ℝ) : barrierProduct u v z = blockingProduct 1 u v z := by
  simp only [barrierProduct,blockingProduct,blockingPrimes,mul_one]

theorem barrier_pos (u v z : ℝ) : 0 < barrierProduct u v z :=
  (barrier_eq u v z).symm ▸ blockingProduct_pos 1 u v z

theorem barrier_log {u v z : ℝ} (huv : u < v) (hzu : z < u) (hz : 2 ≤ z) :
    log (barrierProduct u v z) = Chebyshev.theta v - Chebyshev.theta u +
      (Chebyshev.theta z - Chebyshev.theta 2) := by
  rw [barrier_eq]
  simpa only [mul_one] using blockingProduct_log zero_lt_one huv hzu (by simpa using hz)

theorem completion_gives_column {X C Y z u v b : ℝ} (hX : 0 < X) (hC : 1 < C)
    (hY : 0 < Y) (hy : Y ≤ u) (hz : 2 ≤ z) (hzu : z ≤ u)
    (hv : v = C*(u+1)) (hzv : v ≤ z^2)
    {l : ℕ} (hl : l = barrierProduct u v z) (hb : b = X / (l * u))
    {n : ℕ} (hn : n ∈ completions z u v (b-b/(u+1)) b) :
    l * n ∈ zeroColumns X (C*X) (X/Y) := by
  have hu := hY.trans_le hy
  have hl₀ : 0 < l := hl.symm ▸ barrier_pos u v z
  have hp : 0 < (l : ℝ) := Nat.cast_pos.mpr hl₀
  have hb₀ : 0 < b := by rw [hb]; positivity
  have ha := sub_nonneg.mpr (div_le_self hb₀.le (show 1 ≤ u+1 by linarith))
  obtain ⟨h₁,h₂,ho,hf,hnp⟩ := completions_properties ha hb₀.le hz hn
  have hn₀ : 0 < n := Nat.cast_pos.mp (ha.trans_lt h₁)
  have hpr : ∀ q ∈ primeSlice u v ∪ primeSlice 2 z, q.Prime := by
    intro q hq
    rcases mem_union.mp hq with h | h <;> exact (mem_primeSlice.mp h).1
  have hol : Odd l := by
    rw [hl,barrierProduct]
    refine odd_prod_of_odd _ fun q hq => (hpr q hq).odd_of_ne_two (ne_of_gt ?_)
    have hh : 2 < (q : ℝ) := by
      rcases mem_union.mp hq with h | h
      · exact (hz.trans hzu).trans_lt (mem_primeSlice.mp h).2.1
      exact (mem_primeSlice.mp h).2.1
    exact_mod_cast hh
  have hsf : Squarefree l := by rw [hl]; exact prime_set_squarefree hpr
  have hc : n.Coprime l := by
    rw [hl,barrierProduct,Nat.coprime_prod_right_iff]
    exact fun q hq => ((hpr q hq).coprime_iff_not_dvd.mpr (hnp q hq)).symm
  have he : b * (l * u) = X := (eq_div_iff (by positivity : (l:ℝ)*u ≠ 0)).mp hb
  have hx : ((l*n : ℕ) : ℝ)*u ≤ X := by
    rw [Nat.cast_mul, mul_right_comm, mul_comm _ (n:ℝ)]
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans he.le
  have hx' : C*X ≤ ((l*n : ℕ) : ℝ)*v := by
    have h₃ := mul_le_mul_of_nonneg_right h₁.le (by positivity : 0 ≤ u+1)
    have ha' : (b-b/(u+1)) * (u+1) = b*u := by field_simp; ring
    rw [ha'] at h₃
    rw [Nat.cast_mul,hv,← he]
    nlinarith only [mul_le_mul_of_nonneg_left h₃
      (mul_nonneg (show 0 ≤ C by linarith) hp.le)]
  have hd := Nat.mul_pos hl₀ hn₀
  refine mem_zeroColumns.mpr ⟨hd,(le_div_iff₀ hY).mpr
    ((mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans hx), hol.mul ho,
    (Nat.squarefree_mul hc.symm).mpr ⟨hsf,hf⟩,?_⟩
  apply silent_of_cover hd (hz.trans hzu) hx hx' (by linarith) hzv
  intro q hq
  exact dvd_mul_of_dvd_left (by rw [hl]; exact dvd_prod_of_mem _ hq) n

theorem completion_to_count {X C Y z u v b R : ℝ} (hX : 0 < X) (hC : 1 < C)
    (hY : 0 < Y) (hy : Y ≤ u) (hz : 4 ≤ z) (hzu : z ≤ u)
    (hv : v = C*(u+1)) (hzv : v ≤ z^2)
    (hs : (⌊v⌋₊.primesLE.card : ℝ) ≤ u/4)
    (hb : b = X / (barrierProduct u v z * u))
    (hr : 8 ≤ R) (hu : u + 1 ≤ R) (hv' : v+1 ≤ R)
    (he : (2 : ℝ)^⌊z⌋₊.primesLE.card ≤ R) (hw : R^8 ≤ b) :
    b/R^3 ≤ ((zeroColumns X (C*X) (X/Y)).card : ℝ) := by
  have hv₀ : 0 ≤ v := by rw [hv]; have := hY.trans_le hy; have := zero_lt_one.trans hC; positivity
  refine (completions_many hz hzu hu hv₀ hv' hs hr he hw).trans (Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn (fun n => barrierProduct u v z * n)
  · exact fun _ hn => completion_gives_column hX hC hY hy (by linarith) hzu hv hzv rfl hb hn
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (barrier_pos ..) h

end
end Goldbach
