module

public import Goldbach.ZeroUpper

/-!
# Many zero columns below the transition

Take all primes in a slightly enlarged interval and all odd primes
through a small fixed multiple of log X. Their product is inexpensive
enough to admit many completions by one more prime. Each completion
gives a different zero column.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

/-- Leave room for the small factors and for varying the multiplier
on an interval of positive relative length. -/
theorem zeroColumn_parameters {C c β : ℝ} (hC : 1 < C) (hc : 0 < c)
    (hβ : β < 1 - c*(C-1)) :
    ∃ g z a r : ℝ, c < g ∧ 0 < z ∧ z < c ∧ C*g-c+z < a ∧
      β < r ∧ r < 1-a := by
  have hC₀ := zero_lt_one.trans hC
  obtain ⟨g,hg,hg'⟩ :=
    exists_between (show c < (1-β+c)/C by rw [lt_div_iff₀ hC₀]; linarith)
  have he : 0 < 1-β+c-C*g := by linarith [(lt_div_iff₀ hC₀).mp hg']
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hc he)
  obtain ⟨hzc,hz''⟩ := lt_min_iff.mp hz'
  obtain ⟨a,ha,ha'⟩ := exists_between (show C*g-c+z < 1-β by linarith)
  obtain ⟨r,hr,hr'⟩ := exists_between (show β < 1-a by linarith)
  exact ⟨g,z,a,r,hg,hz,hzc,ha,hr,hr'⟩

def blockingPrimes (L c b z : ℝ) : Finset ℕ :=
  primeSlice (c*L) (b*L) ∪ primeSlice 2 (z*L)

def blockingProduct (L c b z : ℝ) : ℕ :=
  ∏ p ∈ blockingPrimes L c b z, p

theorem blockingPrimes_prime {L c b z : ℝ} {p : ℕ}
    (hp : p ∈ blockingPrimes L c b z) : p.Prime := by
  rcases mem_union.mp hp with h | h <;> exact (mem_primeSlice.mp h).1

theorem blockingProduct_pos (L c b z : ℝ) : 0 < blockingProduct L c b z :=
  prod_pos fun _ hp => (blockingPrimes_prime hp).pos

theorem blockingProduct_log {L c b z : ℝ} (hL : 0 < L)
    (hcb : c < b) (hzc : z < c) (hz : 2 ≤ z*L) :
    log (blockingProduct L c b z) =
      Chebyshev.theta (b*L) - Chebyshev.theta (c*L) +
      (Chebyshev.theta (z*L) - Chebyshev.theta 2) := by
  unfold blockingProduct
  rw [log_prime_product (fun _ h => blockingPrimes_prime h)]
  have hdis : Disjoint (primeSlice (c*L) (b*L)) (primeSlice 2 (z*L)) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (mem_primeSlice.mp hp).2.1.not_ge
      ((mem_primeSlice.mp hq).2.2.trans (mul_le_mul_of_nonneg_right hzc.le hL.le))
  rw [blockingPrimes, sum_union hdis,primeSlice_log (mul_le_mul_of_nonneg_right hcb.le hL.le),
    primeSlice_log hz]

theorem blockingProduct_small {c b z a : ℝ}
    (hc : 0 < c) (hcb : c < b) (hz : 0 < z) (hzc : z < c) (ha : b-c+z < a) :
    ∀ᶠ X : ℝ in atTop, (blockingProduct (log X) c b z : ℝ) ≤ X ^ a := by
  have ht := Chebyshev.tendsto_theta_div_atTop
  have hp : Tendsto (fun L => (Chebyshev.theta (b*L) / L - Chebyshev.theta (c*L) / L)
      + Chebyshev.theta (z*L) / L) atTop (𝓝 (b-c+z)) := by
    simpa only [one_mul] using
      ((scale_ratio_limit (hc.trans hcb) ht).sub (scale_ratio_limit hc ht)).add
        (scale_ratio_limit hz ht)
  have ht₂ : 0 ≤ Chebyshev.theta 2 := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    exact sum_nonneg fun p h => log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_lt.le)
  filter_upwards [eventually_gt_atTop 1, (hp.comp tendsto_log_atTop).eventually (gt_mem_nhds ha),
    (tendsto_log_atTop.const_mul_atTop hz).eventually (eventually_ge_atTop 2)] with X hx h h₂
  have hL := log_pos hx
  change (Chebyshev.theta (b*log X) / log X - Chebyshev.theta (c*log X) / log X)
      + Chebyshev.theta (z*log X) / log X < a at h
  rw [← sub_div,← add_div,div_lt_iff₀ hL] at h
  have hp₀ : 0 < (blockingProduct (log X) c b z : ℝ) :=
    Nat.cast_pos.mpr (blockingProduct_pos ..)
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx),← log_le_log_iff hp₀ (exp_pos _),
    log_exp,blockingProduct_log hL hcb hzc h₂]
  linarith

/-- Each new prime in the completion interval gives a different missing column. -/
theorem added_prime_blocks {X Z u v w : ℝ}
    (hu : 2 ≤ u) (huv : u < v) (hw : 0 ≤ w) (hwu : w ≤ u) (hs : v ≤ w^2)
    {p : ℕ} (hp : p.Prime) (hpv : v < (p : ℝ))
    (l : ℕ) (hl : l = ∏ q ∈ primeSlice u v ∪ primeSlice 2 w, q)
    (hx : ((l*p : ℕ) : ℝ) * u ≤ X) (hx' : Z ≤ ((l*p : ℕ) : ℝ) * v) :
    l*p ∈ zeroColumns X Z (X/u) := by
  let S := primeSlice u v ∪ primeSlice 2 w
  have hf : ∀ q ∈ S, q.Prime := by
    intro q hq
    rcases mem_union.mp hq with h | h <;> exact (mem_primeSlice.mp h).1
  have hg : ∀ q ∈ S, 2 < (q : ℝ) ∧ (q : ℝ) ≤ v := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · exact ⟨hu.trans_lt (mem_primeSlice.mp h).2.1,(mem_primeSlice.mp h).2.2⟩
    · exact ⟨(mem_primeSlice.mp h).2.1,(mem_primeSlice.mp h).2.2.trans (hwu.trans huv.le)⟩
  have hl₀ : 0 < l := hl.symm ▸ (show 0 < ∏ q ∈ S, q from prod_pos fun q h => (hf q h).pos)
  have hc : p.Coprime l := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,h,hl₀.ne'⟩
    rw [hl,Nat.primeFactors_prod hf] at hmem
    exact hpv.not_ge (hg p hmem).2
  have hol : Odd l := by
    rw [hl]
    exact odd_prod_of_odd S fun q h =>
      (hf q h).odd_of_ne_two (ne_of_gt (by exact_mod_cast (hg q h).1))
  have hop := hp.odd_of_ne_two (ne_of_gt (by exact_mod_cast (hu.trans_lt (huv.trans hpv))))
  have hfl : Squarefree l := by rw [hl]; exact prime_set_squarefree hf
  have hd := Nat.mul_pos hl₀ hp.pos
  refine mem_zeroColumns.mpr ⟨hd,(le_div_iff₀ (by linarith : 0 < u)).mpr hx,hol.mul hop,
    (Nat.squarefree_mul hc.symm).mpr ⟨hfl,hp.squarefree⟩,?_⟩
  apply silent_of_cover hd hu hx hx' hw hs
  intro q hq
  exact dvd_mul_of_dvd_left (by rw [hl]; exact dvd_prod_of_mem _ hq) p

theorem zeroColumns_completion {X C c g z : ℝ}
    (hX : 1 < X) (hC : 1 < C) (hc : 0 < c) (hg : c < g)
    (hzc : z < c) (hz : 2 ≤ z * log X) (hs : C*g*log X ≤ (z*log X)^2)
    {y : ℝ} (hy : y = X / (g * log X * blockingProduct (log X) c (C*g) z))
    (hy' : C*g*log X < y) :
    (primeSlice y (g/c*y)).card ≤
      (zeroColumns X (C*X) (X / (c*log X))).card := by
  have hg₀ := hc.trans hg
  have hL := log_pos hX
  have hcb := hg.trans_le (le_mul_of_one_le_left hg₀.le hC.le)
  have hwu := mul_le_mul_of_nonneg_right hzc.le hL.le
  let l := blockingProduct (log X) c (C*g) z
  have hl : 0 < l := blockingProduct_pos ..
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hyt : g/c*y = X/(c*log X*l) := by
    change y = X/(g*log X*l) at hy
    rw [hy]
    field_simp
  apply card_le_card_of_injOn (fun p => l*p)
  · intro p hp
    obtain ⟨hp,hy₀,hy₁⟩ := mem_primeSlice.mp hp
    apply added_prime_blocks (hz.trans hwu) (mul_lt_mul_of_pos_right hcb hL)
      (by linarith : 0 ≤ z*log X) hwu hs hp (hy'.trans hy₀) l rfl
    · rw [hyt,le_div_iff₀ (by positivity)] at hy₁
      rw [Nat.cast_mul]
      linarith
    · change y = X/(g*log X*l) at hy
      rw [hy,div_lt_iff₀ (by positivity)] at hy₀
      rw [Nat.cast_mul]
      linarith [mul_lt_mul_of_pos_left hy₀ (zero_lt_one.trans hC)]
  · intro p _ q _ he
    exact Nat.eq_of_mul_eq_mul_left hl he

/-- In a fixed-ratio interval the number of primes exceeds every fixed
power of the lower endpoint with exponent less than one. -/
theorem primeSlice_card_growth {t q : ℝ} (ht : 1 < t) (hq : q < 1) :
    ∀ᶠ y : ℝ in atTop, y ^ q < ((primeSlice y (t*y)).card : ℝ) := by
  have ht₀ := zero_lt_one.trans ht
  let w := (t-1)/2
  have hw : 0 < w := by dsimp [w]; linarith
  have hw' : w < t-1 := by dsimp [w]; linarith
  filter_upwards [eventually_gt_atTop t, log_mul_small (k := 2/w) (sub_pos.mpr hq),
    (theta_slice_limit ht₀).eventually (lt_mem_nhds hw')] with y hy hlog hθ
  have hy₀ := ht₀.trans hy
  have hty := le_mul_of_one_le_left hy₀.le ht.le
  have hθ' : w*y < ∑ p ∈ primeSlice y (t*y), log (p : ℝ) := by
    rw [primeSlice_log hty]
    exact (lt_div_iff₀ hy₀).mp hθ
  have hle : ∀ p ∈ primeSlice y (t*y), log (p : ℝ) ≤ 2 * log y := by
    intro p hp
    obtain ⟨_,hp₁,hp₂⟩ := mem_primeSlice.mp hp
    refine (log_le_log (hy₀.trans hp₁) hp₂).trans ?_
    rw [log_mul ht₀.ne' hy₀.ne']
    linarith [log_le_log ht₀ hy.le]
  have hc := hθ'.trans_le (sum_le_card_nsmul _ _ _ hle)
  rw [nsmul_eq_mul] at hc
  have hq' : y ^ q * (2*log y) < w*y := by
    have h' := mul_lt_mul_of_pos_left hlog (Real.rpow_pos_of_pos hy₀ q)
    rw [← Real.rpow_add hy₀,add_sub_cancel,Real.rpow_one] at h'
    field_simp at h'
    linarith
  exact lt_of_mul_lt_mul_right (hq'.trans hc) (mul_nonneg (by norm_num) (log_nonneg (ht.trans hy).le))

/-- The completion interval still begins beyond X^r. -/
theorem zero_completion_scale {X g a r : ℝ} {l : ℕ} (hx : 1 < X)
    (hg : 0 < g) (hl : 0 < l) (hl' : (l : ℝ) ≤ X ^ a)
    (h : g * log X < X ^ (1 - a - r)) :
    X ^ r < X / (g * log X * l) := by
  have hx₀ := zero_lt_one.trans hx
  have hL := log_pos hx
  have hl₀ : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  rw [lt_div_iff₀ (by positivity)]
  calc
    X ^ r * (g * log X * (l : ℝ)) < X ^ r * (X ^ (1-a-r) * X ^ a) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h hl'
        (mul_nonneg hg.le hL.le) (Real.rpow_pos_of_pos hx₀ _)) (Real.rpow_pos_of_pos hx₀ _)
    _ = X := by
      rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀,show r+(1-a-r+a)=1 by ring,Real.rpow_one]

/-- The lower exponent for the number of zero columns, with an
arbitrarily small fixed loss in the exponent. -/
theorem zeroColumns_lower {C c β : ℝ} (hC : 1 < C) (hc : 0 < c)
    (hb : 0 ≤ β) (hβ : β < 1 - c*(C-1)) :
    ∀ᶠ X : ℝ in atTop, X ^ β < ((zeroColumns X (C*X) (X/(c*log X))).card : ℝ) := by
  obtain ⟨g,z,a,r,hg,hz,hzc,ha,hr,hr'⟩ := zeroColumn_parameters hC hc hβ
  have hg₀ := hc.trans hg
  have hr₀ := hb.trans_lt hr
  have hcb := hg.trans_le (le_mul_of_one_le_left hg₀.le hC.le)
  have ht := (one_lt_div hc).mpr hg
  have hq := (div_lt_one hr₀).mpr hr
  obtain ⟨T,hT⟩ := (primeSlice_card_growth ht hq).exists_forall_of_atTop
  filter_upwards [eventually_gt_atTop 1, blockingProduct_small hc hcb hz hzc ha,
    log_mul_small (k := C*g) hr₀,log_mul_small (k := g) (sub_pos.mpr hr'),
    (tendsto_log_atTop.const_mul_atTop hz).eventually (eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (C*g/z^2)),
    (tendsto_rpow_atTop hr₀).eventually (eventually_ge_atTop T)]
    with X hX hl hCG hscale hzL hsq hXT
  have hL := log_pos hX
  have hX₀ := zero_lt_one.trans hX
  have hsq' : C*g*log X ≤ (z*log X)^2 := by
    change C*g/z^2 ≤ log X at hsq
    have h' := (div_le_iff₀ (by positivity : 0 < z^2)).mp hsq
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_right h' hL.le]
  have hy := zero_completion_scale hX hg₀ (blockingProduct_pos ..) hl hscale
  have ht' : T ≤ X^r := hXT
  have hc' := zeroColumns_completion hX hC hc hg hzc hzL hsq' rfl (hCG.trans hy)
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr hc')
  refine lt_of_le_of_lt ?_ (hT _ (ht'.trans hy.le))
  have hl' := Real.rpow_le_rpow (Real.rpow_nonneg hX₀.le r) hy.le (div_nonneg hb hr₀.le)
  rwa [← Real.rpow_mul hX₀.le,mul_div_cancel₀ _ hr₀.ne'] at hl'

theorem zeroColumns_eventually_nonempty {C c : ℝ} (hC : 1 < C) (hc : 0 < c)
    (h : c*(C-1) < 1) :
    ∀ᶠ X : ℝ in atTop, (zeroColumns X (C*X) (X/(c*log X))).Nonempty := by
  filter_upwards [zeroColumns_lower hC hc le_rfl (sub_pos.mpr h)] with X hX
  rw [Real.rpow_zero] at hX
  exact card_pos.mp (Nat.cast_pos.mp (zero_lt_one.trans hX))

end
end Goldbach
