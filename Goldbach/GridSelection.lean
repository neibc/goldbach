module

public import Goldbach.Mass
public import Goldbach.PrimeGrid
public import Mathlib.Tactic.FieldSimp

/-!
# The three prime steps for a polynomial on an integer grid

Two nearby prime steps give a common period near both ends.
A third step, just below half the grid size, transfers the period
to the middle. Only the ordinary prime number theorem is needed.
-/

@[expose] public section

open Filter Finset Polynomial
open scoped Classical
namespace Goldbach
noncomputable section

theorem scale_prime {a b : ℝ} (ha : 0 < a) (hab : a < b) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ B ≤ p ∧
      a * n < (p : ℝ) ∧ (p : ℝ) ≤ b * n := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
  filter_upwards [band_lower ha hab, ht.eventually (eventually_ge_atTop (B : ℝ)),
    eventually_gt_atTop 0] with n h hb hn
  have hne : (band a b n).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hz
    rw [hz, sum_empty] at h
    exact (not_le.mpr (by have : 0 < b - a := sub_pos.mpr hab; positivity)) h
  obtain ⟨p,hp⟩ := hne
  obtain ⟨pr,l,r⟩ := (mem_band ha hab).mp hp
  exact ⟨p, pr, by exact_mod_cast hb.trans l.le, l, r⟩

/-- Separation and a bound for all the differences in a fixed finite set. -/
theorem finite_separation (A : Finset ℝ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ a ∈ A, ∀ b ∈ A, |a - b| ≤ M ∧ (a - b ≠ 0 → m ≤ |a - b|) := by
  let Z := insert 1 (((A ×ˢ A).image (fun x => |x.1 - x.2|)).erase 0)
  have h1 : (1 : ℝ) ∈ Z := mem_insert_self _ _
  obtain ⟨m,hm,hmin⟩ := exists_min_image Z id ⟨1,h1⟩
  obtain ⟨M,_,hmax⟩ := exists_max_image Z id ⟨1,h1⟩
  have hmp : 0 < m := by
    rcases mem_insert.mp hm with h | h
    · rw [h]; exact one_pos
    obtain ⟨h0,hin⟩ := mem_erase.mp h
    obtain ⟨x, _, he⟩ := mem_image.mp hin
    exact lt_of_le_of_ne (he ▸ abs_nonneg _) h0.symm
  have hMp := one_pos.trans_le (show 1 ≤ M from hmax 1 h1)
  refine ⟨m,M,hmp,hMp,?_⟩
  intro a ha b hb
  by_cases hz : a - b = 0
  · rw [hz,abs_zero]
    exact ⟨hMp.le, fun h => (h rfl).elim⟩
  have hin : |a-b| ∈ Z := mem_insert_of_mem (mem_erase.mpr
    ⟨abs_ne_zero.mpr hz, mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩)
  exact ⟨hmax _ hin, fun _ => hmin _ hin⟩

theorem window_scale {r m M : ℝ} (hr : 0 < r) (hm : 0 < m) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, 0 < ⌊r * n⌋₊ ∧
      M * ((n : ℝ) + 1)^8 < m * (⌊r * n⌋₊ : ℝ)^9 := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop (2 / r)),
    ht.eventually (eventually_gt_atTop (M * 2^8 / (m * (r / 2)^9))),
    eventually_gt_atTop 0] with n hl hs hn
  have h₁ := (div_lt_iff₀ hr).mp hl
  rw [mul_comm] at h₁
  have h₂ := Nat.lt_floor_add_one (r * n)
  have hw : r / 2 * n ≤ (⌊r * n⌋₊ : ℝ) := by linarith
  have h₃ : (n : ℝ) + 1 ≤ 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h₄ := (div_lt_iff₀ (by positivity : 0 < m * (r / 2)^9)).mp hs
  refine ⟨Nat.floor_pos.mpr (by linarith), ?_⟩
  calc
    _ ≤ M * (2 * (n : ℝ)) ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₃ _) hM.le
    _ = M * 2^8 * (n : ℝ)^8 := by ring
    _ < (n : ℝ) * (m * (r / 2)^9) * (n : ℝ)^8 :=
      mul_lt_mul_of_pos_right h₄ (by positivity)
    _ = m * (r / 2 * (n : ℝ))^9 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw _) hm.le

/-- All choices can be made at every sufficiently large grid size. -/
theorem grid_steps {a m M : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hm : 0 < m) (hM : 0 < M) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ w p q r : ℕ, 0 < w ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      B ≤ p ∧ B ≤ q ∧ B ≤ r ∧ q < r ∧ r ≤ 2*p ∧ r - q ≤ w ∧ 2*p + 2*w ≤ n ∧
      a * n < (q : ℝ) ∧ a * n + 10 * (w : ℝ) ≤ n ∧
      M * ((n:ℝ) + 1)^8 < m * (w:ℝ)^9 := by
  let t := (1 - a) / 40
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < 1 / 40 := by unfold t; linarith
  filter_upwards [window_scale ht hm hM,
    scale_prime (a := (1-6*t)/2) (b := (1-5*t)/2) (by linarith) (by linarith) B,
    scale_prime (a := 1-9*t) (b := 1-17*t/2) (by linarith) (by linarith) B,
    scale_prime (a := 1-17*t/2) (b := 1-8*t) (by linarith) (by linarith) B] with n hw hp hq hr
  obtain ⟨p,pp,bp,lp,up⟩ := hp
  obtain ⟨q,pq,bq,lq,uq⟩ := hq
  obtain ⟨r,pr,br,lr,ur⟩ := hr
  have hqr : q < r := by exact_mod_cast uq.trans_lt lr
  have hn : 0 ≤ (n : ℝ) := by positivity
  have htn := mul_nonneg ht.le hn
  have hf := Nat.floor_le htn
  have he : (1 - a) * n = 40 * (t * n) := by unfold t; ring
  refine ⟨⌊t*n⌋₊, p, q, r, hw.1, pp, pq, pr, bp, bq, br, hqr,
    ?_, ?_, ?_, ?_, ?_, hw.2⟩
  · exact_mod_cast (show (r : ℝ) ≤ 2 * p by linarith only [ur,lp,htn])
  · have h : (r : ℝ) < ⌊t*n⌋₊ + (q : ℝ) + 1 := by
      linarith only [ur,lq,Nat.lt_floor_add_one (t*n)]
    have h' : r < ⌊t*n⌋₊ + q + 1 := by exact_mod_cast h
    omega
  · exact_mod_cast (show 2*(p:ℝ) + 2*⌊t*n⌋₊ ≤ (n:ℝ) by linarith only [up,hf,htn])
  · linarith only [lq,he,htn]
  · linarith only [hf,he,htn]

end
end Goldbach
