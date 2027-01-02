module

public import Goldbach.BarrierAtSquare

/-!
# An explicit threshold for small squares

For the larger margin available at small inputs, forbid every prime up to the upper end of the blocking interval.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem pi_at_twice {m : ℕ} :
    (⌊2*((m:ℝ)+1)⌋₊.primesLE.card:ℝ) ≤ (m:ℝ)+1 := by
  have he : ⌊2*((m:ℝ)+1)⌋₊ = 2*(m+1) := by
    rw [← Nat.cast_add_one,← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,Nat.floor_natCast]
  rw [he,← Nat.cast_add_one,Nat.cast_le]
  have hh := fun {p : ℕ} (hp : p.Prime) => hp.eq_two_or_odd
  have h : (2*(m+1)).primesLE.card ≤ (Icc 1 (m+1)).card := by
    apply card_le_card_of_injOn (fun p : ℕ => (p+1)/2)
    · intro p hp
      obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
      have := hp.two_le
      apply mem_Icc.mpr
      change 1 ≤ (p+1)/2 ∧ (p+1)/2 ≤ m+1
      omega
    intro p hp q hq he
    obtain ⟨_,h₁⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨_,h₂⟩ := Nat.mem_primesLE.mp hq
    have hp₀ := h₁.two_le
    have hq₀ := h₂.two_le
    change (p+1)/2 = (q+1)/2 at he
    have h₃ := hh h₁
    have h₄ := hh h₂
    omega
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h

theorem full_barrier_cost {m v : ℝ} (hm : 2 ≤ m) (hv : m ≤ v) :
    log (barrierProduct m v m) ≤ 7/5*v := by
  have hs : primeSlice m v ∪ primeSlice 2 m = primeSlice 2 v := by
    ext p
    simp only [mem_union,mem_primeSlice]
    constructor
    · rintro (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩)
      · exact ⟨h₁,hm.trans_lt h₂,h₃⟩
      exact ⟨h₁,h₂,h₃.trans hv⟩
    rintro ⟨h₁,h₂,h₃⟩
    rcases lt_or_ge m (p:ℝ) with h|h
    · exact Or.inl ⟨h₁,h,h₃⟩
    exact Or.inr ⟨h₁,h₂,h⟩
  rw [barrierProduct,hs,log_prime_product (fun _ h => (mem_primeSlice.mp h).1),
    primeSlice_log (hm.trans hv)]
  have hv₀ : 0 ≤ v := by linarith
  linarith only [Chebyshev.theta_nonneg 2,Chebyshev.theta_le_log4_mul_x hv₀,
    mul_le_mul_of_nonneg_right log_four_bounds.2 hv₀]


theorem full_completion {a b m v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 4 ≤ m) (hv : m ≤ v) {n : ℕ} (hn : n ∈ completions v v 0 a b) :
    n ∈ completions m m v a b := by
  obtain ⟨h₁,h₂,ho,hf,hr⟩ := completions_properties ha hb (by linarith) hn
  have ht := ((mem_sift ha hb).mp hn).2.2
  apply (mem_sift ha hb).mpr
  refine ⟨h₁,h₂,?_⟩
  intro p hp
  rcases mem_union.mp hp with h|h
  · have hsub := Nat.mem_primesLE.mp h
    exact ht p (mem_union_left _ (Nat.mem_primesLE.mpr
      ⟨hsub.1.trans (Nat.floor_mono hv),hsub.2⟩))
  rcases mem_union.mp h with h|h
  · obtain ⟨hp,hu,hv'⟩ := mem_primeSlice.mp h
    exact hr p (mem_union_right _ (mem_primeSlice.mpr ⟨hp,by linarith,hv'⟩))
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  exact Nat.squarefree_iff_prime_squarefree.mp hf q (mem_primeSlice.mp hq).1


theorem elementary_sieve_room {b m E : ℝ}
    (hb : 0 < b) (hm : 4 ≤ m) (he : 0 < E) (hl : 6*m < log b)
    (hc : log E ≤ 7/10*(m+1)) :
    0 < (b-(b-b/(m+1))) / (2 * E) - ((0:ℝ) + √b + 1)*E := by
  have hm₀ : 0 < m+1 := by linarith
  have hh := log_le_sub_one_of_pos (by positivity : 0 < (m+1)/2)
  rw [log_div hm₀.ne' (by norm_num)] at hh
  have hr : 4*(m+1)*E^2 < √b := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_sqrt hb.le,
      log_mul (by positivity) (by positivity),log_mul (by norm_num) hm₀.ne',log_pow]
    norm_num
    linarith only [hh,hl,hc,log_two_lt_d9,log_four_bounds.2,hm]
  have h₁ : 1 ≤ √b := by
    rw [← log_le_log_iff zero_lt_one (by positivity),log_sqrt hb.le,log_one]
    linarith
  have h₂ : (√b+1)*E*(2*E)*(m+1) ≤ 4*(m+1)*E^2*√b := by
    have h := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (m+1)*E^2 by positivity)
    linarith only [h]
  rw [zero_add,sub_sub_cancel,sub_pos,lt_div_iff₀ (by positivity),lt_div_iff₀ hm₀]
  exact h₂.trans_lt ((mul_lt_mul_of_pos_right hr (by positivity : 0 < √b)).trans_eq
    (Real.mul_self_sqrt hb.le))

theorem full_completion_exists {b : ℝ} {m : ℕ} (hb : 0 < b) (hm : 4 ≤ (m:ℝ))
    (hl : 6*m < log b) :
    (completions m m (2*((m:ℝ)+1)) (b-b/((m:ℝ)+1)) b).Nonempty := by
  let v := 2*((m:ℝ)+1)
  have hv : (m:ℝ) ≤ v := by unfold v; linarith
  have ha : 0 ≤ b-b/((m:ℝ)+1) := sub_nonneg.mpr (div_le_self hb.le (by linarith))
  have hπ : (⌊(0:ℝ)⌋₊.primesLE.card:ℝ) ≤ v/4 :=
    (primesThrough_bound le_rfl).trans (by linarith)
  have hc := completions_count ha (sub_le_self _ (by positivity)) (hm.trans hv) le_rfl
    le_rfl hπ
  have he : log ((2:ℝ)^⌊v⌋₊.primesLE.card) ≤ 7/10*((m:ℝ)+1) := by
    rw [log_pow]
    apply (mul_le_mul_of_nonneg_right (pi_at_twice (m := m)) (log_pos (by norm_num)).le).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [log_two_lt_d9]) (by positivity)
  have hp := (elementary_sieve_room hb hm (by positivity) hl he).trans_le hc
  obtain ⟨n,hn⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨n,full_completion ha hb.le hm hv hn⟩


theorem missing_above_small {X m : ℕ} (hm : 4 ≤ (m:ℝ)) (hx : 0 < (X:ℝ))
    (hl : 11*(m:ℝ)-2 ≤ log X) : ¬everyColumnHit X m := by
  let v := 2*((m:ℝ)+1)
  let D := barrierProduct m v m
  let b := (X:ℝ)/(D*m)
  have hp : 0 < (m:ℝ) := by linarith
  have hv : (m:ℝ) ≤ v := by unfold v; linarith
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr (barrier_pos ..)
  have hcost : log D ≤ 7/5*v := full_barrier_cost (by linarith) hv
  have hb : 0 < b := by unfold b; positivity
  have h₁ : 6*m < log b := by
    unfold b
    rw [log_div hx.ne' (by positivity),log_mul hD.ne' hp.ne']
    unfold v at hcost
    linarith only [hl,hcost,hm,log_le_sub_one_of_pos hp]
  obtain ⟨n,hn⟩ := full_completion_exists hb hm h₁
  have hzv : v ≤ (m:ℝ)^2 := by unfold v; nlinarith
  have h₂ := completion_gives_column hx (by norm_num : (1:ℝ)<2) hp le_rfl
    (show 2 ≤ (m:ℝ) by linarith) le_rfl rfl hzv rfl rfl hn
  intro h
  rw [(everyColumnHit_iff X m).mp h] at h₂
  exact notMem_empty _ h₂

end
end Goldbach
