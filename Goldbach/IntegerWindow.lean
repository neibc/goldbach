module

public import Goldbach.SquareSampling
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Windows with integer endpoints

Use X(m) = floor((1 + 1/m)^(m^2)). This quantity has an exact
integer formula and loses at most two units on the logarithmic scale.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

def integerEdge (m : ℕ) := (m+1)^(m^2) / m^(m^2)

theorem integerEdge_floor (m : ℕ) :
    integerEdge m = ⌊(((m:ℝ)+1)/m)^(m^2)⌋₊ := by
  rw [div_pow,← Nat.cast_add_one,← Nat.cast_pow,← Nat.cast_pow,Nat.floor_div_natCast,
    Nat.floor_natCast,integerEdge]

theorem integerEdge_bound {m : ℕ} (hm : 2 ≤ m) :
    0 < (integerEdge m : ℝ) ∧
    (m:ℝ) - 2 ≤ log (integerEdge m) ∧ log (integerEdge m) ≤ (m:ℝ) := by
  let u : ℝ := ((m:ℝ)+1)/m
  let v := u^(m^2)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := pow_pos hu _
  have hlog : (m:ℝ)-1 ≤ log v ∧ log v ≤ (m:ℝ) := by
    rw [show v = u^(m^2) from rfl,log_pow,Nat.cast_pow]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (one_sub_inv_le_log_of_pos hu) (sq_nonneg _))
      unfold u
      field_simp
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hu) (sq_nonneg _)) ?_
    unfold u
    field_simp
    linarith
  have hv' : 2 ≤ v := by linarith [log_le_sub_one_of_pos hv,hlog.1]
  rw [integerEdge_floor]
  have hfloor : v/2 ≤ ⌊v⌋₊ := by linarith [Nat.lt_floor_add_one v]
  have hh := (half_pos hv).trans_le hfloor
  refine ⟨hh,?_,(log_le_log hh (Nat.floor_le hv.le)).trans hlog.2⟩
  have hl := log_le_log (half_pos hv) hfloor
  rw [log_div hv.ne' (by norm_num)] at hl
  linarith [hlog.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def edgeCount (n : ℕ) : ℕ :=
  let X := (integerEdge (n^2) : ℝ)
  (zeroColumns X (2*X) (X / (n:ℝ)^2)).card


theorem critical_comparison {C : ℝ} (hC : 1 < C) :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ, 0 < X → (C-1)*Y - 2 ≤ log X → log X ≤ (C-1)*Y →
      |logCritical C Y - log (1 + ((zeroColumns X (C*X) (X/Y)).card : ℝ))| ≤ 4*√Y := by
  filter_upwards [critical_count hC zero_lt_one,eventually_ge_atTop 1] with Y h hy
  intro X hx hl hu
  have he := (h (exp ((C-1)*Y)) (exp_pos _) (log_exp _).le).1
  have hf := (h X hx hu).1
  simp only [columnExcess,log_exp,one_mul,abs_le] at he hf
  have ht : 1 ≤ √Y := by simpa using sqrt_le_sqrt hy
  have h₁ : max (log X - minPowerCost C Y - √Y) 0 ≤
      max ((C-1)*Y - minPowerCost C Y - √Y) 0 :=
    max_le_max (by linarith) le_rfl
  have h₂ : max ((C-1)*Y - minPowerCost C Y - √Y) 0 ≤
      max (log X - minPowerCost C Y - √Y) 0 + 2 := by
    apply max_le
    · linarith [le_max_left (log X - minPowerCost C Y - √Y) 0]
    linarith [le_max_right (log X - minPowerCost C Y - √Y) 0]
  rw [abs_le]
  unfold logCritical
  dsimp only
  constructor <;> linarith

theorem edge_comparison :
    ∀ᶠ n : ℕ in atTop,
      |logCritical 2 ((n:ℝ)^2) - log (1 + (edgeCount n : ℝ))| ≤ 4*(n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (critical_comparison (by norm_num : (1:ℝ)<2)),
    eventually_ge_atTop 2] with n h hn
  obtain ⟨hp,hl,hu⟩ := integerEdge_bound (m := n^2) (by nlinarith)
  rw [Nat.cast_pow] at hl hu
  have hh := h _ hp (by linarith) (by linarith)
  rw [sqrt_sq (Nat.cast_nonneg _)] at hh
  exact hh

def squareSmall (f : ℕ → ℕ) (b : ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, log (1 + (f n : ℝ)) ≤ K * ((n:ℝ)^2)^b

theorem edge_iff {b : ℝ} (hb : 1/2 ≤ b) (hb' : b < 1) :
    squareSmall edgeCount b ↔ intervalDeficit 2 b := by
  rw [← square_lattice_iff (by norm_num : (1:ℝ) < 2) (h := 1) zero_lt_one hb hb',smallOn]
  simp only [squareSmall,squareGrid,one_mul]
  have ht : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ ((n:ℝ)^2)^b := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (Nat.one_le_cast.mpr hn :
      (1:ℝ) ≤ n) (n := 2)) hb
    rwa [← sqrt_eq_rpow,sqrt_sq (Nat.cast_nonneg _)] at h
  constructor <;> rintro ⟨K,hK,hk⟩ <;> refine ⟨K+4,by positivity,?_⟩ <;>
    filter_upwards [edge_comparison,ht,hk] with n hh hm h <;>
      rw [abs_le] at hh <;> linarith

end
end Goldbach
