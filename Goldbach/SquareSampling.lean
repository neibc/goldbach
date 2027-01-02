module

public import Goldbach.LatticeCost

/-!
# Sparse sampling at square indices

Square indices leave gaps of order the square root of the
multiplier scale, which still permits the one-sided implication.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

def squareGrid (h : ℝ) (n : ℕ) := h * (n:ℝ)^2

theorem squareGrid_limit {h : ℝ} (hh : 0 < h) : Tendsto (squareGrid h) atTop atTop :=
  ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hh

theorem square_coverage {h b : ℝ} (hh : 0 < h) (hb : 1/2 ≤ b) :
    leftCoverage (squareGrid h) b := by
  refine ⟨2*√h,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx₀ := zero_le_one.trans hx
  let t := √(x/h)
  let n := ⌊t⌋₊
  have h₀ : 0 ≤ t := sqrt_nonneg _
  have he : h*t^2 = x := by rw [sq_sqrt (div_nonneg hx₀ hh.le),mul_div_cancel₀ _ hh.ne']
  have hl : (n:ℝ) ≤ t := Nat.floor_le h₀
  have hu : t < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2) hh.le).trans_eq he
  have hm : x - squareGrid h n ≤ 2*h*t := by
    have hd : (t-(n:ℝ)) * (t+(n:ℝ)) ≤ 2*t := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (show t-(n:ℝ) ≤ 1 by linarith) (by positivity : 0 ≤ t+(n:ℝ)))
      linarith
    unfold squareGrid
    linarith only [mul_le_mul_of_nonneg_left hd hh.le,he]
  have he' : 2*h*t = 2*√h*√x := by
    rw [show t = √x/√h from sqrt_div hx₀ h]
    have := sqrt_pos.mpr hh
    field_simp
    rw [sq_sqrt hh.le]
  rw [he',sqrt_eq_rpow x] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hb)
    (by positivity))

theorem square_lattice_iff {C h b : ℝ} (hC : 1 < C) (hh : 0 < h)
    (hb : 1/2 ≤ b) (hb' : b < 1) :
    smallOn C (squareGrid h) b ↔ intervalDeficit C b :=
  smallOn_iff hC hb hb' (squareGrid_limit hh) (square_coverage hh hb)

theorem dyadic_grid_eq {C : ℝ} (hC : 1 < C) (n : ℕ) :
    exp ((C-1)*(log 2/(C-1)*n)) = (2:ℝ)^n := by
  have h := sub_ne_zero.mpr hC.ne'
  rw [← mul_assoc,mul_div_cancel₀ _ h,mul_comm,exp_nat_mul,exp_log (by norm_num)]

end
end Goldbach
