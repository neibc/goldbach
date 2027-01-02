module

public import Goldbach.ColumnCodes

/-!
# Recording the bin of a large forced divisor

Odd cofactors leave the exponent of two available as a lossless record of the bin index.
-/

@[expose] public section

open Finset Filter Real Topology
namespace Goldbach
noncomputable section

theorem power_bin_order {i j q p : ℕ} (hq : Odd q) (h : 2^i*q = 2^j*p) : j ≤ i := by
  by_contra! hj
  have hd : 2^i*2 ∣ 2^i*q := by
    rw [h,← pow_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) _
  have h₂ := hq.of_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) hd)
  exact (by decide : ¬ Odd (2:ℕ)) h₂

def cofactorCode (m j : ℕ → ℕ) (d : ℕ) := 2 ^ j d * (d / m (j d))

theorem cofactorCode_injective {m j : ℕ → ℕ} {S : Finset ℕ}
    (ho : ∀ d ∈ S, Odd d) (hm : ∀ d ∈ S, m (j d) ∣ d) :
    Set.InjOn (cofactorCode m j) ↑S := by
  have hq (d : ℕ) (hd : d ∈ S) : Odd (d / m (j d)) :=
    (ho d hd).of_dvd_nat ⟨_,(Nat.div_mul_cancel (hm d hd)).symm⟩
  intro d hd e he h
  unfold cofactorCode at h
  have heq := le_antisymm (power_bin_order (hq e he) h.symm) (power_bin_order (hq d hd) h)
  rw [heq] at h
  have h' := congrArg (fun x : ℕ => x*m (j e)) (Nat.eq_of_mul_eq_mul_left
    (by positivity : 0 < 2^(j e)) h)
  have hde := hm d hd
  rw [heq] at hde
  simpa only [Nat.div_mul_cancel hde,Nat.div_mul_cancel (hm e he)] using h'

theorem cofactorCode_bound {m j : ℕ → ℕ} {d : ℕ} {X P : ℝ}
    (hp : 0 < d) (hd : (d:ℝ) ≤ X) (hm : m (j d) ∣ d)
    (hc : P + (j d : ℝ)*log 2 ≤ log (m (j d))) :
    cofactorCode m j d ∈ Icc 1 ⌊exp (log X - P)⌋₊ := by
  have hmp := Nat.pos_of_dvd_of_pos hm hp
  have hq := Nat.div_pos (Nat.le_of_dvd hp hm) hmp
  have he : 0 < cofactorCode m j d := by unfold cofactorCode; positivity
  refine mem_Icc.mpr ⟨he,Nat.le_floor ?_⟩
  rw [← log_le_log_iff (Nat.cast_pos.mpr he) (exp_pos _),log_exp]
  have hq₀ : 0 < ((d/m (j d) : ℕ) : ℝ) := Nat.cast_pos.mpr hq
  have h₁ : log ((d/m (j d) : ℕ) : ℝ) + log (m (j d)) ≤ log X := by
    rw [← log_mul hq₀.ne' (Nat.cast_pos.mpr hmp).ne',← Nat.cast_mul,Nat.div_mul_cancel hm]
    exact log_le_log (Nat.cast_pos.mpr hp) hd
  rw [cofactorCode,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_mul (by positivity) hq₀.ne',log_pow]
  linarith

theorem cofactor_count {S : Finset ℕ} (m j : ℕ → ℕ) {X P : ℝ}
    (h : ∀ d ∈ S, 0 < d ∧ (d:ℝ) ≤ X ∧ Odd d ∧ m (j d) ∣ d ∧
      P + (j d : ℝ)*log 2 ≤ log (m (j d))) :
    (S.card : ℝ) ≤ exp (log X-P) := by
  have hi : Set.InjOn (cofactorCode m j) ↑S :=
    cofactorCode_injective (fun d hd => (h d hd).2.2.1) (fun d hd => (h d hd).2.2.2.1)
  have hmap : Set.MapsTo (cofactorCode m j) ↑S ↑(Icc 1 ⌊exp (log X-P)⌋₊) := by
    intro d hd
    obtain ⟨hp,hx,_,hm,hc⟩ := h d hd
    exact cofactorCode_bound hp hx hm hc
  have he := card_le_card_of_injOn _ hmap hi
  rw [Nat.card_Icc,Nat.add_sub_cancel] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (exp_pos _).le)

end
end Goldbach
