module

public import Goldbach.GridSelection
public import Goldbach.Central
public import Goldbach.GridMod

/-!
# Fixed finite real alphabets force almost full degree

Two long prime steps give a common period on the outer segments.
The values in the middle are averages of pairs from those segments.
A polynomial test recovers the period on the rest of the grid.
-/

@[expose] public section

open Filter Finset Polynomial
open scoped Classical
namespace Goldbach
noncomputable section

theorem period_in_middle {n w p q r : ℕ} {f : ℕ → ℝ}
    (hqr : q < r) (hrp : r ≤ 2*p) (hh : r-q ≤ w) (hs : 2*p + 2*w ≤ n)
    (hq : ∀ i, i + q ≤ n → f (i + q) = f i)
    (hr : ∀ i, i + r ≤ n → f (i + r) = f i)
    (hp : ∀ i, i + 2*p ≤ n → 2 * f (i + p) = f i + f (i + 2*p)) :
    ∀ k : ℕ, p ≤ k → k + p ≤ n - (r-q) → f (k + (r-q)) = f k := by
  intro k low high
  let i := k - p
  have hl : i + p = k := Nat.sub_add_cancel low
  have h₁ : f (i + (r-q)) = f i := by
    rw [← hq (i + (r-q)) (by omega), show i + (r-q) + q = i + r by omega,
      hr i (by omega)]
  have h₂ : f (i + (r-q) + 2*p) = f (i + 2*p) := by
    let j := i + 2*p - q
    rw [show i + (r-q) + 2*p = j + r by unfold j; omega,
      show i + 2*p = j + q by unfold j; omega,
      hr j (by unfold j; omega), hq j (by unfold j; omega)]
  have hmid := hp (i + (r-q)) (by omega)
  rw [show i + (r-q) + p = k + (r-q) by omega, h₁, h₂,
      ← hp i (by omega), hl] at hmid
  linarith only [hmid]

theorem polynomial_period {H : ℝ[X]} {h : ℕ} (hh : 0 < h)
    (he : H.comp (X + C (h : ℝ)) - H = 0) :
    H = C (H.eval 0) := by
  have hp : ∀ x : ℝ, H.eval (x + h) = H.eval x := by
    intro x
    have ht := congrArg (eval x) (sub_eq_zero.mp he)
    simpa only [eval_comp, eval_add, eval_C, eval_X] using ht
  have ha : ∀ i : ℕ, H.eval (i * (h : ℝ)) = H.eval 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, add_mul, one_mul, hp, ih]
  have hi : Function.Injective (fun i : ℕ => (i : ℝ) * (h : ℝ)) := by
    intro a b ht
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ (by positivity : (h : ℝ) ≠ 0) ht)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨i,rfl⟩
  exact (ha i).trans eval_C.symm

/-- On a fixed finite real alphabet the degree of every nonconstant
profile eventually exceeds any fixed fraction a of the grid length. -/
theorem finite_grid_rigidity (A : Finset ℝ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℝ[X], (H.natDegree : ℝ) ≤ a * n →
      (∀ i : ℕ, i ≤ n → H.eval (i : ℝ) ∈ A) → H = C (H.eval 0) := by
  obtain ⟨m,M,hm,hM,hv⟩ := finite_separation A
  obtain ⟨B,hB⟩ := grid_mod_period A
  filter_upwards [grid_steps ha ha1 hm hM B] with n ht
  obtain ⟨w,p,q,r,hw,pp,pq,pr,bp,bq,br,hqr,hrp,hh,hs,lq,hd',hscale⟩ := ht
  intro H hdeg hA
  have hdq : H.natDegree < q := by exact_mod_cast hdeg.trans_lt lq
  have hd : H.natDegree + 10 * w ≤ n := by
    exact_mod_cast (show (H.natDegree : ℝ) + 10 * w ≤ n by linarith only [hdeg,hd'])
  let f : ℕ → ℝ := fun k => H.eval k
  have hq : ∀ i, i + q ≤ n → f (i + q) = f i := by
    intro i hi
    exact (hB q pq bq H i).1 hdq (fun j hj => hA _ (by omega))
  have hr : ∀ i, i + r ≤ n → f (i + r) = f i := by
    intro i hi
    exact (hB r pr br H i).1 (by omega) (fun j hj => hA _ (by omega))
  have hp : ∀ i, i + 2*p ≤ n → 2 * f (i + p) = f i + f (i + 2*p) := by
    intro i hi
    exact (hB p pp bp H i).2 (by omega) (fun j hj => hA _ (by omega))
  let h := r-q
  let N := n-h
  let G := H.comp (X + C (h : ℝ)) - H
  have hN : N ≤ n := Nat.sub_le _ _
  have hsc : M * ((N:ℝ)+1)^8 < m * (w:ℝ)^9 := by
    refine lt_of_le_of_lt ?_ hscale
    apply mul_le_mul_of_nonneg_left _ hM.le
    exact pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr hN) _) _
  have hdeg' : G.natDegree + 8*w ≤ N := by
    have h₁ : G.natDegree ≤ H.natDegree := by
      refine (natDegree_sub_le _ _).trans ?_
      rw [natDegree_comp, natDegree_X_add_C, mul_one, max_self]
    unfold N h
    omega
  have hg : ∀ k : ℕ, G.eval (k : ℝ) =
      H.eval ((k+h : ℕ) : ℝ) - H.eval (k : ℝ) := by
    intro k
    simp only [G,eval_sub,eval_comp,eval_add,eval_X,eval_C,Nat.cast_add]
  apply polynomial_period (show 0 < h by unfold h; omega)
  refine central_rigidity (p := p) hw (by unfold N h; omega) hm hM hsc (G := G) hdeg' ?_ ?_
  · intro k hk
    rw [hg]
    unfold N h at hk
    exact hv _ (hA _ (by unfold h; omega)) _ (hA k (by omega))
  · intro k hk hk'
    rw [hg]
    exact sub_eq_zero.mpr (period_in_middle hqr hrp hh hs hq hr hp k hk hk')

end
end Goldbach
