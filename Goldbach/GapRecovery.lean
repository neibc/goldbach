module

public import Goldbach.GapStep
public import Goldbach.Recovery

/-!
# Recovering divisor coefficients using distinct prime gaps

Each large prime p can be assigned any larger prime s(p). For a column
d, the possible final prime must fit after each large prime of d has
been increased once. Distinctness is required of the factors of d, but
the larger primes may coincide with one another or with other factors.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

variable {G : Type*} [AddCommMonoid G]

/-- Replace each large prime by its assigned successor in a formal product. -/
def raisedProduct (Y : ℝ) (s : ℕ → ℕ) (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S, if Y < (p : ℝ) then s p else p

theorem raised_product_union {Y : ℝ} {R I : Finset ℕ} (s : ℕ → ℕ)
    (hr : ∀ p ∈ R, (p : ℝ) ≤ Y) (hi : bigPrimes Y I) :
    (raisedProduct Y s (R ∪ I) : ℝ) = (∏ p ∈ R, (p : ℝ)) * ∏ p ∈ I, (s p : ℝ) := by
  have hd : Disjoint R I := disjoint_left.mpr fun p hp hq => (hi p hq).2.not_ge (hr p hp)
  rw [raisedProduct, prod_union hd, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  congr 1
  · exact prod_congr rfl fun p h => by rw [ite_eq_right (not_lt.mpr (hr p h))]
  · exact prod_congr rfl fun p h => by rw [ite_eq_left (hi p h).2]

/-- One extra prime for the column d. -/
def gapTest (X Z Y : ℝ) (s : ℕ → ℕ) (d : ℕ) : Prop :=
    ∃ q : ℕ, q.Prime ∧ Y < (q : ℝ) ∧ X < (d : ℝ)*q ∧
      (raisedProduct Y s d.primeFactors : ℝ) * q ≤ Z

/-- Supply of one extra prime for each eligible product. -/
def gapSupply (X Z Y : ℝ) (D : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ D → Odd d → Squarefree d → gapTest X Z Y s d

theorem gap_set_completion {X Z Y : ℝ} {D : ℕ} {s : ℕ → ℕ}
    {R : Finset ℕ}
    (hr : ∀ p ∈ R, (p : ℝ) ≤ Y) {I : Finset ℕ} (hi : bigPrimes Y I)
    (ho : oddPrimeSet (R ∪ I)) (hd : (∏ p ∈ R ∪ I, p) ≤ D)
    (hq : gapTest X Z Y s (∏ p ∈ R ∪ I, p)) :
    (∀ p ∈ I, p ≤ D) ∧
    ∃ q : ℕ, q.Prime ∧ Y < (q : ℝ) ∧
      X < (∏ p ∈ R, (p : ℝ)) * (∏ p ∈ I, (p : ℝ)) * q ∧
      (∏ p ∈ R, (p : ℝ)) * (∏ p ∈ I, (s p : ℝ)) * q ≤ Z := by
  have hp : ∀ p ∈ R ∪ I, p.Prime := fun _ h => (ho _ h).1
  have hpos : 0 < ∏ p ∈ R ∪ I, p := prod_pos fun p h => (hp _ h).pos
  have hf := Nat.primeFactors_prod hp
  refine ⟨?_,?_⟩
  · intro p h
    have hm : p ∈ (∏ i ∈ R ∪ I, i).primeFactors := by rw [hf]; exact mem_union_right _ h
    exact (Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hm)).trans hd
  obtain ⟨q,hp',hY,lo,up⟩ := hq
  have hu : Disjoint R I := disjoint_left.mpr fun p h h' => (hi p h').2.not_ge (hr p h)
  rw [Nat.cast_prod, prod_union hu] at lo
  rw [hf, raised_product_union s hr hi] at up
  exact ⟨q,hp',hY,lo,up⟩

theorem gap_set_recovery {X Z Y : ℝ} {D : ℕ} {s : ℕ → ℕ}
    (hY : 2 ≤ Y) (hdx : (D : ℝ) ≤ X)
    (hs : ∀ x : ℕ, x.Prime → Y < (x : ℝ) → (s x).Prime ∧ x < s x)
    (a : Finset ℕ → G)
    (hq : ∀ S : Finset ℕ, oddPrimeSet S → a S ≠ 0 → gapTest X Z Y s (∏ p ∈ S, p))
    (hsup : ∀ S : Finset ℕ, D < (∏ p ∈ S, p) → a S = 0)
    (hall : ∀ S, oddPrimeSet S → X < (∏ p ∈ S, (p : ℝ)) →
      (∏ p ∈ S, (p : ℝ)) ≤ Z → ∑ T ∈ S.powerset, a T = 0) :
    ∀ S, oddPrimeSet S → a S = 0 := by
  have hmain : ∀ R : Finset ℕ, oddPrimeSet R → (∀ p ∈ R, (p : ℝ) ≤ Y) →
      ∀ j : ℕ, ∀ I : Finset ℕ, bigPrimes Y I → I.card = j → a (R ∪ I) = 0 := by
    intro R
    induction R using Finset.strongInductionOn with
    | _ R ihr =>
      intro hr hsmall j
      have hdisj : ∀ U, bigPrimes Y U → Disjoint R U :=
        fun _ hu => disjoint_left.mpr fun p hpr hpu => (hu p hpu).2.not_ge (hsmall p hpr)
      have odd : ∀ U, bigPrimes Y U → oddPrimeSet (R ∪ U) := by
        intro U hu p hp
        rcases mem_union.mp hp with hp | hp
        · exact hr p hp
        obtain ⟨hpr,hp'⟩ := hu p hp
        exact ⟨hpr,hpr.odd_of_ne_two (by rintro rfl; norm_num at hp'; linarith)⟩
      let r := ∏ p ∈ R, (p : ℝ)
      have hr₀ : 0 ≤ r := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        apply gap_shell_zero (X := X) (Z := Z) (D := D) (b := fun I => a (R ∪ I))
          hr₀ hr₀ hs
        · intro I hi _ hn
          exact gap_set_completion hsmall hi (odd _ hi)
            (le_of_not_gt fun h => hn (hsup _ h)) (hq _ (odd _ hi) hn)
        intro U hu hcard hlo hhi
        have h₁ : X < ∏ p ∈ R ∪ U, (p : ℝ) := by
          rw [prod_union (hdisj U hu)]
          exact hlo
        have h₂ : (∏ p ∈ R ∪ U, (p : ℝ)) ≤ Z := by
          rw [prod_union (hdisj U hu)]
          exact hhi
        have h₃ : D < ∏ p ∈ R ∪ U, p := by
          rw [← Nat.cast_prod] at h₁
          exact_mod_cast (hdx.trans_lt h₁)
        refine shell_deletion_add (hdisj U hu) (hall _ (odd _ hu) h₁ h₂) (hsup _ h₃) ?_ ?_
        · intro T hT J hJ
          exact ihr T hT (fun p hp => hr p (hT.1 hp))
            (fun p hp => hsmall p (hT.1 hp)) J.card J (fun p hp => hu p (hJ hp)) rfl
        · intro J hJ hl
          exact ihj J.card (by omega) J (fun p hp => hu p (hJ hp)) rfl
  intro S ho
  let R := S.filter fun p : ℕ => (p : ℝ) ≤ Y
  have hr : R ⊆ S := filter_subset _ _
  have hb : bigPrimes Y (S \ R) := by
    intro p hp
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
    exact ⟨(ho p hp').1,lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hp',h⟩)⟩
  have he := hmain R (fun p hp => ho p (hr hp)) (fun _ hp => (mem_filter.mp hp).2)
    _ _ hb rfl
  rwa [union_sdiff_of_subset hr] at he


/-- Only the columns at nonzero coefficients need to pass the gap test.
Over an arbitrary additive commutative monoid we prove the zero-output
implication. No multiplication or cancellation of coefficients is required. -/
theorem divisor_recovery_selected {X Z Y : ℝ} {D : ℕ} {s : ℕ → ℕ}
    (hY : 2 ≤ Y) (hdx : (D : ℝ) ≤ X)
    (hs : ∀ x : ℕ, x.Prime → Y < (x : ℝ) → (s x).Prime ∧ x < s x)
    (c : ℕ → G)
    (hq : ∀ d : ℕ, 1 ≤ d → d ≤ D → Odd d → Squarefree d → c d ≠ 0 → gapTest X Z Y s d)
    (hz : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ Z → Odd n → Squarefree n →
      (∑ d ∈ Icc 1 D, if d ∣ n then c d else 0) = 0) :
    ∀ d : ℕ, 1 ≤ d → d ≤ D → Odd d → Squarefree d → c d = 0 := by
  let a (S : Finset ℕ) := if (∏ p ∈ S, p) ≤ D then c (∏ p ∈ S, p) else 0
  have hall : ∀ S, oddPrimeSet S → a S = 0 := by
    apply gap_set_recovery hY hdx hs a
    · intro S h hn
      have hp : ∀ p ∈ S, p.Prime := fun _ h' => (h _ h').1
      have hd : (∏ p ∈ S, p) ≤ D := le_of_not_gt fun h' => hn (ite_eq_right h'.not_ge)
      apply hq _ (prod_pos fun p h' => (hp p h').pos) hd
        (odd_prod_of_odd S (fun p h' => (h _ h').2)) (prime_set_squarefree hp)
      simpa only [a,ite_eq_left hd] using hn
    · intro S h
      exact ite_eq_right h.not_ge
    · intro S h hlo hhi
      have hp : ∀ p ∈ S, p.Prime := fun _ h' => (h _ h').1
      apply (divisor_products_powerset c D hp).trans
      exact hz _ (by push_cast; exact hlo) (by push_cast; exact hhi)
        (odd_prod_of_odd S (fun p hp => (h p hp).2)) (prime_set_squarefree hp)
  intro d _ hd ho hf
  have he := hall d.primeFactors (fun _ hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩)
  simpa only [a, Nat.prod_primeFactors_of_squarefree hf, ite_eq_left hd] using he

theorem divisor_recovery_gaps {X Z Y : ℝ} {D : ℕ} {s : ℕ → ℕ}
    (hY : 2 ≤ Y) (hdx : (D : ℝ) ≤ X)
    (hs : ∀ x : ℕ, x.Prime → Y < (x : ℝ) → (s x).Prime ∧ x < s x)
    (hq : gapSupply X Z Y D s)
    (c : ℕ → G)
    (hz : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ Z → Odd n → Squarefree n →
      (∑ d ∈ Icc 1 D, if d ∣ n then c d else 0) = 0) :
    ∀ d : ℕ, 1 ≤ d → d ≤ D → Odd d → Squarefree d → c d = 0 :=
  divisor_recovery_selected hY hdx hs c (fun d h₁ h₂ h₃ h₄ _ => hq d h₁ h₂ h₃ h₄) hz

end
end Goldbach
