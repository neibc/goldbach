module

public import Goldbach.Deletion
public import Goldbach.PrimeSupply
public import Mathlib.Data.Finset.Powerset

/-!
# Recovery on products of finite sets of odd primes

First eliminate proper subsets of the small coordinates. Among the
remaining terms, induction on the number of large coordinates leaves
only the one-deletion sum in the next dimension. Its vanishing on a
shell extends downwards and determines every surviving coefficient.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

/-- Reduce the sum over all subsets to the terms missing one large prime. -/
theorem shell_deletion_add {G : Type*} [AddCommMonoid G] {R U : Finset ℕ} (hd : Disjoint R U)
    {a : Finset ℕ → G} (hall : ∑ Z ∈ (R ∪ U).powerset, a Z = 0)
    (htop : a (R ∪ U) = 0)
    (hsmall : ∀ T ⊂ R, ∀ J ⊆ U, a (T ∪ J) = 0)
    (hlarge : ∀ J ⊆ U, J.card + 1 < U.card → a (R ∪ J) = 0) :
    ∑ p ∈ U, a (R ∪ U.erase p) = 0 := by
  rw [← hall]
  apply sum_of_injOn (fun p => R ∪ U.erase p)
  · intro p hp q _ he
    change p ∈ U at hp
    by_contra h
    have hp' : p ∈ R ∪ U.erase q := mem_union_right R (mem_erase.mpr ⟨h,hp⟩)
    dsimp at he
    rw [← he] at hp'
    exact (mem_union.mp hp').elim (fun h' => disjoint_left.mp hd h' hp)
      (fun h' => notMem_erase p U h')
  · intro p _
    exact mem_powerset.mpr (union_subset_union (Subset.refl _) (erase_subset p U))
  · intro Z hZ hno
    have hz := mem_powerset.mp hZ
    have he : Z ∩ R ∪ Z ∩ U = Z := by
      rw [← inter_union_distrib_left,inter_eq_left.mpr hz]
    have hs : Z ∩ R ⊆ R := inter_subset_right
    have hj : Z ∩ U ⊆ U := inter_subset_right
    by_cases hr : Z ∩ R = R
    · rw [hr] at he
      rw [← he]
      rcases lt_or_ge ((Z ∩ U).card+1) U.card with h | h
      · exact hlarge _ hj h
      by_cases hu : Z ∩ U = U
      · rwa [hu]
      obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card
        (lt_of_not_ge fun h' => hu (eq_of_subset_of_card_le hj h'))
      have eq := eq_of_subset_of_card_le (subset_erase.mpr ⟨hj,hp'⟩)
        (by rw [card_erase_of_mem hp]; omega)
      exact absurd ⟨p,hp,by dsimp; rwa [← eq]⟩ hno
    · rw [← he]
      exact hsmall _ (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hr⟩) _ hj
  · intro p _
    rfl


theorem shell_deletion {R U : Finset ℕ} (hd : Disjoint R U)
    {a : Finset ℕ → ℝ} (hall : ∑ Z ∈ (R ∪ U).powerset, a Z = 0)
    (htop : a (R ∪ U) = 0)
    (hsmall : ∀ T ⊂ R, ∀ J ⊆ U, a (T ∪ J) = 0)
    (hlarge : ∀ J ⊆ U, J.card + 1 < U.card → a (R ∪ J) = 0) :
    deletionSum (fun J => a (R ∪ J)) U = 0 := by
  exact shell_deletion_add hd hall htop hsmall hlarge

/-- Product comparison for replacing primes of the original set by
primes in a fixed short interval. -/
theorem replacement_product {Y t : ℝ} (hY : 2 ≤ Y) (ht : 1 < t)
    {I U : Finset ℕ} (hi : bigPrimes Y I) (hu : U.card = I.card + 1)
    (hnew : ∀ p ∈ U \ I, (p : ℝ) ≤ t * Y) :
    (∏ p ∈ U, (p : ℝ)) ≤ (∏ p ∈ I, (p : ℝ)) * Y * t ^ U.card := by
  have hy : 0 < Y := by linarith
  have ht' : 0 < t := by linarith
  have hdiff : (U \ I).card = (I \ U).card + 1 := by
    have h₁ := card_sdiff_add_card_inter U I
    have h₂ := card_sdiff_add_card_inter I U
    rw [inter_comm] at h₂
    omega
  have hl : Y ^ (I \ U).card ≤ ∏ p ∈ I \ U, (p : ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hy.le) fun p hp => (hi _ (mem_sdiff.mp hp).1).2.le
  have hh : (∏ p ∈ U \ I, (p : ℝ)) ≤ (t * Y) ^ (U \ I).card := by
    rw [← prod_const]
    exact prod_le_prod₀ (by intros; positivity) hnew
  have he : (∏ p ∈ U, (p : ℝ)) * (∏ p ∈ I \ U, (p : ℝ)) =
      (∏ p ∈ I, (p : ℝ)) * ∏ p ∈ U \ I, (p : ℝ) := by
    have h : ∀ A B : Finset ℕ, Disjoint A (B \ A) := by
      intro A B
      exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (h U I),← prod_union (h I U),union_sdiff_symm]
  apply le_of_mul_le_mul_right _ ((pow_pos hy _).trans_le hl)
  rw [he,show (∏ p ∈ I, (p : ℝ)) * Y * t ^ U.card * (∏ p ∈ I \ U, (p : ℝ)) =
    (∏ p ∈ I, (p : ℝ)) * (t ^ U.card * ((∏ p ∈ I \ U, (p : ℝ)) * Y)) by ring]
  refine mul_le_mul_of_nonneg_left (hh.trans ?_) (bigPrimes_prod_pos hi).le
  rw [mul_pow]
  refine mul_le_mul (pow_le_pow_right₀ ht.le (card_le_card sdiff_subset)) ?_
    (by positivity) (by positivity)
  rw [hdiff,pow_succ]
  exact mul_le_mul_of_nonneg_right hl hy.le


/-- If the deletion sum vanishes on the shell in the next dimension,
all coefficients up to the given product cutoff vanish. -/
theorem recover_one_layer {K j : ℕ} {X Y t D r : ℝ}
    (hx : 0 < X) (hY : 2 ≤ Y) (ht : 1 < t) (hr : 1 ≤ r)
    (hdy : D * Y ≤ X) (hdK : D < Y ^ K) (hs : primeSupply K Y t)
    {I : Finset ℕ} (hi : bigPrimes Y I) (hc : I.card = j)
    (hd : r * (∏ p ∈ I, (p : ℝ)) ≤ D) (b : Finset ℕ → ℝ)
    (ha : j < K → ∀ U : Finset ℕ, U.card = j + 1 → bigPrimes Y U →
      X < r * (∏ p ∈ U, (p : ℝ)) → r * (∏ p ∈ U, (p : ℝ)) ≤ X * t ^ (j + 1) →
      deletionSum b U = 0) : b I = 0 := by
  have hy : 1 < Y := by linarith
  have ht' : 0 < t := by linarith
  have hr' : 0 < r := by linarith
  have hk : j < K := by
    by_contra! h
    refine (not_le.mpr hdK) ((pow_le_pow_right₀ hy.le h).trans ?_)
    rw [← hc, ← prod_const]
    exact (prod_le_prod₀ (fun _ _ => (zero_lt_one.trans hy).le)
      (fun p hp => (hi p hp).2.le)).trans
      ((le_mul_of_one_le_left (bigPrimes_prod_pos hi).le hr).trans hd)
  obtain ⟨E,he,hec,heb,hval⟩ := extra_primes hY ht hs (I := I) (by omega)
  have hw : 2*j+1 ≤ (I ∪ E).card := by
    rw [card_union_of_disjoint he]; omega
  refine deletion_injective _ hw b ?_ I subset_union_left hc
  intro U hu hcu
  have hbu : bigPrimes Y U := by
    intro p hp
    exact (mem_union.mp (hu hp)).elim (hi p) (heb p)
  refine shell_extension hy ht hx hr hk hs ∅ (by simp; omega) b
    (fun S hS hb _ => ha hk S hS hb) U hcu hbu (by simp) ?_
  have hup := replacement_product hY ht hi (show U.card = I.card + 1 by omega)
    (fun p hp => hval p ((mem_union.mp (hu (mem_sdiff.mp hp).1)).resolve_left
      (mem_sdiff.mp hp).2))
  rw [hcu] at hup
  refine (mul_le_mul_of_nonneg_left hup hr'.le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hd
    (zero_lt_one.trans hy).le).trans hdy) (by positivity)


def oddPrimeSet (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ Odd p

/-- Finite recovery criterion with an explicit supply hypothesis and
an arbitrary cutoff satisfying the two displayed size conditions. -/
theorem set_recovery {K : ℕ} {X Y t D : ℝ}
    (hx : 0 < X) (hY : 2 ≤ Y) (ht : 1 < t) (htk : t ^ K ≤ 2)
    (hdx : D ≤ X) (hdy : D * Y ≤ X) (hdK : D < Y ^ K)
    (hs : primeSupply K Y t) (a : Finset ℕ → ℝ)
    (hsup : ∀ S : Finset ℕ, D < ∏ p ∈ S, (p : ℝ) → a S = 0)
    (hall : ∀ S, oddPrimeSet S → X < (∏ p ∈ S, (p : ℝ)) →
      (∏ p ∈ S, (p : ℝ)) ≤ 2 * X → ∑ Z ∈ S.powerset, a Z = 0) :
    ∀ S, oddPrimeSet S → a S = 0 := by
  have hmain : ∀ R : Finset ℕ, oddPrimeSet R → (∀ p ∈ R, (p : ℝ) ≤ Y) →
      ∀ j : ℕ, ∀ I : Finset ℕ, bigPrimes Y I → I.card = j → a (R ∪ I) = 0 := by
    intro R
    induction R using Finset.strongInductionOn with
    | _ R ihr =>
      intro hr hsmall j
      have hdisj : ∀ U, bigPrimes Y U → Disjoint R U :=
        fun _ hu => disjoint_left.mpr fun p hpr hpu => (hu p hpu).2.not_ge (hsmall p hpr)
      let r := ∏ p ∈ R, (p : ℝ)
      have hrl : 1 ≤ r := one_le_prod₀ fun p hp => by exact_mod_cast (hr p hp).1.pos
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        intro I hi hc
        by_cases hbound : D < ∏ p ∈ R ∪ I, (p : ℝ)
        · exact hsup _ hbound
        rw [prod_union (hdisj I hi), not_lt] at hbound
        refine recover_one_layer hx hY ht hrl hdy hdK hs hi hc hbound
          (fun J => a (R ∪ J)) ?_
        intro hj U hcard hu hlo hhi
        have ho : oddPrimeSet (R ∪ U) := by
          intro p hp
          rcases mem_union.mp hp with hp | hp
          · exact hr p hp
          obtain ⟨hpr, hp'⟩ := hu p hp
          exact ⟨hpr,hpr.odd_of_ne_two (by rintro rfl; norm_num at hp'; linarith)⟩
        have h₁ : X < ∏ p ∈ R ∪ U, (p : ℝ) := by
          rw [prod_union (hdisj U hu)]
          exact hlo
        have h₂ : (∏ p ∈ R ∪ U, (p : ℝ)) ≤ 2 * X := by
          rw [prod_union (hdisj U hu),mul_comm (2 : ℝ)]
          exact hhi.trans (mul_le_mul_of_nonneg_left
            ((pow_le_pow_right₀ ht.le hj).trans htk) hx.le)
        refine shell_deletion (hdisj U hu) (hall _ ho h₁ h₂) (hsup _ (hdx.trans_lt h₁)) ?_ ?_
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

end
end Goldbach
