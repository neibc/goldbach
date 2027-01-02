module

public import Goldbach.JointReflection
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The central interval at 1978

The finite example uses the full central interval, with exact primality, squarefreeness and coprimality tests. The trial division list stops at 36.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

def central1978 : Finset PairIndex :=
  ((Icc 660 1318).image fun n : ℕ => (n,1978-n)).filter fun x =>
    x.1 % 2 = 1 ∧ x.2 % 2 = 1 ∧ x.1.Coprime x.2 ∧ Squarefree x.1 ∧ Squarefree x.2

theorem mem_central1978 (x : PairIndex) :
    x ∈ central1978 ↔ x.1 + x.2 = 1978 ∧ 1978 ≤ 3*x.1 ∧ 3*x.1 ≤ 2*1978 ∧
      Odd x.1 ∧ Odd x.2 ∧ x.1.Coprime x.2 ∧ Squarefree x.1 ∧ Squarefree x.2 := by
  rcases x with ⟨n,m⟩
  simp only [central1978,mem_filter,mem_image,mem_Icc,Prod.mk.injEq,Nat.odd_iff]
  rw [show (∃ a, (660 ≤ a ∧ a ≤ 1318) ∧ a=n ∧ 1978-a=m) ↔
      n+m=1978 ∧ 1978 ≤ 3*n ∧ 3*n ≤ 2*1978 by
    constructor
    · rintro ⟨i,⟨_,_⟩,_,_⟩
      omega
    intro h
    exact ⟨n,by omega,rfl,by omega⟩]
  simp only [and_assoc]

def trialList : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

theorem mem_trialList (p : ℕ) : p ∈ trialList ↔ p.Prime ∧ p < 37 := by
  have h : ∀ i < 37, i ∈ trialList ↔ Nat.Prime i := by decide
  by_cases hp : p < 37
  · simp only [h p hp,hp,and_true]
  simp only [trialList,List.mem_cons,List.not_mem_nil,hp,and_false,or_false,iff_false]
  omega

theorem trial_bound {n p : ℕ} (hn : n ≤ 1318) (h : p*p ≤ n) : p < 37 := by
  by_contra! hh
  have hh' := Nat.mul_le_mul hh hh
  omega

def trialPrime (n : ℕ) : Bool := trialList.all fun p => n%p != 0

def trialSquarefree (n : ℕ) : Bool := trialList.all fun p => n%(p*p) != 0

theorem trial_prime {n : ℕ} (h : 660 ≤ n) (hu : n ≤ 1318) :
    trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime,List.all_eq_true,mem_trialList,bne_iff_ne,ne_eq,← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro ht
    by_contra hf
    have hp := Nat.minFac_sq_le_self (by omega : 0 < n) hf
    rw [sq] at hp
    exact ht _ ⟨Nat.minFac_prime (by omega),trial_bound hu hp⟩ (Nat.minFac_dvd _)
  rintro hn p ⟨hp,hl⟩ hd
  have := hp.two_le
  rcases (Nat.dvd_prime hn).mp hd with hh | hh <;> omega

theorem trial_squarefree {n : ℕ} (h : 660 ≤ n) (hu : n ≤ 1318) :
    trialSquarefree n = true ↔ Squarefree n := by
  simp only [trialSquarefree,List.all_eq_true,mem_trialList,bne_iff_ne,ne_eq,
    ← Nat.dvd_iff_mod_eq_zero,Nat.squarefree_iff_prime_squarefree]
  refine ⟨fun ht p hp hd => ?_,fun hs p hp => hs p hp.1⟩
  exact ht p ⟨hp,trial_bound hu (Nat.le_of_dvd (by omega) hd)⟩ hd


def trialPair (n : ℕ) : Bool :=
  n%2 == 1 && (1978-n)%2 == 1 && n.gcd (1978-n) == 1 &&
    trialSquarefree n && trialSquarefree (1978-n)

def trialRows (P : Bool → Bool) : List PairIndex :=
  ((List.range' 660 659).filter fun n =>
    trialPair n && P (trialPrime n) && P (trialPrime (1978-n))).map fun n => (n,1978-n)

theorem trial_nodup (P : Bool → Bool) : (trialRows P).Nodup :=
  ((List.nodup_range' 1 (by decide)).filter _).map fun _ _ h => congrArg Prod.fst h

theorem mem_trialRows (P : Bool → Bool) (x : PairIndex) :
    x ∈ trialRows P ↔ x ∈ central1978 ∧
      P (decide x.1.Prime) = true ∧ P (decide x.2.Prime) = true := by
  rcases x with ⟨n,m⟩
  simp only [trialRows,List.mem_map,List.mem_filter,List.mem_range',Prod.mk.injEq,
    one_mul,Bool.and_eq_true,trialPair,beq_iff_eq,← Nat.coprime_iff_gcd_eq_one,
    mem_central1978,Nat.odd_iff]
  have eq (a : ℕ) (ha : 660 ≤ a) (hb : a ≤ 1318) :
      trialPrime a = decide a.Prime := by
    rw [Bool.eq_iff_iff,trial_prime ha hb,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨⟨j,hj,hi⟩,hs⟩,rfl,rfl⟩
    simp only [trial_squarefree (by omega : 660 ≤ i) (by omega : i ≤ 1318),
      trial_squarefree (by omega : 660 ≤ 1978-i) (by omega : 1978-i ≤ 1318),
      eq i (by omega) (by omega),eq (1978-i) (by omega) (by omega)] at hs
    obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := hs
    exact ⟨⟨by omega,by omega,by omega,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
  rintro ⟨⟨hl,h₁,h₂,ht⟩,h₃,h₄⟩
  refine ⟨n,⟨⟨n-660,by omega,by omega⟩,?_⟩,rfl,by omega⟩
  rw [show 1978-n = m by omega,trial_squarefree (by omega : 660 ≤ n) (by omega),
    trial_squarefree (by omega : 660 ≤ m) (by omega),
    eq n (by omega) (by omega),eq m (by omega) (by omega)]
  obtain ⟨a,b,c,d,e⟩ := ht
  exact ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,h₃⟩,h₄⟩


theorem trial_primeCells : primeCells central1978 = (trialRows id).toFinset := by
  ext x
  simp [primeCells,mem_trialRows]

theorem trial_compositeCells : compositeCells central1978 = (trialRows (!·)).toFinset := by
  ext x
  simp [compositeCells,mem_trialRows]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem primeCount1978 : (primeCells central1978).card = 20 := by
  rw [trial_primeCells,List.toFinset_card_of_nodup (trial_nodup _)]
  decide +kernel


def smallMask (x : PairIndex) : PairIndex := (x.1.gcd 5040, x.2.gcd 5040)

/-- Sorted by the first entry and then the second. Multiplicity includes orientation. -/
def masks1978 : List PairIndex :=
  List.replicate 6 (1,1) ++
  List.replicate 6 (1,3) ++
  List.replicate 2 (1,5) ++
  List.replicate 2 (1,7) ++
  List.replicate 3 (1,15) ++
  List.replicate 1 (1,21) ++
  List.replicate 2 (1,35) ++
  List.replicate 6 (3,1) ++
  List.replicate 9 (3,5) ++
  List.replicate 5 (3,7) ++
  List.replicate 2 (5,1) ++
  List.replicate 9 (5,3) ++
  List.replicate 1 (5,7) ++
  List.replicate 1 (5,21) ++
  List.replicate 2 (7,1) ++
  List.replicate 5 (7,3) ++
  List.replicate 1 (7,5) ++
  List.replicate 1 (7,15) ++
  List.replicate 3 (15,1) ++
  List.replicate 1 (15,7) ++
  List.replicate 1 (21,1) ++
  List.replicate 1 (21,5) ++
  List.replicate 2 (35,1)

def maskOrder (x y : PairIndex) : Bool := decide (100*x.1+x.2 ≤ 100*y.1+y.2)

def insertMask (a : PairIndex) : List PairIndex → List PairIndex
  | [] => [a]
  | b :: t => if maskOrder a b then a :: b :: t else b :: insertMask a t

def orderMasks (l : List PairIndex) : List PairIndex := l.foldr insertMask []

theorem insertMask_perm (a : PairIndex) (l : List PairIndex) :
    (insertMask a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    rw [insertMask]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap a b l)

theorem orderMasks_perm (l : List PairIndex) : (orderMasks l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (insertMask_perm a (orderMasks l)).trans (ih.cons a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem maskCount1978 : ((trialRows (!·)).map smallMask).Perm masks1978 := by
  have h : orderMasks ((trialRows (!·)).map smallMask) = masks1978 := by
    decide +kernel
  rw [← h]
  exact (orderMasks_perm _).symm

theorem compositeCount1978 : (compositeCells central1978).card = 72 := by
  rw [trial_compositeCells,List.toFinset_card_of_nodup (trial_nodup _),
    ← List.length_map (f := smallMask),maskCount1978.length_eq]
  decide

theorem sumMask1978 (f : PairIndex → ℝ) :
    (∑ x ∈ compositeCells central1978, f (smallMask x)) =
      (masks1978.map f).sum := by
  rw [trial_compositeCells,List.sum_toFinset _ (trial_nodup _),
    ← (maskCount1978.map f).sum_eq,List.map_map]
  rfl

theorem testMask1978 (P : PairIndex → Prop) :
    (∀ x ∈ compositeCells central1978, P (smallMask x)) ↔ ∀ a ∈ masks1978, P a := by
  rw [trial_compositeCells]
  simp only [List.mem_toFinset,← maskCount1978.mem_iff,List.mem_map]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact h _ hx
  exact fun h x hx => h _ ⟨_,hx,rfl⟩

end
end Goldbach
