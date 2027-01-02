module

public import Goldbach.JointInversion
public import Mathlib.Topology.Order.OrderClosed

/-!
# Two positive probes and the exact slack in the bound

The first atom on either side stands for all the primes in that probe. The rest of the mass is not normalized. The two components of the slack separate positive values from the exceptional negative contributions.
-/

@[expose] public section

open Finset
namespace Goldbach
noncomputable section

open Filter Topology

structure JointProbe where
  s : Finset ℕ
  t : Finset ℕ
  m : ℕ → ℝ
  n : ℕ → ℝ
  f : PairIndex → ℝ
  hs : 1 ∉ s
  ht : 1 ∉ t
  hm : ∀ i ∈ s, 0 ≤ m i
  hn : ∀ j ∈ t, 0 ≤ n j
  ha : 1 ≤ m 1
  hb : 1 ≤ n 1
  unit : f (1,1) = 1

def probeLeft (p : JointProbe) : ℝ := ∑ i ∈ insert 1 p.s, p.m i * p.f (i,1)

def probeRight (p : JointProbe) : ℝ := ∑ j ∈ insert 1 p.t, p.n j * p.f (1,j)

def probeBoth (p : JointProbe) : ℝ :=
  ∑ i ∈ insert 1 p.s, ∑ j ∈ insert 1 p.t, p.m i * (p.n j * p.f (i,j))

def probeSlack (p : JointProbe) (g : PairIndex → ℝ) : ℝ :=
  (p.n 1-1)*(∑ i ∈ p.s, p.m i * g (i,1)) +
  (p.m 1-1)*(∑ j ∈ p.t, p.n j * g (1,j)) +
  ∑ i ∈ p.s, ∑ j ∈ p.t, p.m i * (p.n j * g (i,j))

def positiveSlack (p : JointProbe) : ℝ := probeSlack p (fun x => max (p.f x) 0)
def negativeSlack (p : JointProbe) : ℝ := probeSlack p (fun x => max (-p.f x) 0)

def probeLimit (a b : ℝ) : ℝ := a + b - a*b

theorem probe_slack_nonneg (p : JointProbe) (g : PairIndex → ℝ) (h : ∀ x, 0 ≤ g x) :
    0 ≤ probeSlack p g :=
  add_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr p.hb) (sum_nonneg fun i hi => mul_nonneg (p.hm i hi) (h _)))
    (mul_nonneg (sub_nonneg.mpr p.ha) (sum_nonneg fun j hj => mul_nonneg (p.hn j hj) (h _))))
    (sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (p.hm i hi) (mul_nonneg (p.hn j hj) (h _)))

theorem probe_slack_split (p : JointProbe) :
    probeSlack p p.f = positiveSlack p - negativeSlack p := by
  have e : p.f = fun x => max (p.f x) 0 - max (-p.f x) 0 := by
    ext x
    rcases le_total (p.f x) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring
  conv_lhs => rw [e]
  simp only [positiveSlack,negativeSlack,probeSlack,mul_sub,sum_sub_distrib]
  ring

theorem probe_slack_exact (p : JointProbe) :
    probeLeft p + probeRight p - probeBoth p + positiveSlack p =
      probeLimit (p.m 1) (p.n 1) + negativeSlack p := by
  have h : probeLeft p + probeRight p - probeBoth p + probeSlack p p.f =
      probeLimit (p.m 1) (p.n 1) := by
    have e (i : ℕ) : p.m i * (p.n 1 * p.f (i,1)) = p.n 1 * (p.m i * p.f (i,1)) := by ring
    simp only [probeLeft,probeRight,probeBoth,probeLimit,probeSlack,e,
      sum_insert p.hs,sum_insert p.ht,p.unit,sum_add_distrib,← mul_sum]
    ring
  rw [probe_slack_split] at h
  linarith only [h]


/-- Three estimates and the mass discarded from the original cost.
The estimates are inputs, not assumptions about the number of prime pairs. -/
def probeComparison (p : JointProbe) (v loss δ : ℝ) : Prop :=
  ∃ x y z : ℝ, v + loss ≤ x+y-z+δ ∧ x ≤ probeLeft p + δ ∧ y ≤ probeRight p + δ ∧
    probeBoth p ≤ z + δ ∧ negativeSlack p ≤ δ

theorem joint_probe_bound (p : JointProbe) {v loss δ : ℝ}
    (h : probeComparison p v loss δ) :
    v + loss + positiveSlack p ≤ probeLimit (p.m 1) (p.n 1) + 5*δ := by
  obtain ⟨x,y,z,h₀,h₁,h₂,h₃,h₄⟩ := h
  linarith only [h₀,h₁,h₂,h₃,h₄,probe_slack_exact p]

theorem joint_probe_upper (p : JointProbe) {v loss δ : ℝ}
    (h : probeComparison p v loss δ) (hl : 0 ≤ loss) :
    v ≤ probeLimit (p.m 1) (p.n 1) + 5*δ := by
  have hs : 0 ≤ positiveSlack p := probe_slack_nonneg _ _ fun _ => le_max_right _ _
  linarith only [hs,hl,joint_probe_bound p h]

/-- For any family of normalized values, comparison with arbitrarily accurate
probes and matching lower examples suffices for convergence. -/
theorem joint_probe_convergence {ι : Type} {l : Filter ι} (v : ι → ℝ) (a b : ℝ)
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, probeLimit a b - ε ≤ v i)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ (p : JointProbe) (loss : ℝ),
      0 ≤ loss ∧ probeComparison p (v i) loss ε ∧
        probeLimit (p.m 1) (p.n 1) ≤ probeLimit a b + ε) :
    Tendsto v l (𝓝 (probeLimit a b)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [lower ((probeLimit a b - x)/2) (by linarith)] with i hi
    linarith only [hx,hi]
  intro x hx
  filter_upwards [upper ((x - probeLimit a b)/7) (by linarith)] with i hi
  obtain ⟨p,loss,hl,hp,hb⟩ := hi
  linarith only [hx,hb,joint_probe_upper p hp hl]

end
end Goldbach
