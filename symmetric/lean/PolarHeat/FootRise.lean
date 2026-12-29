/-
First nonconstant edge term. An aggregate over the full tied level is necessary.
-/
import PolarHeat.Foot

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {G : ℝ → V → ℝ} {x v w z ξ : V}
    {X : Type*} [MetricSpace X] {K : ℝ → X → X → ℝ} {M : LocalFlats X L}


def Early (G : ℝ → V → ℝ) (x v : V) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ (G t) x v ≠ 0

def Leading (G : ℝ → V → ℝ) (x v : V) : Prop :=
  ∃ (a : ℝ → ℝ) (d : ℝ → ℝ), (∀ᶠ t in atTop, 0 < a t) ∧
    ContinuousAt d 0 ∧ d 0 ≠ 0 ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      Tendsto (fun t => a t * fderiv ℝ (G t) (x+s • v) v) atTop (𝓝 (d s))

lemma Early.of_limit {a : ℝ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (he : Tendsto (fun t => a t * fderiv ℝ (G t) x v) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Early G x v := (he.eventually_ne hb).mono fun _ h => right_ne_zero_of_mul h

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

lemma RegularKernel.normals (hk : RegularKernel L G) (hn : ¬ NormalRise L G) (x : V) :
    ∀ᶠ t in atTop, ∀ z, Nearest L x z → fderiv ℝ (G t) x (x-z) ≤ 0 := by
  have hf : {z | Nearest L x z}.Finite := by
    refine (finite_period_ball L x ‖x‖).subset fun z hz => ⟨?_,hz.1⟩
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
    simpa using hz.2 0 L.zero_mem
  exact (eventually_all_finite hf).mpr fun z hz => (hk.eventual x (x-z)).resolve_right
    (fun e => hn ⟨x,z,hz,e⟩)

lemma Foot.rise (h : Foot L x v) (hk : RegularKernel L G) (he : Leading G x v) :
    NormalRise L G := by
  obtain ⟨a,d,ha,hd,hn,hl⟩ := he
  by_contra hf
  apply hn
  refine foot_zero hd ?_
  filter_upwards [h,hl] with s hs ht
  apply le_of_tendsto (ht.const_mul s)
  filter_upwards [ha,hk.normals hf (x+s • v)] with t ht' he
  rw [mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos ht'.le (hs _ he)

lemma Foot.reject (h : Foot L x v) (hk : RegularKernel L G)
    (he : Early G x v) (hl : Leading G x v) : Rejection L G :=
  ⟨h.finite hk he,h.rise hk hl⟩
end
end PolarHeat
