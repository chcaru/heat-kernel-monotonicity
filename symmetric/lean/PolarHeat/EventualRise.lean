/-
The fixed-segment conclusion from a finite family of pointwise radial constraints.
-/
import PolarHeat.ContactTest
import PolarHeat.TimeQuantifiers
import PolarHeat.MetricTransfer

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {G : ℝ → V → ℝ} {x v w z ξ : V}
    {X : Type*} [MetricSpace X] {K : ℝ → X → X → ℝ} {M : LocalFlats X L}


/-- The continuation is defined on both sides of the endpoint.
Only the portion from 0 to 1 is required to minimize. -/
def LastingRise (K : ℝ → X → X → ℝ) : Prop :=
  ∃ γ : ℝ → X, Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧ ∀ᶠ t in atTop,
    ∃ b : ℝ, 0 < b ∧ HasDerivAt (fun s => K t (γ 0) (γ s)) b 1

structure Failure (K : ℝ → X → X → ℝ) : Prop where
  finite : (timesOf K).Finite
  rise : LastingRise K

def NormalRise (L : Submodule ℤ V) (G : ℝ → V → ℝ) : Prop :=
  ∃ x z, Nearest L x z ∧ ∀ᶠ t in atTop, 0 < fderiv ℝ (G t) x (x-z)

def PointTest (L : Submodule ℤ V) (x v : V) : Prop :=
  ∀ F : StrongDual ℝ V, (∀ z, Nearest L x z → F (x-z) ≤ 0) → F v = 0

lemma RegularKernel.eventual (h : RegularKernel L G) (x v : V) :
    (∀ᶠ t in atTop, fderiv ℝ (G t) x v ≤ 0) ∨ ∀ᶠ t in atTop, 0 < fderiv ℝ (G t) x v := by
  obtain ⟨ι,D,hD⟩ := h.expansion x v
  rcases D.sign with hz|hn|hp
  · left
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [hD _ ht,hz _ ht]
  · left
    filter_upwards [eventually_gt_atTop (0:ℝ),hn] with t ht h'
    rw [hD _ ht]
    exact h'.le
  right
  filter_upwards [eventually_gt_atTop (0:ℝ),hp] with t ht h'
  rwa [hD _ ht]

lemma PointTest.consequence [FiniteDimensional ℝ V] [DiscreteTopology L]
    (h : PointTest L x v) (hk : RegularKernel L G)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ (G t) x v ≠ 0) :
    (good L G).Finite ∧ NormalRise L G := by
  have hm (t) (ht : 0 < t) (hr : Radial L (G t)) : fderiv ℝ (G t) x v = 0 :=
    h _ fun _ hz => hr.normal (hk.periodic _ ht)
      ((hk.smooth _ ht).differentiable one_ne_zero _).hasFDerivAt hz
  refine ⟨hk.test (fun t ht => hm t ht.1 ht.2) hl,?_⟩
  by_contra hn
  have hf : {z | Nearest L x z}.Finite := by
    refine (finite_period_ball L x ‖x‖).subset fun z hz => ⟨?_,hz.1⟩
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
    simpa using hz.2 0 L.zero_mem
  have he : ∀ᶠ t in atTop, fderiv ℝ (G t) x v = 0 := by
    have hb : ∀ᶠ t in atTop, ∀ z ∈ {z | Nearest L x z}, fderiv ℝ (G t) x (x-z) ≤ 0 :=
      (eventually_all_finite hf).mpr fun z hz => (hk.eventual x (x-z)).resolve_right
        (fun e => hn ⟨x,z,hz,e⟩)
    exact hb.mono fun t ht => h _ ht
  obtain ⟨ι,D,hD⟩ := hk.expansion x v
  have hz : (D.value ⁻¹' {0} ∩ Set.Ioi (0:ℝ)).Finite := by
    rw [Set.inter_comm]
    exact D.finite_zeros (by
      filter_upwards [hl,self_mem_nhdsWithin] with t ht hp
      rwa [← hD _ hp])
  obtain ⟨b,hb⟩ := hz.bddAbove
  obtain ⟨t,ht,hb',he'⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_gt_atTop b).and he)).exists
  exact hb'.not_ge (hb ⟨(hD t ht).symm.trans he',ht⟩)


lemma Cutting.point (h : Cutting L H z ξ) : PointTest L (cutPoint z ξ) (z-ξ) := by
  intro F he
  have h0 := he _ h.minimizing
  have h1 := he _ h.near_twice
  have h2 := he _ h.near_z
  rw [back_line,map_smul,smul_eq_mul,neg_mul] at h2
  rw [sub_zero,point_line,map_add,map_smul,smul_eq_mul] at h0
  rw [point_line,map_sub,map_add,map_smul,smul_eq_mul,map_smul,smul_eq_mul] at h1
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith :
    ratio z ξ * F (z-ξ) ≤ 0) h.range.1)
    (nonneg_of_mul_nonneg_right (neg_nonpos.mp h2) h.left)

lemma Contact.point (h : Contact L x) (hz : Nearest L x z) : PointTest L x (x-z) := by
  intro F hn
  obtain ⟨s,hs,a,ha,-,hh⟩ := h
  have he : ∑ w ∈ s, a w * F (x-w) = 0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg F hh
  have hv := (hs z).mpr hz
  have e := (sum_eq_zero_iff_of_nonpos (fun w hw =>
    mul_nonpos_of_nonneg_of_nonpos (ha w hw).le (hn w ((hs w).mp hw)))).mp he z hv
  exact (mul_eq_zero.mp e).resolve_left (ha _ hv).ne'
end
end PolarHeat
