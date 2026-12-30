/-
Transport a specified rising representative to its prescribed complete geodesic.
-/
import PolarHeat.RestrictedSegments
import PolarHeat.IntrinsicCyclic
import PolarHeat.MetricRise
import PolarHeat.FlatKernelFacts

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

include q
open Harmonic
variable {τ : Type} {D : Spectrum V τ} {x z : V}

theorem Restricted.rising_ray (d : Law Λ Q D)
    (hp : ∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis v)) = D.profile t v)
    (hz : Nearest Λ x z) (hr : ∀ᶠ t in atTop, 0 < fderiv ℝ (D.profile t) x (x-z)) :
    let γ := fun u : ℝ => q.expo (q.J.axis (u • (x-z)))
    Geodesic ‖x-z‖ γ ∧ Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
      ∀ᶠ t in atTop, ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u => K t (γ 0) (γ u)) d 1 := by
  intro γ
  have he : Geodesic ‖x-z‖ γ := by
    simpa only [γ,map_smul,LinearIsometry.norm_map] using q.rays (q.J.axis (x-z))
  have hm := (q.minimizes s (x-z)).mpr hz.translate
  refine ⟨he,hm,?_,?_⟩
  · rw [he.speed hm,norm_pos_iff]
    obtain ⟨t,ht⟩ := hr.exists
    intro e
    rw [e,map_zero] at ht
    exact (lt_irrefl _ ht)
  filter_upwards [hr,eventually_gt_atTop (0:ℝ)] with t ht hu
  have ha : ContDiff ℝ 2 (D.profile t) := by
    rw [← funext (hp t hu)]
    exact (q.flat_facts s k t hu).1
  have hd := (d.periodic _ hu).endpoint (ha.differentiable (by decide) x) hz.1
  refine ⟨_,ht,hd.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)⟩
  simp only [γ,zero_smul,map_zero,hp t hu]
end
end PolarHeat.Riemann
