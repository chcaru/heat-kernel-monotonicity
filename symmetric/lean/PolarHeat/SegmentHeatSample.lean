/-
Short-time size and sign of a first derivative inside a minimizing geodesic.
-/
import PolarHeat.CompactLogGradient
import PolarHeat.SegmentEnergySample
import PolarHeat.HeatSeparation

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

open Real
variable {o x y : X} {c : ℝ → X} {a b : ℝ}

def sample (K : ℝ → X → X → ℝ) (c : ℝ → X) (a t : ℝ) :=
  deriv (fun u => K t (c 0) (c u)) a

theorem Symmetric.sample_limit (hc : Segment c) (h : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun t => 2*t * (sample K c a t / K t (c 0) (c a))) (𝓝[>] (0:ℝ))
      (𝓝 (-(a * dist (c 0) (c 1)^2))) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  have hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun u => c (u+a)) 0 :=
    (h.comp (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const))).mdifferentiable
      (by simp) 0
  apply (k.logarithmic_limit hd (interior_energy hc ha)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hm := k.velocity_apply hd ht (c 0)
  rw [(hm.log (k.positive ht _ _).ne').deriv,← hm.deriv,
    deriv_comp_add_const (fun u => K t (c 0) (c u)),zero_add]
  rfl
end
end PolarHeat.Riemann
