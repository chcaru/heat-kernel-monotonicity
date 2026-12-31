/-
Every complete metric geodesic agrees globally with its tangent exponential.
-/
import PolarHeat.UniqueVelocity
import PolarHeat.GeodesicDetermination
import PolarHeat.ClassicalGeodesic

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

omit k [MeasurableSpace X] [BorelSpace X] in
theorem Symmetric.smooth_ray (h : Geodesic a c) : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,g⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨v,hv⟩ := R.tangent_germ g (c 0) h rfl
  have he := h.determined (R.geodesic g (c 0) v) R.metric (by simp [R.Exp_zero]) hv
  rw [he]
  exact (R.Exp_smooth g (c 0)).comp (contMDiff_iff_contDiff.mpr
    (contDiff_id.smul contDiff_const))
end
end PolarHeat.Riemann
