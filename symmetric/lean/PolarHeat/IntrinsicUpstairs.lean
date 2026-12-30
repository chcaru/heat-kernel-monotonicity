/-
Construct the complete upstairs heat and geometric data in the restricted coordinates of the original space.
-/
import PolarHeat.RestrictedPeriodCover
import PolarHeat.UpstairsCoordinates
import PolarHeat.GeometricPolarCover
import PolarHeat.RestrictedPresentation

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

variable {D : Submodule ℤ V}

include s in
set_option maxHeartbeats 650000 in
theorem Restricted.upstairs {τ : Type} [Finite τ] {w : τ → V}
    {g : MetricRoots X Q Λ} (he : g.T.chart = q.expo ∘ q.J.axis)
    (lo : corootSpan Q ≤ D) (tr : Transversal Λ D w) :
    Upstairs g.T Q D := by
  obtain ⟨Y,_,_,_,p,sy,c,R,⟨d⟩⟩ := q.period_cover s lo tr
  haveI := s.compact
  haveI := sy.compact
  obtain ⟨r,hr⟩ := q.lift_presentation c d
  obtain ⟨b,-,hb,-,-,ht⟩ := r.presentation sy
  have hc := c.metric.polar d he (hb.trans hr) b.complete
  letI := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  obtain ⟨μ,K,k⟩ := sy.kernel.1
  exact (ht k).upstairs hc
end
end PolarHeat.Riemann
