/-
The constant-speed geodesic realizing the distance between two arbitrary points.
-/
import PolarHeat.SmoothMetricRay
import PolarHeat.OrbitRays

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem line (s : Symmetric E X) (x y : X) :
    ∃ c : ℝ → X, c 0 = x ∧ c 1 = y ∧ ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c ∧
      Geodesic (dist x y) c := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨v,he,hn⟩ := R.shortest h x y
  have hg := R.geodesic h x v
  rw [hn] at hg
  exact ⟨_,by simp [R.Exp_zero],by simpa using he,s.smooth_ray hg,hg⟩

end ProductMetric

end
end PolarHeat.Riemann
