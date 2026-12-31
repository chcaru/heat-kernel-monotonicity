/-
An arbitrary smooth Riemannian realization of the oriented three-plane metric has global point symmetries, obtained from its frame distances.
-/
import PolarHeat.GrassmannAllScales
import PolarHeat.MetricSymmetryTransport

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [ConnectedSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]

open ThreePlane IsolatedSymmetry Real
open scoped Matrix.Norms.Frobenius
attribute [local instance] RotationGroup.euclidean

theorem framed_symmetric {m : ℕ} (hm : 0 < m) {r : ℝ} {P : Ordered m → X}
    (a : Framed r P) : Symmetric E X := by
  obtain ⟨Y,d,c,g,Q,s,_,_,b,_⟩ := ThreePlane.Flat.any_scale hm a.positive
  obtain ⟨e,_⟩ := a.equivalent b
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  letI := s.connected
  exact criterion.mpr (IsolatedSymmetry.transfer e (criterion.mp s))

end
end PolarHeat.Riemann
