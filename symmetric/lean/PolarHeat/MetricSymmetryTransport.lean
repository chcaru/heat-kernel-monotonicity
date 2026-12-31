/-
Transport of the domain across a distance isometry into any smooth Riemannian realization.
-/
import PolarHeat.IsolatedSymmetricSpaces

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {Y : Type} [MetricSpace Y]

theorem transfer (e : X ≃ᵢ Y) (r : Reflects Y) : Reflects X := by
  intro x
  obtain ⟨f,hf,h,g⟩ := r (e x)
  refine ⟨(e.trans f).trans e.symm,by simp [hf],?_,?_⟩
  · intro y
    simp [h (e y)]
  filter_upwards [e.continuous.continuousAt.eventually g] with y hy he
  apply e.injective
  exact hy (by simpa using congrArg e he)

theorem realization {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    (e : X ≃ᵢ Y) (s : Symmetric F Y) : Symmetric E X := by
  letI := s.compact
  letI := s.connected
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  letI := e.symm.toHomeomorph.compactSpace
  letI : ConnectedSpace X := e.toHomeomorph.connectedSpace_iff.mpr s.connected
  exact criterion.mpr (transfer e (criterion.mp s))

end IsolatedSymmetry

end
end PolarHeat.Riemann
