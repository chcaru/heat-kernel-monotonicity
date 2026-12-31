/-
Equivalent compact symmetric domain stated without a differential, smooth isometry or extra continuity hypothesis.
-/
import PolarHeat.IsolatedInvolution
import PolarHeat.SymmetricManifold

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

def Reflects (X : Type) [MetricSpace X] :=
  ∀ x : X, ∃ e : X ≃ᵢ X, e x = x ∧ Function.Involutive e ∧
    ∀ᶠ y in 𝓝 x, e y = y → y = x

theorem criterion [CompactSpace X] [ConnectedSpace X] : Symmetric E X ↔ Reflects X := by
  constructor
  · intro s x
    obtain ⟨e,h⟩ := s.symmetries x
    exact ⟨e,point.mp h⟩
  intro h
  obtain ⟨G,hG,eq⟩ := H.exists_contMDiff
  refine ⟨inferInstance,inferInstance,inferInstance,H,⟨G,hG.continuous,eq⟩,inferInstance,?_⟩
  intro x
  obtain ⟨e,he⟩ := h x
  exact ⟨e,point.mpr he⟩

end IsolatedSymmetry

end
end PolarHeat.Riemann
