/-
A compact simply connected Riemannian cover of a compact symmetric manifold inherits global symmetry.
-/
import PolarHeat.ClassicalRiemannianCover
import PolarHeat.LiftGlobalSymmetry

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace CoverCriterion

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [IsManifold 𝓘(ℝ,E) ∞ Y] [IsRiemannianManifold 𝓘(ℝ,E) Y]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [SimplyConnectedSpace Y] [CompactSpace Y] {p : Y → X}

theorem symmetric (s : Symmetric E X) (a : TangentIsometry E p)
    (h : IsCoveringMap p) (ho : Function.Surjective p) : Symmetric E Y := by
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  letI := s.compact
  letI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  have c := covering a h ho
  obtain ⟨A⟩ := s.reflections
  let y := Classical.arbitrary Y
  let f : C(Y,X) := ⟨A.s (p y) ∘ p,(A.s (p y)).continuous.comp h.continuous⟩
  obtain ⟨g,⟨hg,he⟩,_⟩ := h.existsUnique_continuousMap_lifts f y y (A.point _).1.symm
  obtain ⟨G,hG,eq⟩ := H.exists_contMDiff
  exact ⟨inferInstance,inferInstance,inferInstance,H,⟨G,hG.continuous,eq⟩,inferInstance,
    c.global s A g.continuous hg (fun z => congrFun he z)⟩

end CoverCriterion

end
end PolarHeat.Riemann
