/-
Existence and the tensor splitting for universal Riemannian covers, with the ordinary projection hypotheses.
-/
import PolarHeat.AllRiemannianCovers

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

open Deck

attribute [local instance] CompactModel.metric MarkedProduct.metric UniversalLeaf.metric
open CompactModel

variable (s : Symmetric E X)
include s

theorem Symmetric.decomposition :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : SimplyConnectedSpace Y)
      (_ : ChartedSpace E Y) (_ : IsManifold 𝓘(ℝ,E) ∞ Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y))
      (_ : IsRiemannianManifold 𝓘(ℝ,E) Y)
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y))
      (p : Y → X), RiemannianCover E E p ∧ PolarHeat.Joined Y ∧ DeRham.Product E Y := by
  obtain ⟨Y,m,j,f,a,b,c,g,p,h,t⟩ := s.smooth_universal
  exact ⟨Y,m,j,f,a,b,c,g,p,h.riemannian,t⟩

end
end PolarHeat.Riemann
