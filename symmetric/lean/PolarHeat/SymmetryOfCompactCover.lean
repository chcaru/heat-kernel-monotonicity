/-
Every compact universal Riemannian covering is symmetric in its given smooth structure.
-/
import PolarHeat.DeRhamExistence
import PolarHeat.MetricSymmetryTransport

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

variable {Y : Type} [MetricSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

variable [SimplyConnectedSpace Y] {p : Y → X} (h : RiemannianCover E F p)
include h

theorem Symmetric.compact_universal [CompactSpace Y] : Symmetric F Y := by
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  have r : IsolatedSymmetry.Reflects Y := by
    obtain ⟨a,n,l,u,b,c⟩ := h.localCover.smooth_model E (s.all_universal h).1
    have g := CoverCriterion.symmetric s c.tangent h.2.1 h.1
    exact IsolatedSymmetry.criterion.mp g
  exact IsolatedSymmetry.criterion.mpr r

end
end PolarHeat.Riemann
