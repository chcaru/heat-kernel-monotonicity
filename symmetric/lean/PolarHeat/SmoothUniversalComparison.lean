/-
A prescribed lift in any smooth universal cover can be used as origin in the product.
-/
import PolarHeat.IntrinsicDeRham
import PolarHeat.SmoothPointedUniversal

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

namespace CompactModel
variable (m : CompactModel X Q Λ)

variable {Y : Type} [MetricSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]

variable [SimplyConnectedSpace Y] {p : Y → X}

omit [FiniteDimensional ℝ E] in
include F in
theorem matches_origin (s : Symmetric E X) (c : LocalCover p) (o : Y)
    (h : m.map (m.chart 0) = p o) :
    ∃ e : Y ≃ᵢ m.Space, e o = m.chart 0 ∧ ∀ y, m.map (e y) = p y := by
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  letI := m.simply_connected
  have g := m.covering
  obtain ⟨a,_,_⟩ := g.localCover.smooth_model E g.upstairs
  letI : LocallyPathConnectedSpace m.Space := ChartedSpace.locallyPathConnectedSpace E _
  exact c.smooth_at F g.localCover g.upstairs o _ h

end CompactModel

end
end PolarHeat.Riemann
