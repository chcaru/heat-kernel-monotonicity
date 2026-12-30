/-
Supply the compact open source from the given cover and pull metric product splittings through isometries.
-/
import PolarHeat.UniversalIsometry
import PolarHeat.NoFlatDirections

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

open Deck

variable {Y : Type} [MetricSpace Y] {p : Y → X}

omit [FiniteDimensional ℝ E] in
theorem Splits.pull (e : Y ≃ᵢ X) (h : Splits X) : Splits Y := by
  obtain ⟨A,B,ma,mb,ha,hb,f,hf⟩ := h
  exact ⟨A,B,ma,mb,ha,hb,e.toEquiv.trans f,fun u v =>
    (congrArg (· ^ 2) (e.dist_eq u v).symm).trans (hf _ _)⟩

variable [CompactSpace Y] [SimplyConnectedSpace Y] (c : LocalCover p)

include c in
theorem LocalCover.source (B : Type) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [ChartedSpace B X] : CompactSource X := by
  letI := Pullback.charts B c.2.1.isLocalHomeomorph
  haveI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace B Y
  exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,p,
    c.2.1.continuous,c.2.1.isLocalHomeomorph.isOpenMap⟩

end
end PolarHeat.Riemann
