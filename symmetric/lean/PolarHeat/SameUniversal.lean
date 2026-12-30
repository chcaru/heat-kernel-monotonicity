/-
A compact nonsplit universal cover transfers those properties to the intrinsic coroot presentation.
-/
import PolarHeat.UniversalSource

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
    [CompactSpace Y] [SimplyConnectedSpace Y] [Nontrivial Y] (c : LocalCover p)
include q s c

theorem Restricted.same_universal (hy : PolarHeat.Joined Y) (hn : ¬ Splits Y) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : ChartedSpace E Z)
      (_ : RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,E) z)),
      Symmetric E Z ∧ Nontrivial Z ∧ ¬ Splits Z ∧
      Nonempty (Restricted E Z Q (corootSpan Q)) := by
  obtain ⟨Z,_,_,_,r,sz,k,sc,hq⟩ := q.universal s (q.full_of_source s (c.source E))
  haveI := sz.compact
  haveI := sz.distance
  letI := Pullback.charts E c.2.1.isLocalHomeomorph
  haveI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  haveI : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace E Z
  obtain ⟨f⟩ := c.unique k.metric hy (segments E)
  exact ⟨Z,inferInstance,inferInstance,inferInstance,sz,f.injective.nontrivial,
    fun hs => hn (hs.pull f),hq⟩

end
end PolarHeat.Riemann
