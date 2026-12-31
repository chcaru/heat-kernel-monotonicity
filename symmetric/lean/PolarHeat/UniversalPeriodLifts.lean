/-
The universal cover lifts a given flat in the original coordinates, including arbitrary Euclidean periods.
-/
import PolarHeat.AllCorootLifts
import PolarHeat.CompactProductCover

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

attribute [local instance] CompactModel.metric MarkedProduct.metric UniversalLeaf.metric

include s in
set_option maxHeartbeats 550000 in
theorem Restricted.coroot_lift :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : SimplyConnectedSpace Y) (p : Y → X)
      (r : X → X), Nonempty (FlatLift p (q.expo ∘ q.J.axis) r (corootSpan Q)) := by
  obtain ⟨W,_,_,_,J,_,P,L,a,m,⟨k⟩,_,he⟩ := q.compact_product s
  obtain ⟨t,h⟩ := m.coroot_lift
  have hk : corootSpan P = periodImage a (corootSpan Q) :=
    le_antisymm (k.lower le_rfl) (k.coroot (fun x => (periodImage_mem x).symm) le_rfl)
  rw [hk] at h
  obtain ⟨d⟩ := h
  refine ⟨m.Space,inferInstance,m.simply_connected,m.map,t,⟨d.pull (A:=a) ?_⟩⟩
  intro v
  rw [Function.comp_apply,he,Function.comp_apply,CompactModel.map,Function.comp_apply,m.chart_project]

end
end PolarHeat.Riemann
