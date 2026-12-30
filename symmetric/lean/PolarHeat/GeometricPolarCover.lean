/-
A metric cover matching the lifted flat gives all requirements of the analytic polar covering theorem.
-/
import PolarHeat.LiftedIsometry
import PolarHeat.PolarCover
import PolarHeat.FlatLift

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace LocalCover

open Set Metric
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : Y → X}
    [CompactSpace Y] (c : LocalCover p)

variable [CompactSpace X] {V : Type} [NormedAddCommGroup V]
    {Λ D : Submodule ℤ V} {P : LocalFlats X Λ} {M : LocalFlats Y D}
    {T : Transvection P} {B : Transvection M} {f : V → X} {σ : X → X}
    (d : FlatLift p f σ D)

include c in
theorem polar (hx : T.chart = f) (hy : B.chart = d.axis)
    (hb : M.CompleteChart B.chart) : PolarCover T B p := by
  have hc := c.covering P.joining M.joining
  have he (v) : p (B.chart v) = T.chart v := by rw [hx,hy,d.projects]
  have ha : p B.pole = T.pole := by
    simpa only [M.center _ _ B.mem,P.center _ _ T.mem] using he 0
  refine ⟨hc,he,?_,?_,hb⟩
  · intro y h
    rw [hy]
    exact d.through _ (by rw [h,← hx,P.center _ _ T.mem])
  intro y h
  obtain ⟨g,hg,hs⟩ := d.deck _ _ (ha.trans h.symm)
  exact ⟨⟨g.toEquiv,c.isometry M.joining g (fun a b => by rw [hs,hs])⟩,hg,hs⟩
end LocalCover
end
end PolarHeat.Riemann
