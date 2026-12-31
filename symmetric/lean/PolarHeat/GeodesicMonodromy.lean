/-
Transport along a period geodesic acts by ordinary addition on lifted endpoints.
-/
import PolarHeat.PeriodFiber
import PolarHeat.IntrinsicQuotientLattice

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

def Restricted.periodPath (v : Λ) : Path (q.expo 0) (q.expo 0) where
  toFun t := q.expo (q.J.axis ((t : ℝ) • (v : V)))
  continuous_toFun := q.smooth.continuous.comp
    (q.J.axis.continuous.comp (continuous_subtype_val.smul continuous_const))
  source' := by simp
  target' := by simpa using (q.periods v).mpr v.property

include s in
theorem Restricted.period_action {Y : Type} [TopologicalSpace Y] {p : Y → X}
    {r : X → X} (d : FlatLift p (q.expo ∘ q.J.axis) r (corootSpan Q))
    (v w : Λ) (a b : p ⁻¹' {q.expo 0})
    (ha : a.val = d.axis v) (hb : b.val = d.axis ↑(v+w)) :
    d.covering.monodromy (.mk (q.periodPath w)) a = b := by
  let g : Path a.val b.val := {
    toFun t := d.axis ((v : V) + (t : ℝ) • (w : V))
    continuous_toFun := d.continuous.comp
      (continuous_const.add (continuous_subtype_val.smul continuous_const))
    source' := by simp [ha]
    target' := by simp [hb] }
  apply d.covering.monodromy_eq_of_map_eq (.mk g)
  rw [← Path.Homotopic.Quotient.mk_map,← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  change p (d.axis ((v : V) + (t : ℝ) • (w : V))) = q.expo (q.J.axis _)
  rw [d.projects,Function.comp_apply,q.flat_equality s,add_sub_cancel_right]
  exact v.property

end
end PolarHeat.Riemann
