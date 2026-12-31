/-
Read the period index as the number of points over any point in any topological universal cover.
-/
import PolarHeat.FundamentalPeriods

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

include q s in
theorem Restricted.sheets_on_cover
    {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] {p : Y → X}
    (onto : Function.Surjective p) (c : IsCoveringMap p) (x : X) :
    Nonempty ((Λ ⧸ (corootSpan Q).comap Λ.subtype) ≃ {y // p y = x}) := by
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  haveI : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr s.connected
  obtain ⟨a,ha⟩ := onto (q.expo 0)
  obtain ⟨φ,-⟩ := q.fundamental_group s
  let e : FundamentalGroup X (q.expo 0) ≃ (p ⁻¹' {q.expo 0}) :=
    Equiv.ofBijective _ (path_sheets c (z := q.expo 0) ⟨a,ha⟩)
  let g := Equiv.ofBijective _ (c.monodromy_bijective
    (.mk (PathConnectedSpace.somePath (q.expo 0) x)))
  let u := ((φ.toEquiv.trans Additive.toMul).trans e).trans g
  exact ⟨u⟩

end
end PolarHeat.Riemann
