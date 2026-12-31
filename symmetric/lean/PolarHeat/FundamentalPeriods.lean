/-
The fundamental group in the original restricted coordinates, including the flat and coupled cases.
-/
import PolarHeat.PeriodGroup
import PolarHeat.UniversalPeriodLifts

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

include s in
theorem Restricted.fundamental_group :
    ∃ e : (Λ ⧸ (corootSpan Q).comap Λ.subtype) ≃+ Additive (FundamentalGroup X (q.expo 0)),
      ∀ v : Λ, (e (((corootSpan Q).comap Λ.subtype).mkQ v)).toMul =
        FundamentalGroup.fromPath (.mk (q.periodPath v)) := by
  obtain ⟨Y,_,_,p,r,⟨d⟩⟩ := q.coroot_lift s
  exact q.group_of_lifts s d

end
end PolarHeat.Riemann
