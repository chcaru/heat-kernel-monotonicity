/-
A compact product intermediate to a marked symmetric manifold, including the projected exponential.
-/
import PolarHeat.MarkedProduct
import PolarHeat.MarkedClassification

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [Fintype ι] [FiniteDimensional ℝ V]

structure CompactModel (X : Type) [MetricSpace X] (Q : ι → Factor V) (Λ : Submodule ℤ V) where
  Y : Type
  metric : MetricSpace Y
  p : Y → X
  axis : V → Y
  up : letI := metric
       Marked Y Q (compactPeriods Q Λ) axis
  down : Marked X Q Λ (p ∘ axis)
  cover : letI := metric
          LocalCover p
  factors : letI := metric
            MarkedProduct Y Q (compactPeriods Q Λ) axis

namespace CompactModel
variable (m : CompactModel X Q Λ)

include m in
theorem central : CentralForm Q Λ := by
  obtain ⟨B,_,_,_,_,_,s,q,_⟩ := m.down
  obtain ⟨_,_,_,h,_⟩ := q.presentation s
  exact h.central

end CompactModel
end
end PolarHeat.Riemann
