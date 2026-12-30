/-
Exponential images of the root sectors and the metric splitting statement.
-/
import PolarHeat.FrameSector
import PolarHeat.SectorProduct
import PolarHeat.IntrinsicSeparation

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

def Restricted.slice (q : Restricted E X Q Λ) (S : Submodule ℝ V) : Set X :=
  {x | ∃ w ∈ q.J.sector S, q.expo w = x}

def Restricted.Split (q : Restricted E X Q Λ) : Prop :=
  Decomposition Q Λ ∧ Nonempty (MetricProduct X
    (fun i : Piece Q Λ => ↥(q.slice i.val)))

end
end PolarHeat.Riemann
