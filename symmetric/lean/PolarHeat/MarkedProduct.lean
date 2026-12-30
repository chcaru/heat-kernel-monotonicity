/-
Keep the maximal-flat maps when identifying the factors of an intrinsic product.
-/
import PolarHeat.IntrinsicProduct
import PolarHeat.SumProjections

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [Fintype ι] [FiniteDimensional ℝ V]

def Marked (X : Type) [MetricSpace X] (Q : ι → Factor V) (Λ : Submodule ℤ V)
    (a : V → X) : Prop :=
  ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℝ B)
    (_ : FiniteDimensional ℝ B) (_ : ChartedSpace B X)
    (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,B) x)),
    Symmetric B X ∧ ∃ q : Restricted B X Q Λ, a = q.expo ∘ q.J.axis

structure MarkedProduct (X : Type) [MetricSpace X] (Q : ι → Factor V) (Λ : Submodule ℤ V)
    (a : V → X) where
  split : Decomposition Q Λ
  factor : Piece Q Λ → Type
  metric : ∀ i, MetricSpace (factor i)
  flat : ∀ i : Piece Q Λ, i.val → factor i
  space : letI := metric
          ∀ i, Marked (factor i) (rootsIn Q i.val) (periodsIn Λ i.val) (flat i)
  product : letI := metric
            MetricProduct X factor
  coordinates : ∀ x i, product.e (a x) i = flat i (i.val.orthogonalProjectionOnto x)
end
end PolarHeat.Riemann
