/-
Recover a restricted presentation from any signed root match with matching periods, keeping the same exponential.
-/
import PolarHeat.PullJacobiForm
import PolarHeat.ManifoldList

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

open Real PDE Module

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι]

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {κ : Type} [Fintype κ] {P : κ → Factor W} {Q : ι → Factor V}
    {A : V ≃ₗᵢ[ℝ] W} {L : Submodule ℤ V} {Λ : Submodule ℤ W}

def Restricted.reindex (p : Restricted E X P Λ) (r : JacobiFrame.RootMatch Q P A)
    (d : PDE.Simple Q) (n : ∀ i, (Q i).a ≠ 0)
    (e : ∀ v, v ∈ L ↔ A v ∈ Λ) : Restricted E X Q L where
  J := r.pullFrame p.J
  expo := p.expo
  smooth := p.smooth
  initial := p.initial
  rays := p.rays
  simple := d
  nonzero := n
  periods v := (p.periods (A v)).trans (e v).symm
  jacobi v z := (p.jacobi (A v) z).trans (r.pullForm p.J v z).symm

end
end PolarHeat.Riemann
