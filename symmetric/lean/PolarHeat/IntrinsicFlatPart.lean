/-
The pure flat quotient is a metric direct factor at every pole given infinitely many distinct good times.
-/
import PolarHeat.MarkedFlatPart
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
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Deck
attribute [local instance] MarkedProduct.metric

set_option maxHeartbeats 600000 in
theorem Symmetric.flat_product (x : X) (hi : InfinitelyOften K) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (P : J → Factor W) (L : Submodule ℤ W) (r : Restricted E X P L)
      (b : MarkedProduct X P L (r.expo ∘ r.J.axis)),
      r.expo 0 = x ∧
        (let N := periodsIn L (curved P)ᗮ
         ∃ (_ : DiscreteTopology N) (_ : IsZLattice ℝ N),
           Nonempty (b.factor (MarkedProduct.flatPiece P L) ≃ᵢ Flat N)) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨A⟩ := s.reflections
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  let M := A.pair h x
  obtain ⟨F,-,hf⟩ := M.flat_through 0
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  let D := A.restricted h x hf
  obtain ⟨b₀⟩ := M.marked_product hf (D.sectors s k hi) (A.orbit h x)
  obtain ⟨_,_,_,p,_⟩ := D.presentation s
  exact ⟨F,inferInstance,inferInstance,inferInstance,M.Root F,inferInstance,M.roots hf,
    M.periods hf,D,b₀,A.Exp_zero h x,b₀.euclidean p.central⟩
end
end PolarHeat.Riemann
