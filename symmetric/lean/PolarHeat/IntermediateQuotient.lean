/-
All discrete period enlargements within the coweights occur.
-/
import PolarHeat.CentralRealization
import PolarHeat.CompactTransversal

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

variable {D : Submodule ℤ V}

open Harmonic.Alcove

include s in
theorem Restricted.intermediate (R : Reflections E X)
    (d : CentralAction Q Λ (q.expo ∘ q.J.axis) R.s) [DiscreteTopology D]
    (lo : Λ ≤ D) (hi : D ≤ coweights Q) :
    ∃ (Y : Type) (_ : MetricSpace Y) (T : Type) (_ : NormedAddCommGroup T)
      (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T) (_ : ChartedSpace T Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)) (p : X → Y),
      Symmetric T Y ∧ LocalCover p ∧ d.Fibers D p ∧
      ∃ r : Restricted T Y Q D, r.J = q.J ∧ r.expo ∘ r.J.axis = p ∘ q.expo ∘ q.J.axis := by
  haveI := s.compact
  obtain ⟨g,-,-,-⟩ := q.presentation s
  obtain ⟨τ,t,w,tr,-⟩ := g.M.transversal g.T lo
  exact q.realize_quotient s R d hi tr

end
end PolarHeat.Riemann
