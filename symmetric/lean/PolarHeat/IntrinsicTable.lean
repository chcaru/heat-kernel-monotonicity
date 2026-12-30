/-
Table factors satisfy strict monotonicity and yield the metric presentations in the original theorem.
-/
import PolarHeat.RestrictedOrder

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

/-- Strict decrease on every table factor. The choice of smooth model
and the identification of its tangent spaces are local to the witness. -/
theorem TableFactor.order (h : TableFactor X) : Dichotomy X True := by
  obtain ⟨_,F,h₁,h₂,h₃,h₄,h₅,s,t⟩ := h
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,K,k⟩ := s.kernel.1
  exact ⟨K,s.canonical k,fun _ => s.table k t,fun h => (h trivial).elim⟩

theorem TableFactor.cartan (h : TableFactor X) : CartanPiece X := by
  obtain ⟨_,F,h₁,h₂,h₃,h₄,h₅,s,V,n,g,f,α,t,Q,L,q,c,hc⟩ := h
  obtain ⟨m,_,_,u,_⟩ := q.presentation s
  exact ⟨V,n,g,f,α,t,Q,L,m,c,u.central,hc⟩

theorem Listed.space (h : Listed X) : SpaceList X := by
  obtain ⟨ι,t,Y,m,p,a⟩ := h
  exact p.listed fun i => (a i).imp_right (fun h => h.imp_right TableFactor.cartan)
end
end PolarHeat.Riemann
