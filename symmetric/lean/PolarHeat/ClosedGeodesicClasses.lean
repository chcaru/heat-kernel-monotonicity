/-
Identify the actual group of loops based at a prescribed point using any given maximal flat there.
-/
import PolarHeat.AxesAtPole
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

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (s : Symmetric E X) {x : X} {A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x}
    (q : CurvatureData E x A Q Λ)

attribute [local instance] tangentFinite

open Deck

include s q

theorem Symmetric.period_classes :
    ∃ e : (Λ ⧸ (corootSpan Q).comap Λ.subtype) ≃+ Additive (FundamentalGroup X x),
    ∀ v : Λ, ∃ γ : Path x x,
      (∀ t : unitInterval, Endpoint E x ((t : ℝ) • A ↑v) (γ t)) ∧
      (e (((corootSpan Q).comap Λ.subtype).mkQ v)).toMul =
        FundamentalGroup.fromPath (.mk γ) := by
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  obtain ⟨H,_,_,_,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨p,hx,hp⟩ := R.axes_at_pole h x A q
  subst x
  obtain ⟨e,he⟩ := p.fundamental_group s
  refine ⟨e,fun v => ⟨p.periodPath v,fun t => ?_,he v⟩⟩
  rw [← map_smul]
  exact hp _

end
end PolarHeat.Riemann
