/-
Every intrinsic restricted root system spans if the space receives an open map from a compact simply connected source.
-/
import PolarHeat.OpenFlatFactor
import PolarHeat.MatchedProjection
import PolarHeat.UniversalCoroot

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

include q s

theorem Restricted.separated_full {Γ : Submodule ℤ V} (heq : Λ = compactPeriods Q Γ)
    (hc : CompactSource X) : curved Q = ⊤ := by
  subst Λ
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨e,he⟩ := q.initial
  let x := q.expo 0
  let M := R.pair h x
  let F := (e.toLinearIsometry.comp q.J.axis).range
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  have hf : M.Flat F := R.intrinsic_flat h q e he
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  obtain ⟨r⟩ := R.roots_agree h q e he
  let c := R.periods_agree h q e he
  exact r.symm.curved_map ((R.orbit h x).full_of_source hf (r.independent c) hc)

theorem Restricted.full_of_source (hc : CompactSource X) : curved Q = ⊤ := by
  obtain ⟨g,-,-,h,-⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨τ,_,w,tr,-⟩ := sheets h.central
  obtain ⟨Y,_,_,_,p,sy,c,_,⟨d⟩⟩ := q.period_cover s le_sup_left tr
  obtain ⟨r,_⟩ := q.lift_presentation c d
  exact r.separated_full sy rfl (hc.up c.metric.2.1 c.metric.1)

end
end PolarHeat.Riemann
