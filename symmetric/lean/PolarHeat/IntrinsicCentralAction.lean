/-
Central translations and the exact fixed set in any prescribed restricted presentation.
-/
import PolarHeat.PullCentralAction
import PolarHeat.PoleCentralAction
import PolarHeat.RestrictedPresentation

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

include s in
set_option maxHeartbeats 650000 in
theorem Restricted.central_action (R : Reflections E X) :
    Nonempty (CentralAction Q Λ (q.expo ∘ q.J.axis) R.s) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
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
  obtain ⟨_,_,_,hc,_⟩ := q.presentation s
  have ha := (R.central_action h x hf).pull r c hc.central
  have hh : (R.orbit h x).chart F ∘ (e.toLinearIsometry.comp q.J.axis).equivRange =
      q.expo ∘ q.J.axis := by
    funext v
    exact (R.agree h q e he (q.J.axis v)).symm
  rw [← hh]
  exact ⟨ha⟩
end
end PolarHeat.Riemann
