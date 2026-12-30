/-
Construct the covering in any intrinsically given restricted-root coordinates.
-/
import PolarHeat.PullFlatLift
import PolarHeat.MatrixPeriodCover
import PolarHeat.CanonicalRoots
import PolarHeat.IntrinsicExponential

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
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable {D : Submodule ℤ V}

include s in
set_option maxHeartbeats 720000 in
/-- Any finite-index intermediate lattice can be realized upstairs in
the given restricted coordinates on the original manifold. -/
theorem Restricted.period_cover {τ : Type} [Finite τ] {w : τ → V}
    (lo : corootSpan Q ≤ D) (tr : Transversal Λ D w) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace E Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)) (p : Y → X),
      Symmetric E Y ∧ SmoothCover E p ∧
        ∃ R : Reflections E X, Nonempty (FlatLift p (q.expo ∘ q.J.axis) (R.s (q.expo 0)) D) := by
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
  have c := R.periods_agree h q e he
  obtain ⟨Y,_,_,_,p,sy,cp,⟨d⟩⟩ := R.lattice_cover h x hf s (r.lower lo) (tr.map c)
  exact ⟨Y,inferInstance,inferInstance,inferInstance,p,sy,cp,R,⟨d.pull
    (fun v => R.agree h q e he (q.J.axis v))⟩⟩
end
end PolarHeat.Riemann
