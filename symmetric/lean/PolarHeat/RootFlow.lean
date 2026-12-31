/-
State root rotations intrinsically in the coordinates of any prescribed restricted root presentation.
-/
import PolarHeat.StationaryPointFlow
import PolarHeat.CanonicalRoots
import PolarHeat.MatchedAxes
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

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

open Real
variable (e : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (q.expo 0))
    {σ : X → X ≃ᵢ X} {i : ι} {z : q.J.E} {g : ℝ → X ≃ᵢ X}

structure Restricted.RootFlow (σ : X → X ≃ᵢ X) (i : ι)
    (z : q.J.E) (g : ℝ → X ≃ᵢ X) : Prop where
  group : IsometricFlow E g
  fixes : ∀ t, g t (q.expo 0) = q.expo 0
  stabilizes : ∀ t, ⇑(g t) ∈ connectedIsotropy σ (q.expo 0)
  velocity : ∀ v, RotationField E σ (q.expo 0)
    (fun r : ℝ => q.expo (r • q.J.axis v))
    (e (q.J.axis v)) (e z) (π * ⟪(Q i).a,v⟫) g

include s in
omit [FiniteDimensional ℝ V] in
theorem Restricted.RootFlow.wall (a : q.RootFlow e σ i z g) (v : V)
    (hv : sin (π * ⟪(Q i).a,v⟫) = 0) (t : ℝ) :
    g t (q.expo (q.J.axis v)) = q.expo (q.J.axis v) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,_,_,_,b,h⟩ := s.model
  obtain ⟨T,_,_,_,du⟩ := (a.velocity v).along
  have hm := du 1
  simp only [one_mul,hv,zero_smul] at hm
  simpa only [one_smul] using a.group.fixed h _ hm t
end
end PolarHeat.Riemann
