/-
Geometric and analytic polar data from the standard symmetric manifold hypotheses.
-/
import PolarHeat.PolarCoordinates
import PolarHeat.ClassicalPolar

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

/-- Intrinsic polar coordinates with an unconditional derivation of the
radial equation and pole estimates, for any pole and every classical kernel. -/
theorem Symmetric.polar (s : Symmetric E X) (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (Q : J → Factor W) (Λ : Submodule ℤ W) (g : MetricRoots X Q Λ),
      g.T.pole = x ∧ Coordinates E g ∧ PolarAnalysis g ∧
        ∀ [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ},
          HeatKernel E μ K → PolarData Λ Q (onFlat g.T K) := by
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
  refine ⟨F,inferInstance,inferInstance,inferInstance,M.Root F,inferInstance,M.roots hf,
    M.periods hf,A.metricRoots h x hf,rfl,⟨A.central h x hf,D.smooth,D.initial,
    D.rays,D.periods,D.jacobi⟩,?_,?_⟩
  · letI := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    obtain ⟨μ,K,k⟩ := s.kernel.1
    exact ⟨inferInstance,inferInstance,μ,k.volume.1,K,s.resolved k,A.polar_data h x hf s k⟩
  exact fun k => A.polar_data h x hf s k

end
end PolarHeat.Riemann
