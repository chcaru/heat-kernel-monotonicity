/-
Identify an individually specified Dirac solution on any prescribed flat, including its values on every singular stratum.
-/
import PolarHeat.IntrinsicAxisMap
import PolarHeat.LeviPointSources
import PolarHeat.ExtendDelta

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
    {x : X} {A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x} {P : V → X}
    (s : Symmetric E X)
open Real Geometry Module Levi

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {u : ℝ → X → ℝ}
    {D : Connection E X} (hc : IsLevi D) (v : ProbabilityVolume E μ) (g : PointHeat D μ x u)
    (q : CurvatureData E x A Q Λ) (j : ∀ v, Endpoint E x (A v) (P v))

include s hc v g q j

omit [FiniteDimensional ℝ V] in
theorem Symmetric.axes_source :
    ∃ (p : Restricted E X Q Λ) (K : ℝ → X → X → ℝ), HeatKernel E μ K ∧
      p.expo 0 = x ∧ (fun t => K t x) = u ∧
      (fun t y => K t (p.expo 0) (p.expo (p.J.axis y))) = fun t y => u t (P y) := by
  obtain ⟨K,k,rfl⟩ := (hc.point_heat.mp g).extend s v
  obtain ⟨p,hp,he⟩ := s.fit_axes q j
  exact ⟨p,K,k,hp,rfl,funext fun t => funext fun y => by rw [hp,← he]⟩

end
end PolarHeat.Riemann
