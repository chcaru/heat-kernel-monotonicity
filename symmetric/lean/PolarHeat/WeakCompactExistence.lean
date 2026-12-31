/-
On a compact manifold the Laplacian has a dense test domain, so every continuous functional evolves.
-/
import PolarHeat.DualEvolution
import PolarHeat.ResolventComparison
import Mathlib.Geometry.Manifold.SmoothApprox

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [Nonempty X]

variable (E X)

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [Nonempty X] in
theorem dense_domain : Dense (domain E X : Set C(X,ℝ)) := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨g,hg,-⟩ := f.continuous.exists_contMDiff_approx 𝓘(ℝ,E) 2
    (continuous_const (y:=ε)) (fun _ => he)
  let u : C(X,ℝ) := ⟨g,g.contMDiff.continuous⟩
  refine ⟨u,twice_of_smooth g.contMDiff,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact ((u-f).norm_lt_iff he).mpr fun x => (dist_eq_norm _ _).symm.trans_lt (hg x)

variable {X}

theorem evolve (l : StrongDual ℝ C(X,ℝ)) :
    ∃ A, Evolution (generator E X) l A :=
  Dissipative.evolves (G:=generator E X) ⟨fun {_} hh u => expansive hh u⟩ (dense_domain E X) l

end
end PolarHeat.Riemann.Diffusion
