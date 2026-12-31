/-
The time primitive is an admissible moving test with a time-independent residual.
-/
import PolarHeat.PrimitiveEquation

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Geometry Metric Real
variable (v : ProbabilityVolume E μ)

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

variable {a b s : ℝ}
include ev v

theorem Evolution.primitive_test (hl : Positive l) (ha : 0 < a) :
    TestCurve (generator E X) (primitive E μ A a) (fun _ => Vary.pack (field E μ A) a) := by
  refine ⟨continuousOn_const,?_⟩
  intro r hr
  obtain ⟨hv,he⟩ := ev.primitive_space v hl ha hr
  refine ⟨⟨_,hv⟩,rfl,(ev.primitive_deriv v hl ha hr).congr_deriv ?_⟩
  ext x
  change _ = laplacian E (primitive E μ A a r) x + Vary.pack (field E μ A) a x
  rw [he,ev.pack_field v hl ha,ev.pack_field v hl (add_pos ha hr)]
  simp

end
end PolarHeat.Riemann.Diffusion
