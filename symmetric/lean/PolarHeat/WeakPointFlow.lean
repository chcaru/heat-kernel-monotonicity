/-
Construct an evolution from each point without any initial dependence assumption on the choice of weak trajectory.
-/
import PolarHeat.WeakHeatDuality

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]
open Geometry Metric

structure PointFlow (E X : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] where
  S : X → ℝ → StrongDual ℝ C(X,ℝ)
  good : ∀ x, Evolution (generator E X) (ContinuousMap.evalCLM ℝ x) (S x)

variable (E X)
theorem points [Nonempty X] : Nonempty (PointFlow E X) := by
  choose S h using fun x : X => evolve E (ContinuousMap.evalCLM ℝ (M:=ℝ) x)
  exact ⟨S,h⟩

namespace PointFlow
variable {E X} (P : PointFlow E X)

def read (f : C(X,ℝ)) (t : ℝ) (x : X) := P.S x t f

lemma contract (x : X) (t : ℝ) : ‖P.S x t‖ ≤ 1 :=
  ((P.good x).bound t).trans (positive_eval x)

lemma unit (x : X) (t : ℝ) (ht : 0 ≤ t) : P.S x t 1 = 1 := by
  rcases ht.eq_or_lt with rfl|h
  · rw [(P.good x).initial]
    rfl
  exact (P.good x).conserve h

lemma at_zero (x : X) (f : C(X,ℝ)) : P.read f 0 x = f x := by
  rw [read,(P.good x).initial]
  rfl
end PointFlow

end
end PolarHeat.Riemann.Diffusion
