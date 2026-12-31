/-
Classical solutions from one unit mass using the abstract Levi-Civita derivative and the orthonormal trace.
-/
import PolarHeat.LeviUniqueness
import PolarHeat.FundamentalSolution

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

open Geometry Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {C : Connection E X}

open MeasureTheory

variable [MeasurableSpace X] {μ : Measure X} {o : X} {u : ℝ → X → ℝ}

structure PointHeat (C : Connection E X) (μ : Measure X) (o : X) (u : ℝ → X → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry u) (Set.Ioi (0:ℝ) ×ˢ Set.univ)
  twice : ∀ t, 0 < t → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (u t)
  equation : ∀ t, 0 < t → ∀ (x : X) {ι : Type} [Fintype ι]
      (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) x)),
      HasDerivAt (fun r => u r x) (∑ j, hessian C (u t) x (a j) (a j)) t
  initial : ∀ f : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f →
    Tendsto (fun t => ∫ x, u t x * f x ∂μ) (𝓝[>] 0) (𝓝 (f o))

attribute [local instance] tangentFinite

theorem IsLevi.point_heat (hc : IsLevi C) : PointHeat C μ o u ↔ DeltaSolution E μ o u := by
  constructor
  · intro h
    refine ⟨h.continuous,fun t ht => twice_of_smooth (h.twice t ht),?_,h.initial⟩
    intro t ht x
    let a := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ,E) x)
    rw [hc.trace_eq (twice_of_smooth (h.twice t ht)) x a]
    exact h.equation t ht x a
  intro h
  refine ⟨h.continuous,fun t ht => (h.twice t ht).smooth,?_,h.initial⟩
  intro t ht x ι _ a
  rw [← hc.trace_eq (h.twice t ht) x a]
  exact h.equation t ht x

end Levi
end
end PolarHeat.Riemann
