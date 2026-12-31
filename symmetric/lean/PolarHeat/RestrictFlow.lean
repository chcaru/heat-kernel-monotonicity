/-
Restrict any classical solution, with no boundary along a clopen component.
-/
import PolarHeat.PartReduction

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

theorem restrict {u : ℝ → X → ℝ} (hu : Solution E u) :
    Solution E (fun t y => u t (p y)) where
  continuous := by
    have hc : Continuous (fun z : ℝ × Y => (z.1,p z.2)) :=
      continuous_fst.prodMk (h.embedding.continuous.comp continuous_snd)
    exact hu.continuous.comp hc.continuousOn (fun z hz => ⟨hz.1,Set.mem_univ _⟩)
  twice t ht y := (h.twice_at (u t) y).mpr (hu.twice t ht _)
  equation t ht y := by
    rw [show (fun y => u t (p y)) = u t ∘ p from rfl,h.laplace]
    exact hu.equation t ht _

end Part

end Components
end
end PolarHeat.Riemann
