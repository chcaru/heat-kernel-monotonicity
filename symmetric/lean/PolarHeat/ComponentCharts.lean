/-
Local agreement of chart coordinates and metric matrices for an open part of a manifold.
-/
import PolarHeat.SmoothCover
import PolarHeat.CompactPointTests
import PolarHeat.UnconnectedVolume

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

structure Part (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] [ChartedSpace E Y]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)] (p : Y → X) : Prop where
  embedding : Topology.IsOpenEmbedding p
  forward : ∀ y, (chartAt E y : Y → E) = chartAt E (p y) ∘ p
  backward : ∀ y, ∀ z ∈ (chartAt E y).target, p ((chartAt E y).symm z) = (chartAt E (p y)).symm z
  target : ∀ y, (chartAt E y).target ⊆ (chartAt E (p y)).target
  form : ∀ y, ∀ z ∈ (chartAt E y).target, chartForm y z = chartForm (p y) z
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p
  inverse : ∀ y, ∃ q : X → Y, q (p y) = y ∧ ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ q (p y) ∧
    (p ∘ q) =ᶠ[𝓝 (p y)] id

end Components
end
end PolarHeat.Riemann
