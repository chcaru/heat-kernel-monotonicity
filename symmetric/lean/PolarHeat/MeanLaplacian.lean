/-
The counting average intertwines the two Laplace operators pointwise.
-/
import PolarHeat.LaplaceGermSum
import PolarHeat.LocalSheets
import PolarHeat.InverseLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {x : X} {a : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Metric
namespace Fibre

variable {y : Y} {b : F} {p : X → Y} {q : Y → X}

variable [CompactSpace X] (c : LocalCover p)

theorem mean_laplace {f : X → ℝ} (hf : Twice E f) (y : Y) :
    Jet F y (mean c f) (mean c (laplacian E f) y) := by
  letI := count c y
  obtain ⟨q,hq,hi,he⟩ := local_sheets c y
  rw [he.self_of_nhds (laplacian E f)]
  refine Jet.germ (Jet.scale (Jet.sum (u := fun i => f ∘ q i) Finset.univ
    (fun i => laplace E F c (hq i) (hi i) hf)) _) ?_
  filter_upwards [he] with z hz using hz f

end Fibre
end
end PolarHeat.Riemann
