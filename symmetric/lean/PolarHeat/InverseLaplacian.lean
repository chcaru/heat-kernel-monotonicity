/-
The pointwise Laplace operator commutes with every local sheet germ.
-/
import PolarHeat.InverseMetric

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

variable (E F) (c : LocalCover p) (hq : ContinuousAt q y) (hi : p ∘ q =ᶠ[𝓝 y] id)
include c hq hi

set_option maxHeartbeats 650000 in
theorem laplace {f : X → ℝ} (hf : Twice E f) :
    ContDiffAt ℝ 2 (inChart F (f ∘ q) y) (chartAt F y y) ∧
    laplacian F (f ∘ q) y = laplacian E f (q y) := by
  have hb := frame_resolves E (q y)
  have hr := hf (q y)
  rw [← center E F q y] at hb hr
  have hm := sheet_metric E F c hq hi
  have he : inChart F (f ∘ q) y =ᶠ[𝓝 (chartAt F y y)] inChart E f (q y) ∘ mapIn E F q y :=
    (sheet_lift E F hq).symm.fun_comp f
  refine ⟨(hr.comp _ hm.smooth).congr_of_eventuallyEq he,?_⟩
  have ht := hm.trace (frame_resolves F y) hb hr
  rw [center] at ht
  rw [trace_at,trace_at,←ht]
  have he' := he.fderiv (𝕜 := ℝ)
  simp only [hess,he'.fderiv_eq,he.fderiv_eq]

end Fibre
end
end PolarHeat.Riemann
