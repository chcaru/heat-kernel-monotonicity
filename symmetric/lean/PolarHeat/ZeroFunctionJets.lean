/-
Second derivatives and the Laplacian of a zero continuation are local on a compact open part.
-/
import PolarHeat.ComponentSource
import PolarHeat.WindowEquation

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

variable [CompactSpace Y]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : Y => TangentSpace 𝓘(ℝ,E) x)] in
theorem twice_zero {f : Y → ℝ} (hf : Twice E f) : Twice E (Function.extend p f 0) := by
  intro x
  by_cases hx : x ∈ Set.range p
  · obtain ⟨y,rfl⟩ := hx
    apply (h.twice_at (Function.extend p f 0) y).mp
    rw [show Function.extend p f 0 ∘ p = f from funext <| h.within f]
    exact hf y
  have he : Function.extend p f 0 =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [h.away x hx] with z hz using Function.extend_apply' (f:=p) f (0 : X → ℝ) z hz
  have hc := (chartAt E x).symm.continuousAt ((chartAt E x).map_source (mem_chart_source _ _))
  rw [← (chartAt E x).left_inv (mem_chart_source _ _)] at he
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (hc.eventually he)

theorem laplace_zero (f : Y → ℝ) (x : X) :
    laplacian E (Function.extend p f 0) x = Function.extend p (laplacian E f) 0 x := by
  by_cases hx : x ∈ Set.range p
  · obtain ⟨y,rfl⟩ := hx
    rw [← h.laplace,h.within,show Function.extend p f 0 ∘ p = f from funext <| h.within f]
  have he : Function.extend p f 0 =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [h.away x hx] with z hz using Function.extend_apply' (f:=p) f (0 : X → ℝ) z hz
  rw [laplacian_congr he,laplacian_const,Function.extend_apply' _ _ _ hx,Pi.zero_apply]

end Part

end Components
end
end PolarHeat.Riemann
