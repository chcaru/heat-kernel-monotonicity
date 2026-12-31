/-
Smooth tests may be continued by zero to the other components.
-/
import PolarHeat.ComponentVolumeLaw

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

theorem within (f : Y → ℝ) (y : Y) : Function.extend p f 0 (p y) = f y :=
  h.embedding.injective.extend_apply f _ y

variable [CompactSpace Y]

theorem closed : IsClosed (Set.range p) := (isCompact_range h.embedding.continuous).isClosed

theorem away (x : X) (hx : x ∉ Set.range p) : ∀ᶠ z in 𝓝 x, z ∉ Set.range p :=
  h.closed.isOpen_compl.mem_nhds hx

theorem smoothly {f : Y → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (Function.extend p f 0) := by
  intro x
  by_cases hx : x ∈ Set.range p
  · obtain ⟨y,rfl⟩ := hx
    obtain ⟨q,_,hq,he⟩ := h.inverse y
    refine ((hf _).comp _ hq).congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz using
      (congrArg (Function.extend p f 0) hz.symm).trans (h.within f (q z))
  refine ContMDiffAt.congr_of_eventuallyEq (f := fun _ => (0:ℝ)) contMDiffAt_const ?_
  filter_upwards [h.away x hx] with z hz using Function.extend_apply' (f:=p) f (0 : X → ℝ) z hz

end Part

end Components
end
end PolarHeat.Riemann
