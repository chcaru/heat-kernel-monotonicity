/-
Continuity at all positive times of the extension by zero, in space and time jointly.
-/
import PolarHeat.ZeroFunctionJets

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

variable [CompactSpace Y]

theorem continued {u : ℝ → Y → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.Ioi (0:ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun b : ℝ × X => Function.extend p (u b.1) 0 b.2)
      (Set.Ioi (0:ℝ) ×ˢ Set.univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  apply ContinuousAt.continuousWithinAt
  by_cases hx : x ∈ Set.range p
  · obtain ⟨y,rfl⟩ := hx
    obtain ⟨q,_,hc,he⟩ := h.inverse y
    have hi : ContinuousAt (fun b : ℝ × X => (b.1,q b.2)) (t,p y) :=
      continuousAt_fst.prodMk (hc.continuousAt.comp (x:=(t,p y)) (f:=@Prod.snd ℝ X) continuousAt_snd)
    have hu' : ContinuousAt (Function.uncurry u) (t,q (p y)) :=
      hu.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,Set.mem_univ _⟩)
    apply (hu'.comp (x:=(t,p y)) (f:=fun b : ℝ × X => (b.1,q b.2)) hi).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually he] with b hb using
      (congrArg (Function.extend p (u b.1) 0) hb.symm).trans (h.within (u b.1) (q b.2))
  apply ContinuousAt.congr_of_eventuallyEq (f:=fun _ => (0:ℝ)) continuousAt_const
  filter_upwards [continuousAt_snd.eventually (h.away x hx)] with b hb using
    Function.extend_apply' (f:=p) (u b.1) (0 : X → ℝ) b.2 hb

end Part

end Components
end
end PolarHeat.Riemann
