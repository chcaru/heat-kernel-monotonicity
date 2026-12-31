/-
Recover joint continuity up to zero from componentwise solutions by a local inverse.
-/
import PolarHeat.LocalHeatSolution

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

theorem continuous_here {u : ℝ → X → ℝ}
    (hu : ContinuousOn (fun b : ℝ × Y => u b.1 (p b.2)) (Set.Ici (0:ℝ) ×ˢ Set.univ))
    {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    ContinuousWithinAt (Function.uncurry u) (Set.Ici (0:ℝ) ×ˢ Set.univ) (t,p y) := by
  obtain ⟨q,_,hq,he⟩ := h.inverse y
  have hi : ContinuousAt (fun b : ℝ × X => (b.1,q b.2)) (t,p y) :=
    continuousAt_fst.prodMk (hq.continuousAt.comp (x:=(t,p y)) (f:=@Prod.snd ℝ X) continuousAt_snd)
  have hc := hu (t,q (p y)) ⟨ht,Set.mem_univ _⟩
  have hm : Set.MapsTo (fun b : ℝ × X => (b.1,q b.2)) (Set.Ici (0:ℝ) ×ˢ Set.univ)
      (Set.Ici (0:ℝ) ×ˢ Set.univ) := fun _ hb => ⟨hb.1,Set.mem_univ _⟩
  apply (hc.comp (x:=(t,p y)) (f:=fun b : ℝ × X => (b.1,q b.2)) hi.continuousWithinAt hm).congr_of_eventuallyEq_of_mem _ ⟨ht,Set.mem_univ _⟩
  refine EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
  filter_upwards [continuousAt_snd.eventually he] with b hb using congrArg (u b.1) hb.symm

end Part

end Components
end
end PolarHeat.Riemann
