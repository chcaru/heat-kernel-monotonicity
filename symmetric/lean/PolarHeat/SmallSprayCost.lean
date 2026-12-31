/-
The endpoint distance for an arbitrary small solution of the spray equals its initial speed.
-/
import PolarHeat.LocalDistance
import PolarHeat.SprayCapture

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

namespace Affine
open Metric
variable {γ : ℝ → X} {d t : ℝ}

theorem initial_cost (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    ∃ δ > (0:ℝ), ∀ f : ℝ → E × E, solves (chartForm x) f →
      Set.MapsTo f I (ball (chartAt E x x,0) δ) →
      halfSquare x ((f 0).1,(f 1).1) = Geometry.energy (chartForm x) (f 0) ∧
        ∀ t ∈ I, Geometry.energy (chartForm x) (f t) = Geometry.energy (chartForm x) (f 0) := by
  obtain ⟨r,hr,h⟩ := H.family.capture
  have ht := (endpoints_smooth H.family.smooth.self_of_nhds).continuousAt.tendsto
  rw [H.family.at_rest] at ht
  obtain ⟨δ,hd,hy⟩ := Metric.mem_nhds_iff.mp
    ((ht.eventually (local_minimal H)).and (H.inv.left.and (ball_mem_nhds _ hr)))
  refine ⟨δ,hd,fun f hf hm => ?_⟩
  have ha := h f hf (fun _ hu => (hy (hm hu)).2.2)
  obtain ⟨hc,hq,_⟩ := hy (hm (show (0:ℝ) ∈ I by simp))
  refine ⟨?_,fun t ht => (ha t ht).2⟩
  rw [(ha 1 (by simp)).1,show clamp 1 = 1 from clamp_val 1]
  exact hc.trans (congrArg (Geometry.energy (chartForm x)) hq)

end Affine

end
end PolarHeat.Riemann
