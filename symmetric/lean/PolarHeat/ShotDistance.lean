/-
Intrinsic distance equals the Euclidean length of the short shot, uniformly in its starting point.
-/
import PolarHeat.InverseShot
import PolarHeat.ChartFrame
import PolarHeat.LocalDistance

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval
open Shot Metric
variable {U : E × E → C(I,E × E)} {L : E × E → E × E} {A : E → E →L[ℝ] E}
    {P : E × E → E} {G : E × E → Form E}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem shot_distance (H : Geometry.Normal (chartForm x) (chartAt E x x) U L)
    (B : Shot.frame (chartForm x) (chartAt E x x) A) :
    ∀ᶠ q in 𝓝 (chartAt E x x,(0:E)),
      dist ((chartAt E x).symm (arrival A U q)) ((chartAt E x).symm q.1) = ‖q.2‖ := by
  have ht := (endpoints_smooth H.family.smooth.self_of_nhds).continuousAt.tendsto
  rw [H.family.at_rest] at ht
  filter_upwards [(ht.comp (Shot.small B)).eventually (local_minimal H),
    (Shot.small B).eventually H.inv.left,continuousAt_fst.eventually B] with q hh he hb
  have hr : halfSquare x (endpoints U (data A q)) = Geometry.cost (chartForm x) L
      (endpoints U (data A q)) := hh
  rw [halfSquare,Geometry.cost,Function.comp_apply,he,Geometry.energy,Geometry.momentum] at hr
  change dist ((chartAt E x).symm q.1) ((chartAt E x).symm (arrival A U q)) ^ 2 / 2 =
    chartForm x q.1 (A q.1 q.2) (A q.1 q.2) / 2 at hr
  rw [hb.2,real_inner_self_eq_norm_sq,dist_comm] at hr
  nlinarith [dist_nonneg (x := (chartAt E x).symm (arrival A U q))
    (y := (chartAt E x).symm q.1),norm_nonneg q.2]
end
end PolarHeat.Riemann
