/-
The integrated residual varies continuously with both the initial point and the entire source slab.
-/
import PolarHeat.JointWeakEvaluation

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]
open Geometry Metric

namespace PointFlow
variable (P : PointFlow E X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (v : ProbabilityVolume E μ) {t : ℝ}

def feedback (ht : 0 ≤ t) (x : X) (f : C(Slab t X,ℝ)) :=
  ∫ s in (0:ℝ)..t, Evolution.sample (P.S x) ht (ContinuousMap.const Unit t) f () s

include v
theorem feedback_continuous (ht : 0 ≤ t) :
    Continuous (Function.uncurry (P.feedback ht)) := by
  let g := fun q : X × C(Slab t X,ℝ) =>
    Evolution.sample (P.S q.1) ht (ContinuousMap.const Unit t) q.2 ()
  have h : Continuous (Function.uncurry g) := by
    apply P.joint_read v (continuous_fst.comp continuous_fst) continuous_snd
    exact (ContinuousMap.continuous_curry.comp (continuous_snd.comp continuous_fst)).eval
      (continuous_projIcc.comp (continuous_const.sub continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 t

end PointFlow

end
end PolarHeat.Riemann.Diffusion
