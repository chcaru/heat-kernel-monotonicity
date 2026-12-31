/-
The approximate point evaluations act linearly and continuously on all continuous test functions.
-/
import PolarHeat.SmoothPointSource
import PolarHeat.ActionFunctional

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable (s : Symmetric E X) {x y z : X} {ε r t : ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)

variable [CompactSpace X]

namespace Seed

def avg (x : X) (r : ℝ) : C(X,ℝ) →L[ℝ] ℝ := by
  haveI := k.volume.1
  exact (innerSL ℝ (ContinuousMap.toLp 2 μ ℝ (data μ x r))).comp (ContinuousMap.toLp 2 μ ℝ)

theorem integral (x : X) (r : ℝ) (g : C(X,ℝ)) :
    avg k x r g = ∫ y, data μ x r y * g y ∂μ := by
  haveI := k.volume.1
  rw [avg,ContinuousLinearMap.comp_apply,innerSL_apply_apply,HeatKernel.integral_inner]

theorem acts (ht : 0 < t) (x : X) (r : ℝ) :
    action μ K (data μ x r) t = avg k x r ∘ k.sectionAt t := by
  funext y
  rw [action,if_neg ht.ne',Function.comp_apply,integral]
  simp_rw [k.section_apply ht,mul_comm (data μ x r _)]

end Seed
end
end PolarHeat.Riemann
