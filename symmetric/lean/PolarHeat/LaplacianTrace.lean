/-
The coordinate expression for the intrinsic Laplacian is a metric trace.
-/
import PolarHeat.HessianChange
import PolarHeat.ChartForm
import PolarHeat.ChartDifferential

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]



attribute [local instance] tangentFinite
variable (E) (x : X)

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem frame_resolves : Resolves (chartForm x (chartAt E x x)) (frame E x) := by
  intro v
  simp only [frame,chart_differential,chartForm_eq,metric,inverse_chart_differential]
  rw [(chartAt E x).left_inv (mem_chart_source E _)]
  exact (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ,E) x)).sum_repr' v

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

lemma tensor_at : DifferentiableAt ℝ (chartForm x) (chartAt E x x) :=
  ((chartForm_smooth x).contDiffAt ((chartAt E x).open_target.mem_nhds
    ((chartAt E x).map_source (mem_chart_source E x)))).differentiableAt (by simp)

lemma connection_at (v w : E) :
    connection E x v w = gamma (fderiv ℝ (chartForm x) (chartAt E x x)) v w := by
  rw [gamma_apply,← tensor_deriv (tensor_at E x),← tensor_deriv (tensor_at E x)]
  rfl

theorem trace_at (f : X → ℝ) :
    laplacian E f x = ∑ i, hess (chartForm x) (frame E x) (inChart E f x) (chartAt E x x)
      (frame E x i) (frame E x i) := by
  simp only [laplacian,hess_apply,connection_at,connection_sum]

end
end PolarHeat.Riemann
