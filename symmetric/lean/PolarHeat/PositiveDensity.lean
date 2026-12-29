/-
Strict positivity and continuity of the coordinate volume density.
-/
import PolarHeat.ChartForm
import PolarHeat.RiemannNormal
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Instances.Matrix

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
open Metric

namespace Volume
variable {x : X} {z : E}

lemma at_pos (hz : z ∈ (chartAt E x).target) : 0 < density E x z := by
  let A := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z
  have h := (stdOrthonormalBasis ℝ E).orthonormal.linearIndependent.map'
    A.toLinearMap (LinearMap.ker_eq_bot.mpr (lift_inj hz))
  exact Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent h).det_pos

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

lemma at_cont (hz : z ∈ (chartAt E x).target) : ContinuousAt (density E x) z := by
  have hc := ((chartForm_smooth x).contDiffAt ((chartAt E x).open_target.mem_nhds hz)).continuousAt
  have hm : ContinuousAt (gram E x) z := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (hc.clm_apply (continuousAt_const (y := stdOrthonormalBasis ℝ E i))).clm_apply
      (continuousAt_const (y := stdOrthonormalBasis ℝ E j))
  exact ((continuous_id.matrix_det.continuousAt).comp hm).sqrt

end Volume

end
end PolarHeat.Riemann
