/-
Multiply all tangent lengths by the same positive constant, with the smooth tensor on the original atlas.
-/
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import PolarHeat.IntrinsicPathMetric

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace PolarHeat.Riemann
noncomputable section

namespace Homothety

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [g : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {c : ℝ}

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    [gs : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 900000 in
def tensor (hc : 0 < c) : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E
      (fun x : X => TangentSpace 𝓘(ℝ,E) x) where
  inner x := c^2 • g.g.inner x
  symm x v w := congrArg (fun t : ℝ => c^2*t) (g.g.symm x v w)
  pos x v hv := mul_pos (pow_pos hc 2) (g.g.pos x v hv)
  isVonNBounded x := by
    apply (NormedSpace.isVonNBounded_iff ℝ).mpr
    apply (Metric.isBounded_ball (x:=(0 : TangentSpace 𝓘(ℝ,E) x)) (r:=1/c)).subset
    intro v hv
    change c^2 * ⟪v,v⟫ < 1 at hv
    rw [real_inner_self_eq_norm_sq,← mul_pow] at hv
    rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀' hc]
    nlinarith
  contMDiff := by
    obtain ⟨G,hG,hg⟩ := gs.exists_contMDiff
    have he : G = g.g.inner := by
      funext x
      ext v w
      exact (hg x v w).symm
    rw [he] at hG
    exact hG.const_smul_section (a := c^2)

end Homothety

end
end PolarHeat.Riemann
