/-
An upper bound on pointwise squared speed gives the same upper bound on squared endpoint distance.
-/
import PolarHeat.UniformMetricSpeed

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

theorem dominated {X : Type} [MetricSpace X] {c : ℝ → X} (hc : Continuous c)
    {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ t, ∃ a : ℝ, 0 ≤ a ∧ a ≤ w ∧
      Tendsto (fun u => dist (c t) (c (t+u))^2 / u^2) (𝓝[≠] 0) (𝓝 a)) :
    dist (c 0) (c 1)^2 ≤ w := by
  let B := fun t : ℝ => t * Real.sqrt w
  have hb (t : ℝ) : HasDerivAt B (Real.sqrt w) t := by
    simpa using (hasDerivAt_id' t).mul_const (Real.sqrt w)
  have hz : dist (c 0) (c 0) ≤ B 0 := by simp [B]
  have hm : dist (c 0) (c 1) ≤ B 1 := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary
      (continuous_const.dist hc).continuousOn hz (continuous_id'.mul continuous_const).continuousOn
      (fun t _ => (hb t).hasDerivWithinAt) _ (Set.right_mem_Icc.mpr zero_le_one)
    intro t _ r hr
    obtain ⟨a,ha,he,hq⟩ := h t
    exact speed_slope (v:=fun _ => Real.sqrt a) (c:=c) (c 0) t _
      ((Real.sqrt_le_sqrt he).trans_lt hr) (Real.sqrt_nonneg _) (by simpa [Real.sq_sqrt ha])
  simpa [B,Real.sq_sqrt hw] using pow_le_pow_left₀ dist_nonneg hm 2

end ProductMetric

end
end PolarHeat.Riemann
