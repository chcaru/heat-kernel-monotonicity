/-
Compute the infinitesimal speed and bilinear form of an embedded chart, using its ambient chord distance.
-/
import PolarHeat.AtlasSpeedLimit

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ChordAtlas

def gram (c : E → H) (z : E) : Form E :=
  (innerSL ℝ).bilinearComp (fderiv ℝ c z) (fderiv ℝ c z)

omit [FiniteDimensional ℝ E] in
lemma gram_apply (c : E → H) (z v w : E) :
    gram c z v w = ⟪fderiv ℝ c z v,fderiv ℝ c z w⟫ := rfl

lemma gram_smooth {c : E → H} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (gram c) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ c) := hc.fderiv_right (by simp)
  rw [← contDiffOn_univ,contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w
  rw [contDiffOn_univ]
  simp only [gram_apply]
  exact (hd.clm_apply contDiff_const).inner ℝ (hd.clm_apply contDiff_const)

omit [FiniteDimensional ℝ E] in
lemma chord_limit {c : E → H} (hc : ContDiff ℝ ∞ c)
    {a : ℝ → E} {v : E} (ha : HasDerivAt a v 0) :
    Tendsto (fun t => dist (c (a 0)) (c (a t)) ^ 2 / t^2) (𝓝[≠] 0)
      (𝓝 (gram c (a 0) v v)) := by
  rw [gram_apply,real_inner_self_eq_norm_sq]
  have hd := (hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 ha
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd).norm.pow 2).congr' ?_
  filter_upwards with t
  rw [dist_comm,dist_eq_norm_sub,zero_add]
  change ‖t⁻¹ • (c (a t)-c (a 0))‖^2 = _
  rw [norm_smul,norm_inv,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs,div_eq_inv_mul]

end ChordAtlas
end
end PolarHeat.Riemann
