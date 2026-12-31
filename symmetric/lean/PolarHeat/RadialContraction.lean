/-
The Christoffel term in the Laplacian of the Gaussian phase starts at quadratic order.
-/
import PolarHeat.InverseAtCenter

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

namespace Normalized
variable (h : Normalized g) (hr : ∀ᶠ y in 𝓝 (0:E), g y y = innerSL ℝ y)
include h hr

def cross (g : E → Form E) (v w : E) (t : ℝ) :=
  fderiv ℝ g (t • v) w ((g (t • v)).inverse (innerSL ℝ w)) v -
    (1/2:ℝ) * fderiv ℝ g (t • v) v w ((g (t • v)).inverse (innerSL ℝ w))

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1100000 in
lemma cross_diff (v w : E) : DifferentiableAt ℝ (cross g v w) 0 := by
  have hd := h.smooth.fderiv_right (m := ∞) (by simp)
  have ha := (hd.differentiable (by simp) ((fun t : ℝ => t • v) 0)).comp (0:ℝ) (ray_derivative v).differentiableAt
  have hb := (h.inverse_first hr v (innerSL ℝ w)).differentiableAt
  exact (((ha.clm_apply (differentiableAt_const w)).clm_apply hb).clm_apply
    (differentiableAt_const v)).sub (differentiableAt_const _ |>.mul
    (((ha.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)).clm_apply hb))

lemma radial_trace (v w : E) :
    (fun t : ℝ => cov g heatPhase (t • v) w ((g (t • v)).inverse (innerSL ℝ w))) =ᶠ[𝓝 0]
      fun t => (1/2:ℝ) * innerSL ℝ w ((g (t • v)).inverse (innerSL ℝ w)) -
        (1/2:ℝ)* (t * cross g v w t) := by
  have ha : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0:E)) := by
    simpa using (ray_derivative v).continuousAt.tendsto
  filter_upwards [ha.eventually hr] with t ht
  rw [cov_apply,heatPhase_second,heatPhase_grad (h.positive _) ht,cross,
    innerSL_apply_apply]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  ring

end Normalized
end
end PolarHeat.Geometry
