/-
The squared norm of a differentiable map vanishing at the base point agrees uniformly with its linearization up to little-o of the squared displacement.
-/
import PolarHeat.SmoothInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_square_error {f : E → F} {p : E} {A : E →L[ℝ] F}
    (h : HasFDerivAt f A p) (h0 : f p = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : E), |‖f (p+v)‖^2 - ‖A v‖^2| ≤ ε * ‖v‖^2 := by
  let c := 1 + 2*‖A‖
  have hc : 0 < c := by unfold c; positivity
  have hs := hasFDerivAt_iff_isLittleO_nhds_zero.mp h
  filter_upwards [hs.bound (lt_min zero_lt_one (div_pos he hc))] with v hv
  rw [h0,sub_zero] at hv
  have h1 : ‖f (p+v) - A v‖ ≤ ‖v‖ := hv.trans
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v)).trans_eq (one_mul _))
  have h2 : |‖f (p+v)‖ - ‖A v‖| ≤ ε/c * ‖v‖ := (abs_norm_sub_norm_le _ _).trans
    (hv.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)))
  have h3 : ‖f (p+v)‖ + ‖A v‖ ≤ c * ‖v‖ := by
    unfold c
    linarith [norm_le_norm_sub_add (f (p+v)) (A v),A.le_opNorm v]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul h3 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

end
end PolarHeat.Geometry
