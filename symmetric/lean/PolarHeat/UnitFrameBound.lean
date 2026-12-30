/-
A metric unit vector has squared coordinate norm bounded by the operator norm of the cometric.
-/
import PolarHeat.GeodesicSpray

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 130000

set_option maxHeartbeats 550000 in
lemma unit_bound {G : Form E} (h : Positive G) {v : E} (hv : G v v = 1) :
    ‖v‖ ^ 2 ≤ ‖G.inverse‖ := by
  let w := InnerProductSpace.toDual ℝ E v
  have hw : ‖w‖ = ‖v‖ := (InnerProductSpace.toDual ℝ E).norm_map v
  have he : G (G.inverse w) = w := DFunLike.congr_fun h.invertible.self_comp_inverse w
  have hn : w v = ‖v‖^2 := real_inner_self_eq_norm_sq v
  have hb := h.cauchy (G.inverse w) v
  rw [he,hn,hv,mul_one] at hb
  have hm := ((le_abs_self _).trans (w.le_opNorm (G.inverse w))).trans
    (mul_le_mul_of_nonneg_left (G.inverse.le_opNorm w) (norm_nonneg _))
  rw [hw] at hm
  have hz : v ≠ 0 := fun h => by simp [h] at hv
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hz) 2)
  nlinarith

end Tensor
end
end PolarHeat.Geometry
