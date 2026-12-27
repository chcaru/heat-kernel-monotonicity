/-
The initial slope of the boundary of increasing intervals at fixed time
is the ratio of edge speed to radial acceleration. Its small-time
equivalent follows by normalizing both in the same Haar convention.
-/
import FootCurvature.Linear

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}
variable {w u : ℝ}
variable {a b v : ℝ}

def critical (d : ℕ) (t : ℝ) :=
  -edgeSlope d t (projection d) / bend d t (projection d) 1

def scale (d : ℕ) := Sharp.totalDeficit (d+1) (projection d) / kappa d

theorem scale_pos (hd : 2 ≤ d) : 0 < scale d := by
  have hD : projection d ∈ firstInterval (d+2) := ⟨(projection_bounds hd).1,le_rfl⟩
  have hh := segment_sharp (by omega) zero_lt_one hD
  exact div_pos (hh.1.trans hh.2) (kappa_pos (by omega))

theorem lane_pos (d : ℕ) (ht : 0 < t) (y r : ℝ) : 0 < lane d t y r := by
  simpa only [lane,heat,inv_one,one_mul] using
    heat_pos (by omega) ht (1:SU (d+2)) (onAxis d y r)

theorem edge_neg (hd : 2 ≤ d) (ht : 0 < t) : edgeSlope d t (projection d) < 0 := by
  rw [edgeSlope,edge_velocity d ht]
  exact div_neg_of_neg_of_pos (finite_edge hd ht (le_refl t)) (factor_pos _ _ _)

theorem critical_limit (hd : 2 ≤ d) :
    Tendsto (fun t => critical d t / t^2) (𝓝[>] (0:ℝ)) (𝓝 (scale d)) := by
  have hh := (edge_limit hd).neg.div (bend_limit hd) (kappa_pos (by omega)).ne'
  simp only [neg_neg] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := (lane_pos d ht (projection d) 1).ne'
  rw [Pi.div_apply,critical,← neg_div,← mul_div_assoc,div_div_div_cancel_right₀ hn]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem convex_early (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < bend d t (projection d) 1 := by
  filter_upwards [(bend_limit hd).eventually (lt_mem_nhds (kappa_pos (by omega))),
    self_mem_nhdsWithin] with t h ht
  have hh := pos_of_mul_pos_right h (sq_nonneg _)
  rw [div_pos_iff_of_pos_right (lane_pos d ht _ _)] at hh
  exact hh

theorem critical_zero (hd : 2 ≤ d) : Tendsto (critical d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (critical_limit hd).mul (ht.pow 2)
  rw [show (0:ℝ)^2 = 0 by norm_num,mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt (show 0 < t from ht)))

theorem early (hd : 2 ≤ d) (hw : 0 < w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ 0 < bend d t (projection d) 1 ∧ gain d t w < 0 := by
  filter_upwards [self_mem_nhdsWithin,convex_early hd,
    (critical_zero hd).eventually (gt_mem_nhds hw)] with t ht hb hh
  exact ⟨ht,hb,sub_neg.mpr ((div_lt_iff₀ hb).mp hh)⟩

end
end HeatKernel.FirstFoot.FootCurvature
