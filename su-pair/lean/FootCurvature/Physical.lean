/-
The two limits on the group. At the projection the radial slope
vanishes identically. The edge slope divided by density stays
bounded but the second radial derivative divided by density grows
as a strictly positive multiple of inverse time squared.
-/
import FootCurvature.Compare

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}

theorem dual_time :
    Tendsto (fun t => π^2/t) (𝓝[>] (0:ℝ)) atTop := by
  simp_rw [div_eq_mul_inv]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)

def kappa (d : ℕ) := π^4 * curvature d

theorem kappa_pos (hd : 0 < d) : 0 < kappa d :=
  mul_pos (by positivity) (curvature_pos hd)

theorem bend_limit (hd : 2 ≤ d) :
    let p := projection d
    Tendsto (fun t => t^2 * (bend d t p 1 / lane d t p 1)) (𝓝[>] (0:ℝ)) (𝓝 (kappa d)) := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have hu : projection d < 1 := by linarith
  obtain ⟨v,hv⟩ := denominator_expansion d hp hu (remove_offset d)
  have hh := ((rate_limit (by omega) hp hu (remove_offset d)).comp dual_time).const_mul (π^4)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := hh.sub ((ht.pow 2).mul_const (v / Radial.denominator d (projection d) 0))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [bend_exact ht' hp hu rfl hv,Function.comp_apply,inv_div]
  field_simp

theorem slope_at (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (hp : y = projection d) :
    edgeSlope d t y / lane d t y 1 = Mixed.slope (d+1) y (π^2/t) := by
  have hT : 0 < π^2/t := by positivity
  obtain ⟨C,hC,h⟩ := density_agrees d ht hT
  have hh := SlopeLimit.profile_slope (Nat.succ_pos d) hT hy hu
  have he : edgeSlope d t y = C * (Mixed.profile (d+1) (π^2/t) y *
      SlopeLimit.spatialAt (d+1) (π^2/t) y) := by
    refine (tangent d ht y).unique ((hh.const_mul C).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with z hz hz'
    exact endpoint_value ht hT h hz hz'
  rw [he,endpoint_value ht hT h hy hu,mul_div_mul_left _ _ hC.ne',
    mul_div_cancel_left₀ _ (Mixed.positive (Nat.succ_pos d) hT hy hu).ne',
    SlopeLimit.spatialAt,(Mixed.profile_deriv (Nat.succ_pos d) hT hy hu).deriv,
    Mixed.slope,(Mixed.corrected_deriv (Nat.succ_pos d) hT hy hu).deriv,hp,projection]
  field_simp

theorem edge_limit (hd : 2 ≤ d) :
    let p := projection d
    Tendsto (fun t => edgeSlope d t p / lane d t p 1) (𝓝[>] (0:ℝ))
      (𝓝 (-Sharp.totalDeficit (d+1) p)) := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have hu : projection d < 1 := by linarith
  refine ((Sharp.slope_limit d hp hu).comp dual_time).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (slope_at ht hp hu rfl).symm

end
end HeatKernel.FirstFoot.FootCurvature
