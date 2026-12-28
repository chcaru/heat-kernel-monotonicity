/-
Entire scalar series on the real companion algebra. Absolute
convergence controls both smoothness and evaluation on eigenvectors.
-/
import ClassicalGroups.LiftDet

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open FormalMultilinearSeries

variable {r : ℕ} [NeZero r] {a : ℕ → ℝ}

def seriesOp (a : ℕ → ℝ) (A : AlgebraOp r) := ∑' k, a k • A^k

theorem series_sum (ha : Rapid a) (A : AlgebraOp r) : Summable fun k => a k • A^k := by
  apply Summable.of_norm_bounded (ha ‖A‖ (norm_nonneg _))
  intro k
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_pow_le A k) (norm_nonneg _)

omit [NeZero r] in
theorem series_radius (ha : Rapid a) : (ofScalars (AlgebraOp r) a).radius = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro b
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_nat_add_iff 1).mpr (ha b b.coe_nonneg))
  intro k
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (ofScalars_norm_le _ _ _ (by omega)) (by positivity)

omit [NeZero r] in
theorem series_all (ha : Rapid a) : ContDiff ℝ ⊤ (seriesOp (r := r) a) := by
  have he : seriesOp (r := r) a = (ofScalars (AlgebraOp r) a).sum :=
    funext fun A => (ofScalars_sum_eq a A).symm
  rw [he]
  have hr := series_radius (r := r) ha
  refine AnalyticOnNhd.contDiff fun x _ =>
    ((ofScalars (AlgebraOp r) a).hasFPowerSeriesOnBall (by rw [hr]; exact ENNReal.zero_lt_top)).analyticAt_of_mem ?_
  rw [hr,Metric.mem_eball]
  exact edist_lt_top ..

omit [NeZero r] in
theorem series_smooth (ha : Rapid a) : ContDiff ℝ 2 (seriesOp (r := r) a) :=
  (series_all ha).of_le le_top

theorem series_eval (ha : Rapid a) (x : Coord r) (i : Fin r) :
    seriesOp a (companion (sums r x)) (monomials r (x i)) = powerSeries a (x i) • monomials r (x i) := by
  let y := monomials r (x i)
  let L : AlgebraOp r →L[ℝ] Coord r := ContinuousLinearMap.apply ℝ (Coord r) y
  change L (seriesOp a _) = _
  have hs : Summable fun k => x i ^ k * a k := Summable.of_norm_bounded
    (ha ‖x i‖ (norm_nonneg _)) fun k => by rw [norm_mul,norm_pow]
  rw [seriesOp,L.map_tsum (series_sum ha _),powerSeries,← hs.tsum_smul_const]
  refine tsum_congr fun k => ?_
  change (a k • (companion (sums r x))^k) (monomials r (x i)) = _
  rw [_root_.smul_apply,companion_pow,smul_smul,mul_comm]
end Polar
end
end HeatKernel.ClassicalGroups
