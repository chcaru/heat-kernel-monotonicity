/-
Unsubtracted negative orders are finite off the diagonal. Their
quotient by Gamma is bounded above and below by geometric powers,
with exponential bases arbitrarily close to the reciprocal action.
-/
import JointRays.HeatBounds
import JointRays.Transform

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {B : Fin d → Mat n} {x y : SU n} {p : ℝ}

def raw (p : ℝ) (x y : SU n) :=
  ∫ t in Set.Ioi (0:ℝ), t^(-p-1) * heat t x y

theorem positive_dist (h : Axes B) (hxy : x ≠ y) : 0 < h.space.dist x y := by
  letI := h.space
  letI := h.space.toPseudoMetricSpace
  exact dist_pos.mpr hxy

theorem raw_int (hn : 2 ≤ n) (h : Axes B) (hxy : x ≠ y) (hp : 0 < p) :
    Integrable (fun t => t^(-p-1) * heat t x y) rayVolume := by
  obtain ⟨b,hb,hh⟩ := exists_between (div_pos (sq_pos_of_pos (positive_dist h hxy))
    (show (0:ℝ)<4 by norm_num))
  obtain ⟨C,hC,hup⟩ := heat_below (by omega) h hb hh
  refine ((inverse_int hp hb).const_mul C).mono' ?_ ?_
  · have hc : ContinuousOn (fun t => heat t x y) (Set.Ioi (0:ℝ)) :=
      (kernel_bounds hn).joint.comp (f := fun t => (t,x⁻¹*y))
        (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,trivial⟩)
    exact (measurable_id.pow_const (-p-1)).aestronglyMeasurable.mul
      (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [rayVolume_pos] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (rpow_pos_of_pos ht _) (heat_pos (by omega) ht x y)),
    inverseTime,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hup _ ht) (rpow_pos_of_pos ht _).le

theorem raw_above (hn : 2 ≤ n) (h : Axes B) (hxy : x ≠ y)
    (hh : (h.space.dist x y)^2/4 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → c*((1/b)^p * Gamma p) ≤ raw p x y := by
  have hb : 0 < b := by nlinarith [sq_nonneg (h.space.dist x y)]
  obtain ⟨c,hc,hlo⟩ := heat_above (by omega) h hh
  refine ⟨c,hc,fun p hp => ?_⟩
  rw [← weighted_formula hp hb]
  refine integral_mono_ae ((inverse_int hp hb).const_mul c) (raw_int hn h hxy hp) ?_
  filter_upwards [rayVolume_pos] with t ht
  rw [inverseTime,mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hlo _ ht) (rpow_pos_of_pos ht _).le

theorem raw_below (hn : 2 ≤ n) (h : Axes B) (hxy : x ≠ y)
    (hb : 0 < b) (hh : b < (h.space.dist x y)^2/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 0 < p → raw p x y ≤ C*((1/b)^p * Gamma p) := by
  obtain ⟨C,hC,hup⟩ := heat_below (by omega) h hb hh
  refine ⟨C,hC,fun p hp => ?_⟩
  rw [← weighted_formula hp hb]
  refine integral_mono_ae (raw_int hn h hxy hp) ((inverse_int hp hb).const_mul C) ?_
  filter_upwards [rayVolume_pos] with t ht
  rw [inverseTime,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hup _ ht) (rpow_pos_of_pos ht _).le

theorem raw_pos (hn : 2 ≤ n) (h : Axes B) (hxy : x ≠ y) (hp : 0 < p) :
    0 < raw p x y := by
  obtain ⟨c,hc,hh⟩ := raw_above hn h hxy (lt_add_one _)
  exact lt_of_lt_of_le (by have := Gamma_pos_of_pos hp; positivity) (hh p hp)

end
end HeatKernel.FirstFoot.JointRays
