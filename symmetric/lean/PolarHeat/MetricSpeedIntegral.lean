/-
Bound metric distance by the integral of speed using the right slope of distance to the starting point.
-/
import PolarHeat.SpeedAtlas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

open scoped ENNReal

variable {v : ℝ → ℝ} {c : ℝ → X}

lemma speed_slope (x : X) (t r : ℝ) (hr : v t < r) (ht : 0 ≤ v t)
    (h : Tendsto (fun u => dist (c t) (c (t+u))^2 / u^2) (𝓝[≠] 0) (𝓝 (v t ^ 2))) :
    ∃ᶠ z in 𝓝[>] t, slope (fun a => dist x (c a)) t z < r := by
  have hu : Tendsto (fun z => z - t) (𝓝[>] t) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id'.mpr nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] t) (𝓝 t)).sub_const t
    filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.mpr (ne_of_gt hz)
  have hh := ((h.comp hu).eventually (gt_mem_nhds (pow_lt_pow_left₀ hr ht (by decide : 2 ≠ 0))))
  refine Eventually.frequently ?_
  filter_upwards [hh,self_mem_nhdsWithin] with z he hz
  have hp : 0 < z-t := sub_pos.mpr hz
  simp only [Function.comp_apply,add_sub_cancel] at he
  rw [slope_def_field,div_lt_iff₀ hp]
  have he' : dist (c t) (c z) ^ 2 < (r*(z-t))^2 := by
    rw [mul_pow]
    exact (div_lt_iff₀ (sq_pos_of_pos hp)).mp he
  have hl : dist (c t) (c z) < r*(z-t) :=
    (sq_lt_sq₀ dist_nonneg (mul_pos (ht.trans_lt hr) hp).le).mp he'
  linarith [dist_triangle x (c t) (c z)]

theorem distance_bound (hc : Continuous c) (hv : Continuous v) (hp : ∀ t, 0 ≤ v t)
    (h : ∀ t, Tendsto (fun u => dist (c t) (c (t+u))^2 / u^2) (𝓝[≠] 0) (𝓝 (v t ^ 2))) :
    edist (c 0) (c 1) ≤ ∫⁻ t in Set.Ioo (0:ℝ) 1, ENNReal.ofReal (v t) := by
  let B (t : ℝ) := ∫ x in (0:ℝ)..t, v x
  have hb (t : ℝ) : HasDerivAt B (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
  have hu : Continuous B := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  have hz : dist (c 0) (c 0) ≤ B 0 := by simp [B]
  have hm : dist (c 0) (c 1) ≤ B 1 :=
    image_le_of_liminf_slope_right_le_deriv_boundary
      (continuous_const.dist hc).continuousOn hz hu.continuousOn
      (fun t _ => (hb t).hasDerivWithinAt)
      (fun t _ _ hr => speed_slope (c 0) t _ hr (hp t) (h t))
      (Set.right_mem_Icc.mpr zero_le_one)
  rw [edist_dist,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hv.intervalIntegrable 0 1).1 (Eventually.of_forall hp)]
  apply ENNReal.ofReal_le_ofReal
  simpa [B,intervalIntegral.integral_of_le zero_le_one] using hm
end
end PolarHeat.Riemann
