/-
The Gaussian probe tends to zero as its center and argument approach distinct limits.
-/
import PolarHeat.SymmetricProbe

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X : Type} [MetricSpace X] {d t : ℝ} {x y : X}

variable {J : Type*} {q : Filter J} {ε : J → ℝ} {u v : J → X}

theorem away (d : ℝ) (he : Tendsto ε q (𝓝[>] 0)) (hu : Tendsto u q (𝓝 x))
    (hv : Tendsto v q (𝓝 y)) (h : y ≠ x) :
    Tendsto (fun i => probe d (ε i) (u i) (v i)) q (𝓝 0) := by
  have hd := dist_pos.mpr h
  have h₁ := (hv.dist hu).eventually (lt_mem_nhds (half_lt_self hd))
  have h₂ := he.eventually self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((gaussian_power (sq_pos_of_pos (half_pos hd)) (-d)).comp he)
    (h₂.mono fun _ hp => (probe_pos hp _ _ _).le) ?_
  filter_upwards [h₁,h₂] with i hi hp
  rw [probe_eq]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ (half_pos hd).le hi.le 2))
      (mul_nonneg (by norm_num) hp.le))) (rpow_nonneg hp.le _)

end
end PolarHeat.Riemann.Diffusion
