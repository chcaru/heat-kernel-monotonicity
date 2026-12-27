/-
The geometric exponential rate as the Mellin order tends to
minus infinity recovers one quarter of the squared distance.
Both endpoints are allowed on any cut stratum.
-/
import JointRays.Moments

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

def rate (p : ℝ) (x y : SU n) := (raw p x y / Gamma p)^(-1/p)

theorem squeeze_term (hc : 0 < C) (hb : 0 < b) :
    Tendsto (fun p : ℝ => (C*((1/b)^p*Gamma p)/Gamma p)^(-1/p)) atTop (𝓝 b) := by
  have hl := (tendsto_id.const_div_atTop (-1:ℝ)).const_mul (log C)
  have hh := ((Real.continuous_exp.tendsto _).comp hl).mul_const b
  simp only [Function.comp_apply,id_eq,mul_zero,exp_zero,one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
  rw [← mul_assoc,mul_div_cancel_right₀ _ (Gamma_pos_of_pos hp).ne',
    Real.mul_rpow hc.le (rpow_pos_of_pos (one_div_pos.mpr hb) p).le,
    rpow_def_of_pos hc,← rpow_mul (one_div_pos.mpr hb).le,
    show p * (-1/p) = -1 by field_simp,rpow_neg_one,one_div,inv_inv]

theorem distance_limit (hn : 2 ≤ n) (h : Axes B) (hxy : x ≠ y) :
    Tendsto (fun p : ℝ => rate p x y) atTop (𝓝 ((h.space.dist x y)^2/4)) := by
  have hd : 0 < (h.space.dist x y)^2/4 := div_pos
    (sq_pos_of_pos (positive_dist h hxy)) (by norm_num)
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨b,hb,hh⟩ := exists_between (max_lt hd hc)
    obtain ⟨hb',hc'⟩ := max_lt_iff.mp hb
    obtain ⟨C,hC,he⟩ := raw_below hn h hxy hb' hh
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (squeeze_term hC hb').eventually (lt_mem_nhds hc')] with p hp h'
    exact lt_of_lt_of_le h' (rpow_le_rpow_of_nonpos
      (div_pos (raw_pos hn h hxy hp) (Gamma_pos_of_pos hp))
      (div_le_div_of_nonneg_right (he p hp) (Gamma_pos_of_pos hp).le)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le))
  intro c hc
  obtain ⟨b,hb,hh⟩ := exists_between hc
  have hb' := hd.trans hb
  obtain ⟨C,hC,he⟩ := raw_above hn h hxy hb
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (squeeze_term hC hb').eventually (gt_mem_nhds hh)] with p hp h'
  refine lt_of_le_of_lt (rpow_le_rpow_of_nonpos ?_
    (div_le_div_of_nonneg_right (he p hp) (Gamma_pos_of_pos hp).le)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)) h'
  have := Gamma_pos_of_pos hp
  positivity

theorem rate_strict (hn : 2 ≤ n) (h : Axes B) (hxy : x ≠ y)
    {z : SU n} (hxz : x ≠ z) (hp : 0 < p) :
    rate p x y < rate p x z ↔ raw p x z < raw p x y := by
  have hg := Gamma_pos_of_pos hp
  exact (rpow_lt_rpow_iff_of_neg (div_pos (raw_pos hn h hxy hp) hg)
    (div_pos (raw_pos hn h hxz hp) hg) (div_neg_of_neg_of_pos (by norm_num) hp)).trans
    (div_lt_div_iff_of_pos_right hg)

end
end HeatKernel.FirstFoot.JointRays
