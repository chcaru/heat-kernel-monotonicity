/-
A bounded residual at any truncation order above half the dimension and normalization at the origin.
-/
import PolarHeat.AnnulusDecay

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

variable {χ : E → ℝ} {n : ℕ}

open Riemann

namespace Truncation
variable (c : Truncation χ) (h : Normalized g)
include c h

theorem at_origin (n : ℕ) :
    Tendsto (fun t => t^(halfDim E) * cutoff g χ n t 0) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hc : Continuous (fun t => approx g n t 0) :=
    (h.approx_smooth n).continuous.comp (continuous_id.prodMk continuous_const)
  have ha := hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)
  rw [ContinuousWithinAt,approx_zero,principal_origin] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [cutoff,c.near.self_of_nhds,one_mul,kernelSum,leader_eq,norm_zero,
    zero_pow (by norm_num : 2 ≠ 0),neg_zero,zero_div,exp_zero,mul_one,rpow_neg ht.le,
    ← mul_assoc,mul_inv_cancel₀ (rpow_pos_of_pos ht _).ne',one_mul]

theorem residual_bounds (hn : halfDim E < n) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, |defectTerm g χ (n+1) t x| ≤ 1 ∧
      2 * |defectTerm g χ (n+1) t x| ≤ t^n * cutoff g χ (n+1) t x + exp (-R/(4*t)) := by
  obtain ⟨R,hR,hf⟩ := c.dominates h n
  obtain ⟨C,hC,hs⟩ := c.size h (n+1)
  let d := (n:ℝ) - halfDim E
  have hd : 0 < d := sub_pos.mpr hn
  have he : Tendsto (fun t : ℝ => C * t^d) (𝓝[>] 0) (𝓝 0) := by
    have hh := ((Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).continuousWithinAt
      (s := Set.Ioi (0:ℝ))).tendsto.const_mul C
    simpa only [Real.zero_rpow hd.ne',mul_zero] using hh
  refine ⟨R,hR,?_⟩
  filter_upwards [hs,hf,he.eventually (gt_mem_nhds one_pos),self_mem_nhdsWithin] with t hh hb hl ht x
  change 0 < t at ht
  refine ⟨?_,hb x⟩
  have he' : exp (-R/(4*t)) ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) (by positivity))
  have hh' : exp (-(‖x‖^2)/(4*t)) ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hb' : t^n * cutoff g χ (n+1) t x ≤ C * t^d := by
    refine (mul_le_mul_of_nonneg_left (hh x).2 (pow_nonneg ht.le n)).trans ?_
    rw [leader_eq,show d = (n:ℝ) + -halfDim E from rfl,rpow_add ht,rpow_natCast]
    calc
      _ ≤ t^n * (C * (t^(-halfDim E) * 1)) := by gcongr
      _ = _ := by ring
  linarith [hb x]
end Truncation
end
end PolarHeat.Geometry
