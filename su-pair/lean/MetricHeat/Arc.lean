/-
The translated matrix exponential is smooth on the whole real line,
and the trace normalization makes its speed identically one.
-/
import MetricHeat.Coordinates
import MatrixHeat.Lengths

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle Manifold MatrixHeat
open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n} {X : Mat n}

theorem speed_scale (c : ℝ) (Y : Mat n) :
    speedSq (c • Y) = c^2 * speedSq Y := by
  rw [speed_trace,speed_trace,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
    trace_smul,trace_smul,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,
    pow_two,mul_assoc]

theorem arc_deriv (a : SU n) (hX : PathInGroup X) (r : ℝ) :
    HasDerivAt (fun s => (arc a X hX s).val)
      ((1 / Real.sqrt (cost X)) • ((arc a X hX r).val * X)) r := by
  have hd := (trajectory_deriv a.val X (r / Real.sqrt (cost X))).scomp r
    ((hasDerivAt_id' r).div_const (Real.sqrt (cost X)))
  exact hd

theorem arc_unit (a : SU n) (hX : PathInGroup X) (hT : Tangent X) (hp : 0 < cost X)
    (r : ℝ) :
    speedSq (deriv (fun s => (arc a X hX s).val) r) = 1 := by
  rw [(arc_deriv a hX r).deriv,speed_scale,hT.speed,div_pow,Real.sq_sqrt hp.le,one_pow]
  exact one_div_mul_cancel hp.ne'

theorem Axes.smoothArc (h : Axes B) (a : SU n) (hX : PathInGroup X) :
    letI := h.atlasData
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) ∞ (arc a X hX) := by
  letI := h.atlasData
  apply h.from_ambient
  apply contMDiff_iff_contDiff.mpr
  change ContDiff ℝ ∞ (fun s : ℝ => a.val * NormedSpace.exp ((s / Real.sqrt (cost X)) • X))
  exact contDiff_const.mul (exp_smooth.comp ((contDiff_id.div_const _).smul contDiff_const))

theorem Axes.speedArc (h : Axes B) (a : SU n) (hX : PathInGroup X) (hT : Tangent X)
    (hp : 0 < cost X) (r : ℝ) :
    letI := h.atlasData
    letI := h.bundle
    ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) (arc a X hX) r 1‖ₑ = 1 := by
  letI := h.atlasData
  letI := h.bundle
  rw [h.enorm_deriv _ _ ((h.smoothArc a hX).mdifferentiable (by simp) r),
    arc_unit a hX hT hp,Real.sqrt_one,ENNReal.ofReal_one]

end
end HeatKernel.FirstFoot.MetricHeat
