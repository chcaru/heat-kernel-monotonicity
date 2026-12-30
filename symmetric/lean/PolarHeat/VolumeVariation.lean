/-
The logarithmic derivative of the volume density is half the metric trace.
-/
import PolarHeat.MetricDeterminant
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section
namespace Flux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {f u : E → ℝ}

local notation "N" => Fin (Module.finrank ℝ E)
local notation "e" => stdOrthonormalBasis ℝ E

theorem volume_smooth (h : ContDiffAt ℝ ∞ g x) (h0 : 0 < volumeFactor (g x)) :
    ContDiffAt ℝ ∞ (fun y => volumeFactor (g y)) x := by
  refine ContDiffAt.sqrt (f := fun y => (coefficients (g y)).det) ?_ (Real.sqrt_pos.mp h0).ne'
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ =>
    (h.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

theorem volume_derivative (p : Positive (g x)) (h : ContDiffAt ℝ ∞ g x)
    (h0 : 0 < volumeFactor (g x)) (v : E) :
    fderiv ℝ (fun y => volumeFactor (g y)) x v =
      volumeFactor (g x) * pair (g x) (fderiv ℝ g x v) / 2 := by
  have hp := Real.sqrt_pos.mp h0
  have hd := (det_line p (h.differentiableAt (by simp)) v).sqrt (by simpa using hp.ne')
  simp only [zero_smul,add_zero] at hd
  rw [(along ((volume_smooth h h0).differentiableAt (by simp)) v).unique hd]
  unfold volumeFactor at *
  field_simp
  rw [Real.sq_sqrt hp.le]
end Flux
end
end PolarHeat.Geometry
