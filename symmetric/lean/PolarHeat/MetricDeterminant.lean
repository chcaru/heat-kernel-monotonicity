/-
Compute the derivative of the coordinate Gram determinant in any direction.
-/
import PolarHeat.DualMetricMatrix

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section
namespace Flux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {f u : E → ℝ}

local notation "N" => Fin (Module.finrank ℝ E)
local notation "e" => stdOrthonormalBasis ℝ E

omit [FiniteDimensional ℝ E] in
theorem along {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : E → F}
    (h : DifferentiableAt ℝ w x) (v : E) :
    HasDerivAt (fun t : ℝ => w (x+t • v)) (fderiv ℝ w x v) 0 := by
  have he : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq _ he (by simp)

theorem det_line (p : Positive (g x)) (h : DifferentiableAt ℝ g x) (v : E) :
    HasDerivAt (fun t : ℝ => (coefficients (g (x + t • v))).det)
      (pair (g x) (fderiv ℝ g x v) * (coefficients (g x)).det) 0 := by
  let B := fun t : ℝ => coefficients (g (x+t • v)) * dualMatrix (g x)
  let D := fun i j => fderiv ℝ g x v (e i) (dual (g x) (e j))
  have h0 : B 0 = 1 := by simpa [B] using gram_identity p
  have hd (i j : N) : HasDerivAt (fun t => B t i j) (D i j) 0 := by
    simp only [B,product,D]
    rw [← tensor_deriv h]
    exact along ((h.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)) v
  have hn : (dualMatrix (g x)).det * (coefficients (g x)).det = 1 := by
    rw [mul_comm,← Matrix.det_mul,gram_identity p,Matrix.det_one]
  have ht := (det_identity B D h0 hd).mul_const (coefficients (g x)).det
  simpa only [B,D,Matrix.det_mul,mul_assoc,hn,mul_one] using! ht
end Flux
end
end PolarHeat.Geometry
