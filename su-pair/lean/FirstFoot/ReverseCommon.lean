/-
Inversion symmetry of the common determinant in any size.
-/
import FirstFoot.ReverseMoment
import FirstFoot.PaperIndex

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

theorem even_common (m σ : ℕ) (t x : ℝ) :
    (common m σ).eval t (-x) = (common m σ).eval t x := by
  let a := fun i => (-1:ℝ)^consecutive m i
  let A := Matrix.of (traceTable m (common m σ) t x)
  have he : Matrix.of (traceTable m (common m σ) t (-x)) =
      Matrix.of fun i k => a i * (a k * A i k) := by
    ext i k
    have h := reverse_column σ (consecutive m i) (consecutive m k) 0 t (-x)
    rw [neg_zero,neg_neg] at h
    exact h
  have hp : (∏ i, a i) * (∏ k, a k) = 1 := by
    rw [← Finset.prod_mul_distrib]
    have hs (i : Fin m) : a i * a i = 1 := by simp [a,← sq,← sq_abs]
    simp only [hs,prod_const_one]
  rw [trace_eval,trace_eval,det,det,he]
  refine (Matrix.det_mul_column a (Matrix.of fun i k => a k * A i k)).trans ?_
  rw [Matrix.det_mul_row a A,← mul_assoc,hp,one_mul]

end Gaussian

end
end HeatKernel.FirstFoot
