/-
Inversion of the middle determinant. The powers on the common block cancel in pairs.
-/
import FirstFoot.ReverseMoment

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

theorem reverse_eval (m σ : ℕ) (y t x : ℝ) :
    (bank m σ (-y) 1).eval t x = (-1)^m * (bank m σ y 1).eval t (-x) := by
  let r : Fin (m+1) → ℝ := Fin.cons 1 (fun i => (-1)^consecutive m i)
  let c : Fin (m+1) → ℝ := fun i => (-1)^consecutive (m+1) i
  let A := Matrix.of (traceTable (m+1) (bank m σ y 1) t (-x))
  have he : Matrix.of (traceTable (m+1) (bank m σ (-y) 1) t x) =
      Matrix.of fun i k => r i * (c k * A i k) := by
    ext i k
    cases i using Fin.cases with
    | zero =>
      simp only [Matrix.of_apply,A,traceTable,bank,prepend,Fin.cons_zero,r,c,reverse_column,pow_zero]
    | succ i =>
      have hc := reverse_column σ (consecutive m i) (consecutive (m+1) k) 0 t x
      rw [neg_zero] at hc
      simp only [Matrix.of_apply,A,traceTable,bank,prepend,common,Fin.cons_succ,r,c,hc]
  have hp : (∏ i, r i) * (∏ k, c k) = (-1)^m := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,show r 0 = 1 from Fin.cons_zero ..,
      show c 0 = (-1)^m by simp [c,consecutive],one_mul]
    have h (i : Fin m) : c i.succ = r i.succ := by
      simp only [c,r,Fin.cons_succ,consecutive]
      congr 1
      simp
      omega
    simp_rw [h]
    rw [mul_left_comm,← Finset.prod_mul_distrib]
    have hs (i : Fin m) : r i.succ * r i.succ = 1 := by
      simp [r,← sq,← sq_abs]
    simp only [hs,prod_const_one,mul_one]
  rw [trace_eval,trace_eval,det,det,he]
  refine (Matrix.det_mul_column r
    (Matrix.of fun i k => c k * A i k)).trans ?_
  rw [Matrix.det_mul_row c A,← mul_assoc,hp]

end Gaussian

end
end HeatKernel.FirstFoot
