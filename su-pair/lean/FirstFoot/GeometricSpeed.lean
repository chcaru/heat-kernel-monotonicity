/-
Match the negative-trace metric to the speed used for competing
curves. The match holds along arbitrary group paths, not just on
diagonal exponentials.
-/
import FirstFoot.GeometricTangent
import FirstFoot.LengthIntegral

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Matrix

theorem speed_trace (X : Mat n) : speedSq X = (star X * X).trace.re := by
  rw [trace,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply,mul_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re]
  rfl

theorem speed_left {M : Mat n} (h : M ∈ unitary (Mat n)) (X : Mat n) :
    speedSq (M * X) = speedSq X := by
  rw [speed_trace,speed_trace,star_mul,← mul_assoc,mul_assoc (star X),h.1,mul_one]

theorem speed_right {M : Mat n} (h : M ∈ unitary (Mat n)) (X : Mat n) :
    speedSq (X * M) = speedSq X := by
  rw [speed_trace,speed_trace,star_mul,mul_assoc,trace_mul_comm (star M),← mul_assoc,
    mul_assoc _ M (star M),h.2,mul_one]

theorem Tangent.speed {X : Mat n} (h : Tangent X) (g : SU n) :
    speedSq (g.val * X) = pairing X X := by
  rw [speed_left (mem_specialUnitaryGroup_iff.mp g.property).1,speed_trace,h.1,neg_mul,trace_neg]
  rfl

end
end HeatKernel.FirstFoot.Geometric
