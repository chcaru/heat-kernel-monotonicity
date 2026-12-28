/-
The radial heat equation in smooth form on the walls.
-/
import ClassicalGroups.TraceCoordinates

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


namespace Family

def trace (F : Family n) (z : E n) :=
  (∑ i, D (column i) (F.G i) z) + ∑ i, ∑ j, pair F z i j

theorem pairs (F : Family n) (z : E n) :
    ∑ a : (Fin n × Fin n) × Bool,
      (if a.1.1 < a.1.2 then pair F z a.1.1 a.1.2 else 0) = ∑ i, ∑ j, pair F z i j := by
  let v := fun i j => if i < j then pair F z i j else 0
  have he (i j : Fin n) : pair F z i j = v i j + v j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [v,h,h.not_gt]
    · subst j; simp [v,pair]
    · simp [v,h,h.not_gt,pair_exchange F z i j]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  change (∑ i, ∑ j, v i j) + (∑ i, ∑ j, v i j) = _
  conv_rhs =>
    enter [2,i,2,j]
    rw [he i j]
  simp only [sum_add_distrib]
  exact congrArg ((∑ i, ∑ j, v i j) + ·) sum_comm

end Family

theorem heat_radial (hn : 3 ≤ n) (b : Fin n) (t : ℝ) (hz : Admissible z) :
    (2*π)^2 * D (clock n) (heat b t).val z = time t z.1 * (heat b t).trace z := by
  rw [time_diff,mul_left_comm,Family.trace,Fintype.sum_sum_type,mul_add,mul_sum,mul_sum]
  simp only [diag_Q,show ∀ a : (Fin n × Fin n) × Bool,
      (2*π)^2 * Q b t z (canonical n (.inr a)) =
        if a.1.1 < a.1.2 then pair (heat b t) z a.1.1 a.1.2 else 0 from
          fun a => off_Q hn b t hz _ _ _,Family.pairs]
end
end HeatKernel.FirstFoot.Branches
