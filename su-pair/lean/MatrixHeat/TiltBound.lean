/-
A global upper bound for the generator of a tilt. The explicit
constant depends only on the frame and is independent of the point,
the tilt and time.
-/
import MatrixHeat.Tilt

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

def directionCost (X : Mat n) := 1 + speedSq X + speedSq (X*X)

def frameCost (n : ℕ) := 1 + ∑ i, directionCost (canonical n i)

def growth (A : Mat n) := frameCost n * (1 + speedSq A)

theorem directionCost_pos (X : Mat n) : 0 < directionCost X :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (speedSq_nonneg _))
    (speedSq_nonneg _)

theorem frameCost_pos (n : ℕ) : 0 < frameCost n :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => (directionCost_pos _).le)

theorem project_bound (A : Mat n) (g : SU n) (X : Mat n) :
    (proj A (g.val*X))^2 + proj A (g.val*(X*X)) ≤ directionCost X * (1 + speedSq A) := by
  have hu : g.val ∈ unitary (Mat n) := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have h := cauchy A (g.val*X)
  have hh := cauchy A (g.val*(X*X))
  rw [speed_left hu] at h hh
  unfold directionCost
  nlinarith [sq_nonneg (proj A (g.val*(X*X)) - 1/2),
    speedSq_nonneg X,speedSq_nonneg (X*X),speedSq_nonneg A]

theorem tilt_bound (b : Fin n) (A : Mat n) (g : SU n) :
    rate (canonical_frame b) (tiltTest A) g ≤ growth A * tiltTest A g := by
  rw [rate,Frame.operator,Complex.re_sum,growth,frameCost,add_mul,add_mul,sum_mul,sum_mul]
  refine le_add_of_nonneg_of_le (mul_nonneg
    (mul_nonneg zero_le_one (add_nonneg zero_le_one (speedSq_nonneg _))) (tilt_pos _ _).le)
    (sum_le_sum fun i _ => ?_)
  change (square (fun M => (tilt A M:ℂ)) g.val (canonical n i)).re ≤ _
  rw [tilt_square,mul_comm (tilt A g.val)]
  exact mul_le_mul_of_nonneg_right (project_bound A g (canonical n i)) (tilt_pos _ _).le

end
end HeatKernel.FirstFoot.MatrixHeat
