/-
An absolutely summable common error for all starts and velocities in the cube.
-/
import ClassicalGroups.TraceVelocity

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

open Classical in
def ground (hn : 0 < n) (u v : Vec n) (l : Label n) :=
  if l ∈ low hn then n*rise u v else 0

theorem principal_sum (hn : 3 ≤ n) (u v : Vec n) :
    HasSum (ground (by omega : 0 < n) u v) (n.factorial*(2*n*rise u v)) := by
  classical
  have h0 : 0 < n := by omega
  have hs : ∑ l ∈ low h0, ground h0 u v l = ∑ _ ∈ low h0, (n:ℝ)*rise u v :=
    sum_congr rfl fun l hl => by rw [ground,if_pos hl]
  rw [sum_const,low_size hn,nsmul_eq_mul,Nat.cast_add] at hs
  have he : (n.factorial:ℝ)*(2*n*rise u v) = ∑ l ∈ low h0, ground h0 u v l := by
    rw [hs];ring
  rw [he]
  exact hasSum_sum_of_ne_finset_zero (fun _ h => if_neg h)

theorem velocity_step (hn : 0 < n) (h : Pair u v) (l : Label n) (t : ℝ) :
    velocity t u v l = exp (-(t-1)*casimir l.val)*velocity 1 u v l := by
  have he : simple t u v l = fun x => exp (-(t-1)*casimir l.val)*simple 1 u v l x := by
    funext x
    simp only [simple,summand,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [mul_left_comm,← exp_add,show -(t-1)*casimir l.val + -1*casimir l.val =
      -t*casimir l.val by ring]
  rw [velocity,he,deriv_const_mul _ (simple_deriv hn h 1 l).differentiableAt]
  rfl

def extra (w : Label n → ℝ) (t : ℝ) (l : Label n) :=
  if first n < casimir l.val then
    exp (-(t-1)*(casimir l.val-first n))*exp (first n)*w l
  else 0

theorem cost_excess (hn : 3 ≤ n) (h : Pair u v) (ht : 0 < t) (l : Label n)
    {w : Label n → ℝ} (hw : |velocity 1 u v l| ≤ w l) :
    |exp (t*first n)*velocity t u v l-ground (by omega : 0 < n) u v l| ≤ extra w t l := by
  classical
  have hp := (abs_nonneg _).trans hw
  rw [ground,extra]
  split_ifs with hl he he
  · rw [low_velocity hn h ht hl,sub_self,abs_zero]
    positivity
  · rw [low_velocity hn h ht hl,sub_self,abs_zero]
  · rw [sub_zero,velocity_step (by omega) h l t,← mul_assoc,abs_mul,abs_of_pos (by positivity),
      ← exp_add,← exp_add,show t*first n+ -(t-1)*casimir l.val =
        -(t-1)*(casimir l.val-first n)+first n by ring]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  rw [above_low hn h ht hl (le_of_not_gt he),mul_zero,sub_zero,abs_zero]
end
end HeatKernel.FirstFoot.Spectral
