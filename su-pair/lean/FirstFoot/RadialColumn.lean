/-
Turn differentiation removes the spatial exponential before raising the order.
-/
import FirstFoot.RadialSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ} {t : ℝ}

def unitTerm (σ r j : ℕ) (t x h : ℝ) := exp (-(h*x))*pureColumn σ h t x r j

theorem next_term (σ r j : ℕ) (ht : 0 < t) (x h : ℝ) :
    HasDerivAt (unitTerm σ r j t x) (unitTerm σ (r+1) j t x h) h := by
  induction r generalizing j with
  | zero =>
    have he := ((((hasDerivAt_id' h).mul_const x).neg).exp).fun_mul
      (moment_turn σ j ht h x)
    apply he.congr_deriv
    simp only [unitTerm,pureColumn,lowering,LinearMap.coe_mk,AddHom.coe_mk,Pi.neg_apply,act]
    ring
  | succ r ih =>
    have he := ((ih (j-1)).const_mul (j:ℝ)).fun_sub ((ih (j+1)).const_mul (2*t))
    refine (he.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with v
      simp [unitTerm,pureColumn,lowering,act]
      ring
    simp [unitTerm,pureColumn,lowering,act]
    ring

def inner (w : Orders (d+1)) (σ r : ℕ) (t x h : ℝ) :=
  exp (-(h*x))*sample w (join (pureColumn σ h t x r) (core d σ t x))

theorem inner_formula (w : Orders (d+1)) (σ r : ℕ) (t x h : ℝ) :
    inner w σ r t x h = ∑ i, (-1:ℝ)^i.val * unitTerm σ r (w i) t x h *
      sample (w ∘ i.succAbove) (core d σ t x) := by
  rw [inner,split,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold unitTerm
  ring

theorem next_inner (w : Orders (d+1)) (σ r : ℕ) (ht : 0 < t) (x h : ℝ) :
    HasDerivAt (inner w σ r t x) (inner w σ (r+1) t x h) h := by
  have he := HasDerivAt.fun_sum (u := univ) (fun i _ =>
    ((next_term σ r (w i) ht x h).const_mul ((-1:ℝ)^i.val)).mul_const
      (sample (w ∘ i.succAbove) (core d σ t x)))
  rw [inner_formula]
  exact he.congr_of_eventuallyEq (Eventually.of_forall (inner_formula w σ r t x))

end Radial

end
end HeatKernel.FirstFoot
