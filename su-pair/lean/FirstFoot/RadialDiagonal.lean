/-
The product rule along the two-turn radial path.
-/
import FirstFoot.RadialColumn

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t : ℝ}

def outer (d r k : ℕ) (y t : ℝ) (σ : ℕ) (x : ℝ) (i : Fin (d+2)) (h : ℝ) :=
  (-1:ℝ)^i.val * unitTerm σ k (consecutive (d+2) i) t x ((1+h)*y) *
    inner (consecutive (d+2) ∘ i.succAbove) σ r t x h

theorem curve_sum (d r k : ℕ) (y t : ℝ) (σ : ℕ) (h x : ℝ) :
    curve d r k y t σ h x = ∑ i, outer d r k y t σ x i h := by
  rw [curve,pairDet,pairRows,split,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show -((h+(1+h)*y)*x) = -((1+h)*y*x) + -(h*x) by ring,exp_add]
  unfold outer unitTerm inner
  ring

theorem next_outer (d r k : ℕ) (y : ℝ) (ht : 0 < t) (σ : ℕ) (x h : ℝ) (i : Fin (d+2)) :
    HasDerivAt (outer d r k y t σ x i)
      (outer d (r+1) k y t σ x i h + y * outer d r (k+1) y t σ x i h) h := by
  have ha := (next_term σ k (consecutive (d+2) i) ht x ((1+h)*y)).comp h
    (((hasDerivAt_id' h).const_add 1).mul_const y)
  have hb := next_inner (consecutive (d+2) ∘ i.succAbove) σ r ht x h
  apply ((ha.const_mul ((-1:ℝ)^i.val)).fun_mul hb).congr_deriv
  simp only [Function.comp_apply,outer]
  ring

theorem curve_deriv (d r k : ℕ) (y : ℝ) (ht : 0 < t) (σ : ℕ) (x h : ℝ) :
    HasDerivAt (fun u => curve d r k y t σ u x)
      (curve d (r+1) k y t σ h x + y * curve d r (k+1) y t σ h x) h := by
  rw [curve_sum d (r+1),curve_sum d r (k+1),mul_sum,← sum_add_distrib]
  have hd := HasDerivAt.fun_sum (u := univ) (fun i _ => next_outer d r k y ht σ x h i)
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun u => curve_sum d r k y t σ u x

end Radial

end
end HeatKernel.FirstFoot
