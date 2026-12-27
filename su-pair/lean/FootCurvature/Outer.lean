/-
Laplace expansion in the exceptional column. The cofactor sum
reduces to a difference of two powers at the nearest lift.
-/
import FootCurvature.Inner

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Radial Sharp

variable {d r : ℕ} {y v : ℝ}

def normalized (d r k : ℕ) (y v t x : ℝ) :=
  exp (t*y^2) * (t⁻¹)^(r+k) * curve d r k y t (d+1) 0 (v*t+x)

theorem normalized_sum (d r k : ℕ) (y v t x : ℝ) :
    normalized d r k y v t x =
      ∑ i : Fin (d+2), (-1:ℝ)^i.val *
        row (d+1) y v k (consecutive (d+2) i) t x *
          ((t⁻¹)^r * bordered (consecutive (d+2) ∘ i.succAbove) (d+1) t (v*t+x)
            (pureColumn (d+1) 0 t (v*t+x) r)) := by
  rw [normalized,curve_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : exp (t*Terminal.cost v y-y*x) = exp (t*y^2) * exp (-(y*(v*t+x))) := by
    rw [← exp_add,Terminal.cost]
    congr 1
    ring
  simp only [outer,unitTerm,Radial.inner,add_zero,one_mul,zero_mul,neg_zero,exp_zero,
    row,he,bordered,LinearMap.coe_mk,AddHom.coe_mk,pow_add]
  ring

def target (d r k : ℕ) (y : ℝ) :=
  amplitude (d+1) r * ((-2*y)^k * (y^(d+1)-y^d)) * Terminal.profile (consecutive d)

theorem normalized_response (k : ℕ) (hv' : v < 1) (hy : 0 < y) (hu : y < v)
    (hd : 0 < d) (hr : d ≤ r) (hr' : r ≤ d+2) :
    Response (1-v) 0 (normalized d r k y v) 0 (target d r k y) := by
  let w := consecutive (d+2)
  have h (j : Fin (d+2)) :=
    ((other_response (d+1) (w j) k hv' hy hu).smul ((-1:ℝ)^j.val)).mul
      (inner_response (d+1) (hy.trans hu) hv' (w ∘ j.succAbove) hd hr hr') (sub_pos.mpr hv')
  have hh := Response.sum univ h
  simp only [w,mul_zero,zero_add,sum_const_zero] at hh
  have he : normalized d r k y v = _ := funext fun t => funext fun x => normalized_sum d r k y v t x
  rw [he]
  convert hh using 1
  have hz := head_next d (fun i => y^i)
  rw [target,show amplitude (d+1) r * ((-2*y)^k * (y^(d+1)-y^d)) *
    Terminal.profile (consecutive d) = amplitude (d+1) r * (-2*y)^k *
    ((y^(d+1)-y^d) * Terminal.profile (consecutive d)) by ring,← hz,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end HeatKernel.FirstFoot.FootCurvature
