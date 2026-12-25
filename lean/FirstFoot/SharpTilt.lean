/-
Restore the winding expansion at every positive real tilt.
-/
import FirstFoot.SharpTangent

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

open RayCount Sampling

variable {m : ℕ} {t y : ℝ}

def mass (m : ℕ) (t y v : ℝ) (k : ℤ) :=
  exp ((y^2+k*v)*t) * Edge.coeff m t y k

theorem mass_sum (m : ℕ) (ht : 0 < t) (y v : ℝ) :
    HasSum (mass m t y v) (value m y v t) := by
  rw [value,Mixed.stripped_zero]
  refine ((Edge.coeff_spec m ht y (v*t)).mul_left _).congr_fun fun k => ?_
  rw [mass,← mul_assoc,← exp_add,Terminal.cost]
  congr 2
  ring

theorem level_sum (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (v : ℝ) :
    HasSum (fun k => SlopeLimit.level m t y k * mass m t y v k)
      (exp (t*Terminal.cost v y)*Mixed.stripped m m y t (v*t) 1) := by
  rw [Mixed.byTime_value _ _ _ 0 _ _ ht,Mixed.byTime_change _ _ _ _ ht,
    Wronskians.value,series_real,Complex.ofReal_re,sub_zero]
  have hs := ((coefficients m 1 m ht 0).bound_d.rapid y (v*t)).hasSum
  refine (Equiv.addRight (1:ℤ)).hasSum_iff.mp
    (((hs.mul_left (exp ((y+1)*(v*t)))).mul_left _).congr_fun fun j => ?_)
  have hd := (coefficients m 1 m ht 0).deriv j y
  have he : (fun z => (coefficients m 1 m ht 0).f z j) =
      fun z => Edge.coeff m t z (j+1) := by
    funext z
    exact (Edge.coeff_eq m ht z j).symm
  rw [he] at hd
  have hp := (Edge.coeff_pos hm ht hy hu (j+1)).ne'
  have hc := (SlopeLimit.level_deriv hm ht hy hu (j+1)).unique (hd.log hp)
  rw [Function.comp_apply,Equiv.coe_addRight,mass,hc,mul_left_comm (_ / _),
    div_mul_cancel₀ _ hp,stretch,← mul_assoc,← mul_assoc,← exp_add,← exp_add,
    Terminal.cost,Int.cast_add,Int.cast_one]
  congr 2
  ring

def shift (m : ℕ) (t y : ℝ) (k : ℤ) :=
  SlopeLimit.level m t y k - SlopeLimit.level m t y 1

def centered (m : ℕ) (y v t : ℝ) :=
  tangent m y v t - (2*t*y + Mixed.score m y t) * value m y v t

theorem centered_sum (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (v : ℝ) :
    HasSum (fun k => shift m t y k * mass m t y v k) (centered m y v t) := by
  rw [centered,tangent,add_mul,add_comm (2*t*y*_ : ℝ),add_sub_add_right_eq_sub]
  refine ((level_sum hm ht hy hu v).sub ((mass_sum m ht y v).mul_left (Mixed.score m y t))).congr_fun fun k => ?_
  rw [shift,sub_mul]
  rfl

end Sharp

end
end HeatKernel.FirstFoot
