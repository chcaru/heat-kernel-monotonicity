/-
Changing the coefficient origin, ray sign and real tilt.
-/
import FirstFoot.GaussExpand

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {f : Curve}

theorem Tame.sign (h : Tame f) (σ : ℕ) : Tame (fun y => signed σ (f y)) := by
  intro R x
  obtain ⟨u,hu,he⟩ := h R x
  refine ⟨u,hu,fun j y hy => ?_⟩
  simpa only [stretch,signed,Real.norm_eq_abs,abs_mul,wave_abs,one_mul] using he j y hy

def recenter (c : ℝ) (a : Coeff) : Coeff := fun j => exp (j*c)*a (j+1)

theorem recenter_tilt (c x : ℝ) (a : Coeff) (j : ℤ) :
    stretch x (recenter c a) j = exp (-(x+c))*stretch (x+c) a (j+1) := by
  rw [stretch,recenter,stretch,← mul_assoc,← mul_assoc,← exp_add,← exp_add,Int.cast_add,Int.cast_one]
  congr 2
  ring

theorem Tame.recenter (h : Tame f) (c : ℝ) : Tame (fun y => recenter c (f y)) := by
  intro R x
  obtain ⟨u,hu,he⟩ := h R (x+c)
  have hs : Summable (fun i => u (i+1)) := (Equiv.addRight (1:ℤ)).summable_iff.mpr hu
  refine ⟨_,hs.mul_left ‖exp (-(x+c))‖,fun j y hy => ?_⟩
  rw [recenter_tilt,norm_mul]
  exact mul_le_mul_of_nonneg_left (he _ y hy) (norm_nonneg _)

def Series.sign (A : Series) (σ : ℕ) : Series where
  f y := signed σ (A.f y)
  d y := signed σ (A.d y)
  bound := A.bound.sign σ
  bound_d := A.bound_d.sign σ
  deriv j y := (A.deriv j y).const_mul _

def Series.center (A : Series) (c : ℝ) : Series where
  f y := recenter c (A.f y)
  d y := recenter c (A.d y)
  bound := A.bound.recenter c
  bound_d := A.bound_d.recenter c
  deriv j y := (A.deriv (j+1) y).const_mul _

theorem recenter_value (a : Coeff) (c x : ℝ) :
    value c (recenter c a) x = exp (-x)*value 0 a x := by
  simp only [Wronskians.value,series_real,Complex.ofReal_re,sub_zero,totalSum]
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq (stretch x a),← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [recenter_tilt,sub_add_cancel]
  rfl

theorem value_scale (a : ℝ) (f : Coeff) (c x : ℝ) : value c (a • f) x = a*value c f x := by
  rw [Wronskians.value,series_scale,Complex.re_ofReal_mul]
  rfl

end Gaussian

end
end HeatKernel.FirstFoot
