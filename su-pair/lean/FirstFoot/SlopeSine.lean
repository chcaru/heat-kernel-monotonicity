/-
The limiting logarithmic derivative is exactly the derivative of the sine power.
-/
import FirstFoot.SlopeMoment

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {x : ℕ → ℂ} {y : ℝ}

def offset (m : ℕ) (y : ℝ) := m*(cos (π*y)*π / sin (π*y))

theorem halves (y : ℝ) :
    (sin (π*y):ℂ) * Complex.exp (↑(π*y:ℝ) * I) = (1-rotor y)*I/2 ∧
    (cos (π*y):ℂ) * Complex.exp (↑(π*y:ℝ) * I) = (rotor y+1)/2 := by
  let a := (↑(π*y:ℝ):ℂ) * I
  have he : Complex.exp a * Complex.exp a = rotor y := by
    rw [← Complex.exp_add,rotor]
    congr 1
    unfold a DualHeat.jump
    push_cast
    ring
  have hn : Complex.exp (-a) * Complex.exp a = 1 := by rw [← Complex.exp_add,neg_add_cancel,
    Complex.exp_zero]
  rw [Complex.ofReal_sin,Complex.ofReal_cos,Complex.sin,Complex.cos,neg_mul]
  constructor
  · change (Complex.exp (-a) - Complex.exp a) * I / 2 * Complex.exp a = _
    rw [div_mul_eq_mul_div,mul_right_comm,sub_mul,hn,he]
  · change (Complex.exp a + Complex.exp (-a)) / 2 * Complex.exp a = _
    rw [div_mul_eq_mul_div,add_mul,hn,he]

theorem offset_eq (m : ℕ) (hy : 0 < y) (hu : y < 1) :
    (1-rotor y)*(offset m y:ℂ) = (1-rotor y)*xi m 0 - rotor y*m*DualHeat.jump := by
  have hs := Complex.ofReal_ne_zero.mpr (Mixed.sine hy hu).ne'
  obtain ⟨h₁,h₂⟩ := halves y
  unfold offset
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_div,Complex.ofReal_mul,
    ← mul_div_assoc,← mul_div_assoc,div_eq_iff hs]
  apply mul_right_cancel₀ (Complex.exp_ne_zero (↑(π*y:ℝ) * I))
  rw [mul_assoc _ (sin (π*y):ℂ),h₁,← mul_assoc (1-rotor y) (m:ℂ),
    mul_assoc _ ((cos (π*y):ℂ)*π),mul_right_comm (cos (π*y):ℂ),h₂]
  simp only [xi,freq,Int.cast_zero,zero_sub,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_ofNat,DualHeat.jump]
  linear_combination ((1-rotor y)*(rotor y+1)*(m:ℂ)*π/2) * Complex.I_sq

theorem first_ratio (h : Vanish m (m+1) x 0 m) (hy : 0 < y) (hu : y < 1) :
    momentAt m (m+1) x y 1 = (offset m y:ℂ)*momentAt m (m+1) x y 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (rotor_ne hy hu).symm)
  rw [moment_pair h,← offset_eq m hy hu,mul_assoc]

end SlopeLimit

end
end HeatKernel.FirstFoot
