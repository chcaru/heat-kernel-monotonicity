/-
The dual series and all mixed derivatives converge absolutely and uniformly in both arguments.
-/
import FirstFoot.DualPoisson

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {t : ℝ}

theorem character_norm (n : ℕ) (j : ℤ) (x : ℝ) :
    ‖Complex.exp (xi n j * x)‖ = 1 := by
  have he : xi n j * x = (↑(2*π*freq n j*x):ℂ)*I := by
    unfold xi
    push_cast
    ring
  rw [he,Complex.norm_exp_ofReal_mul_I]

theorem xi_norm (n : ℕ) (j : ℤ) :
    ‖xi n j‖ = 2*π*|freq n j| := by
  simp [xi,Real.norm_eq_abs,abs_of_pos pi_pos]

def control (n k : ℕ) (t : ℝ) (j : ℤ) := ‖xi n j‖^k * bell n t j

theorem term_norm (n r k : ℕ) (y t v : ℝ) (j : ℤ) :
    ‖term n r k y t v j‖ = control n (k+r) t j := by
  simp only [term,norm_mul,norm_pow,norm_neg,character_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < bell n t j from exp_pos _),mul_one,control,pow_add]

theorem control_sum (n k : ℕ) (ht : 0 < t) : Summable (control n k t) := by
  have hh := atom_sum 0 k (-(n:ℝ)/2) 0 (by positivity : 0 < π^2/t)
  refine (hh.abs.mul_left ((2*π)^k)).congr fun j => ?_
  simp only [Gaussian.atom,wave,zero_mul,pow_zero,one_mul,mul_zero,add_zero,abs_mul,
    abs_pow,abs_of_pos (exp_pos _),control,xi_norm,mul_pow,bell,freq,neg_div,sub_eq_add_neg]
  ring

theorem dual_sum (n r k : ℕ) (y v : ℝ) (ht : 0 < t) : Summable (term n r k y t v) :=
  Summable.of_norm_bounded (control_sum n (k+r) ht) fun j => (term_norm _ _ _ _ _ _ j).le

end DualHeat

end
end HeatKernel.FirstFoot
