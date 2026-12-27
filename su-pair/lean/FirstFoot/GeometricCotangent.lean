/-
Scalar identities for a regular pair. Angles are in turns and
both derivatives of a unitary eigenvalue bring a factor 2π.
-/
import FirstFoot.GeometricJet

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def drift (x y : ℝ) := cos (π*(x-y)) / (2*π*sin (π*(x-y)))

def fraction (x y : ℝ) := zeta x / (zeta y - zeta x)

theorem zeta_conj (x : ℝ) : conj (zeta x) * zeta x = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,zeta,norm_osc]
  simp

theorem distinct (x y : ℝ) (h : ¬ Lattice.wall (x-y)) : zeta y - zeta x ≠ 0 := by
  rw [sub_ne_zero,ne_comm,← sub_ne_zero,(half_pair _ _).1]
  have hs : sin (π*(x-y)) ≠ 0 := h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))) (Complex.ofReal_ne_zero.mpr hs)

theorem fraction_conj (x y : ℝ) (h : ¬ Lattice.wall (x-y)) :
    -conj (fraction x y) = zeta y / (zeta y - zeta x) := by
  have hd := distinct x y h
  rw [fraction,map_div₀,← neg_div]
  apply (div_eq_div_iff (fun he => hd (by
    simpa only [starRingEnd_self_apply,map_zero] using congrArg (starRingEnd ℂ) he)) hd).mpr
  rw [map_sub]
  linear_combination zeta_conj x - zeta_conj y

theorem drift_formula (x y : ℝ) (h : ¬ Lattice.wall (x-y)) :
    (zeta x + zeta y) / (zeta y - zeta x) = (drift x y:ℂ) * (2*π*I:ℂ) := by
  have hs : (sin (π*(x-y)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  rw [div_eq_iff (distinct x y h),← neg_sub (zeta x) (zeta y),
    (half_pair _ _).1,(half_pair _ _).2,drift,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end
end HeatKernel.FirstFoot.Geometric
