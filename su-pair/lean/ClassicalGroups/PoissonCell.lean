/-
Poisson summation on each translate, for a complex displacement. Both series converge absolutely.
-/
import ClassicalGroups.CentralLaw
import FirstFoot.DualPoisson

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

open Complex (I)

def displaced (t : ℝ) (z : ℂ) (k : ℤ) :=
  Complex.exp (-(t:ℂ) * ((k:ℂ) + z)^2)

def character (z : ℂ) (k : ℤ) := Complex.exp (Weyl.freq k * z)

def harmonic (t : ℝ) (z : ℂ) (k : ℤ) :=
  (exp (-(π^2/t)*(k:ℝ)^2) : ℂ) * character z k

theorem displaced_sum (ht : 0 < t) (z : ℂ) : Summable (displaced t z) := by
  apply Summable.of_norm
  refine ((Gaussian.atom_sum 0 0 z.re 0 ht).mul_left (exp (t*z.im^2))).congr fun k => ?_
  simp only [Gaussian.atom,Gaussian.wave,zero_mul,pow_zero,one_mul,mul_zero,add_zero,
    ← exp_add,displaced,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,sq,Complex.add_re,Complex.add_im,
    Complex.intCast_re,Complex.intCast_im]
  ring_nf

theorem harmonic_sum (ht : 0 < t) (z : ℂ) : Summable (harmonic t z) := by
  apply Summable.of_norm
  refine (Gaussian.atom_sum 0 0 0 (-2*π*z.im) (show 0 < π^2/t by positivity)).congr fun k => ?_
  simp only [Gaussian.atom,Gaussian.wave,zero_mul,pow_zero,one_mul,add_zero,harmonic,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),character,
    Complex.norm_exp,Weyl.freq,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,← exp_add]
  ring_nf

theorem character_norm (x : ℝ) (j : ℤ) : ‖character x j‖ = 1 := Weyl.norm_osc _ _

theorem harmonic_shift (t : ℝ) (z : ℂ) (x : ℝ) (j : ℤ) :
    harmonic t (z + x) j = harmonic t z j * character x j := by
  unfold harmonic character
  rw [mul_add,Complex.exp_add,mul_assoc]


theorem theta_cell (ht : 0 < t) (z : ℂ) :
    (√(t/π):ℂ) * ∑' k, displaced t z k = ∑' k, harmonic t z k := by
  let a := t/π
  let b := -(t:ℂ)*z/π
  have ha : 0 < a := div_pos ht pi_pos
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hs := Complex.tsum_exp_neg_quadratic (a := (a:ℂ)) (by rwa [Complex.ofReal_re]) b
  have he : ((a:ℂ)^(1/2 : ℂ)) = (√a:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le]
    norm_num
  have hq : (√a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have hx (k : ℤ) : displaced t z k =
      Complex.exp (-(t:ℂ)*z^2) *
      Complex.exp (-(π:ℂ) * a * (k:ℂ)^2 + 2 * π * b * k) := by
    rw [displaced,← Complex.exp_add]
    congr 1
    unfold a b
    push_cast
    field_simp
    ring
  rw [he] at hs
  simp_rw [hx]
  rw [tsum_mul_left,hs]
  change (√a:ℂ) * (_ * (1/(√a:ℂ) * _)) = _
  rw [mul_left_comm,← mul_assoc (√a:ℂ),mul_one_div_cancel hq,one_mul,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [harmonic,character,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold a b Weyl.freq
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring
end
end HeatKernel.FirstFoot.Winding
