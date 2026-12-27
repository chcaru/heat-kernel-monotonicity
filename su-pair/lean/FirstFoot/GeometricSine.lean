/-
Product formula for the ordinary denominator and its directional
logarithmic derivative on the regular set.
-/
import FirstFoot.GeometricPlane
import FirstFoot.GeometricCotangent

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def Regular (u : Vec n) : Prop := ∀ i j, i < j → ¬ Lattice.wall (u i-u j)

def factor (d : ℝ) : ℂ := 2 * I * (sin (π*d):ℂ)

theorem pair_formula (x y : ℝ) :
    zeta x - zeta y = half x * half y * factor (x-y) := by
  rw [(half_pair x y).1,factor]
  ring

theorem sine_formula (hu : ∑ i, u i = 0) :
    Weyl.delta u = ∏ i, ∏ j ∈ Ioi i, factor (u i-u j) := by
  have hp : (∏ i, half (u i)) = 1 := by
    simp only [half,← Complex.exp_sum,← mul_sum,← Complex.ofReal_sum,hu,
      Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have hd : (nodes u).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    simp only [nodes,Matrix.of_apply]
    exact prod_eq_zero (mem_Ioi.mpr hij) (sub_self _)
  rw [← nodes_det,Matrix.det_of_lowerTriangular _ hd]
  simp only [nodes,Matrix.of_apply,pair_formula,prod_mul_distrib]
  have hpairs := phase_pairs (fun i => half (u i))
  simp only [prod_mul_distrib] at hpairs
  rw [hpairs,hp,one_pow,one_mul]

theorem regular_of_ne (hd : Weyl.delta u ≠ 0) : Regular u := by
  intro i j h hw
  exact hd (alternant_wall h hw _)

theorem log_product {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ → ℂ) (c : ι → ℂ)
    (h : ∀ i ∈ S, HasDerivAt (f i) (f i 0 * c i) 0) :
    HasDerivAt (fun s => ∏ i ∈ S, f i s) ((∏ i ∈ S, f i 0) * ∑ i ∈ S, c i) 0 := by
  refine (HasDerivAt.fun_finsetProd h).congr_deriv ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_eq_mul,← mul_assoc,prod_erase_mul _ _ hi]

theorem factor_deriv (x y a b : ℝ) (h : ¬ Lattice.wall (x-y)) :
    HasDerivAt (fun r : ℝ => factor ((x+r*a)-(y+r*b)))
      (factor ((x+0*a)-(y+0*b)) * (2*(π:ℂ)^2 * drift x y * ((a:ℂ)-b))) 0 := by
  have hx := ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add x
  have hy := ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add y
  have he := ((((hx.fun_sub hy).const_mul π).sin.ofReal_comp).const_mul (2*I))
  refine he.congr_deriv ?_
  have hs : (sin (π*(x-y)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  simp only [factor,drift,zero_mul,add_zero,one_mul,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  field_simp

end
end HeatKernel.FirstFoot.Geometric
