/-
Unit mass, point-source initial data on every character and the
heat evolution of every character moment. All integrals use the
explicit determinant-one torus and Weyl integration weight.
-/
import FirstFoot.WeylMoment
import FirstFoot.WeylTrivial

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

theorem mass (b : Fin n) (ht : 0 < t) :
    (∫ x, density t (groupPoint b x) * ‖delta (chart b x)‖^2 ∂cube n) /
      (n.factorial:ℝ) = 1 := by
  have hn : 0 < n := by have := b.isLt; omega
  have he := moment_eq b ht (staircase n)
  simp only [moment,paired,character_trivial (chart_sum _ _),map_one,mul_one,
    weight,dimension_trivial,casimir_trivial hn,mul_zero,exp_zero,
    Complex.ofReal_one] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one]
  exact he

theorem moment_initial (b : Fin n) (p : Fin n → ℤ) :
    Tendsto (moment b p) (𝓝[>] 0) (𝓝 (character 0 p)) := by
  have hc : Continuous (fun s => weight s p) := by unfold weight; fun_prop
  have hz : character 0 p = weight 0 p := by simp [character_origin,weight]
  rw [hz]
  refine (hc.continuousAt.continuousWithinAt :
    Tendsto (fun s => weight s p) (𝓝[>] 0) _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (moment_eq b hs p).symm

theorem moment_heat (b : Fin n) (ht : 0 < t) (p : Fin n → ℤ) :
    HasDerivAt (moment b p) (-(casimir p:ℂ) * moment b p t) t := by
  have he := (((hasDerivAt_id' t).neg.mul_const (casimir p)).exp.ofReal_comp).const_mul
    (dimension p)
  refine (he.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact moment_eq b hs p
  · rw [moment_eq b ht,weight,Pi.neg_apply]
    push_cast
    ring

theorem moment_semigroup (b : Fin n) {s : ℝ} (ht : 0 < t) (hs : 0 < s) (p : Fin n → ℤ) :
    dimension p * moment b p (s+t) = moment b p s * moment b p t := by
  rw [moment_eq b (add_pos hs ht),moment_eq b hs,moment_eq b ht]
  simp only [weight,neg_add,add_mul,exp_add,Complex.ofReal_mul]
  ring

end
end HeatKernel.FirstFoot.Weyl
