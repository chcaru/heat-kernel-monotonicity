/-
Sharp on-diagonal asymptotic for normalized Haar measure. The
exponent of the square root of time is the real dimension n²−1.
-/
import MatrixHeat.LiftSum
import FirstFoot.GeometricCriterion

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Lattice (wrap)

variable {n : ℕ} {u : Vec n} {t : ℝ}

def leadingConstant (n : ℕ) : ℝ :=
  √n * (√π)^(n-1) / (factorials n * 2^degree n)

theorem leading_pos (hn : 0 < n) : 0 < leadingConstant n := by
  have := factorials_pos n
  unfold leadingConstant
  positivity

theorem dimension_count (n : ℕ) : n^2 - 1 = (n-1) + 2 * degree n := by
  rw [degree,← sum_range_id, Nat.mul_comm 2, sum_range_id_mul_two]
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.add_sub_cancel]
    have he : (n+1)^2 = n + (n+1)*n + 1 := by ring
    omega

theorem scale_product (hn : 0 < n) (ht : 0 < t) :
    Turns.scale n (π^2/t) * leadingConstant n * π^degree n =
      (√t)^(n^2-1) * exp (-t * rhoSq n) := by
  have ha : π/(π^2/t) = t/π := by field_simp
  have hb : 2*π/(π^2/t) = 2*t/π := by field_simp
  have hc : -π^2*n*((n:ℝ)^2-1)/(12*(π^2/t)) = -t * rhoSq n := by
    rw [rhoSq]
    field_simp
  have hf := (factorials_pos n).ne'
  rw [Turns.scale,leadingConstant,ha,hb,hc,dimension_count,pow_add,pow_mul,
    Real.sq_sqrt ht.le,Real.sqrt_div ht.le,div_pow,div_pow,mul_pow]
  change factorials n / √n * ((√t)^(n-1)/(√π)^(n-1)) *
      (2^degree n * t^degree n / π^degree n) * exp _ * _ * _ = _
  field_simp

theorem diagonal_identity (hn : 0 < n) (ht : 0 < t) :
    (√t)^(n^2-1) * density t (1 : SU n) =
      leadingConstant n * (π^degree n * wrap (π^2/t) (0:Vec n)) * exp (t*rhoSq n) := by
  have hu : Coordinates (1 : SU n).val 0 :=
    ⟨by simp,1,by change (1:Mat n) * 1 = 1 * point 0; rw [point_zero]⟩
  have hs := (Turns.scale_pos (n := n) hn (show 0 < π^2/t by positivity)).ne'
  rw [density_eq hn ht,Turns.value_eq _ _ hu]
  have he := scale_product hn ht
  rw [neg_mul,exp_neg] at he
  have hz := exp_pos (t*rhoSq n)
  field_simp at he
  field_simp
  linear_combination -wrap (π^2/t) (0:Vec n) * he

theorem diagonal_limit (hn : 0 < n) :
    Tendsto (fun t => (√t)^(n^2-1) * density t (1 : SU n)) (𝓝[>] 0)
      (𝓝 (leadingConstant n)) := by
  have ht : Tendsto (fun t => π^2/t) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  have hc : Continuous (fun t : ℝ => exp (t * rhoSq n)) := by fun_prop
  have hl := ((((wrap_limit n).comp ht).const_mul (π^degree n)).const_mul
    (leadingConstant n)).mul (hc.continuousAt.continuousWithinAt :
      Tendsto (fun t => exp (t * rhoSq n)) (𝓝[>] 0) _)
  simp only [mul_inv_cancel₀ (pow_ne_zero _ pi_ne_zero),mul_one,zero_mul,exp_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (diagonal_identity hn hs).symm

end
end HeatKernel.FirstFoot.MatrixHeat
