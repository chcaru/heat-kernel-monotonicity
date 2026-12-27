/-
The confluent character at identity equals the signed dimension.
This checks the direction of the jets and the full factorial in the formula.
-/
import FirstFoot.WeylKernel

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

open Complex (I)

theorem jet_origin (m : Fin n → ℤ) :
    (jets (0 : Vec n) m).det = (2*π*I)^degree n * vandermonde m := by
  have h := Matrix.det_mul_row (fun i => (2*π*I)^(consecutive n i))
    ((Matrix.of fun i j => (m j:ℂ)^(consecutive n i)).transpose)
  rw [prod_pow_eq_pow_sum,degree_sum,Matrix.det_transpose] at h
  refine Eq.trans ?_ h
  congr 1
  ext i j
  have he : orders (0 : Vec n) = consecutive n := orders_const 0
  simp only [jets,Matrix.of_apply,he,Pi.zero_apply,osc_zero,mul_one,freq,
    Matrix.transpose_apply,mul_pow]

theorem normal_origin (n : ℕ) :
    normal (0 : Vec n) = factorials n * π^degree n := by
  have he : orders (0 : Vec n) = consecutive n := orders_const 0
  have hp : ∀ i : Fin n, (∏ j, if i < j then Lattice.factor (0-0) else 1) =
      π^(consecutive n i) := by
    intro i
    have hh : univ.filter (fun j => i < j) = Ioi i := by ext; simp
    rw [← prod_filter,hh,prod_const,sub_self,factor_zero,Fin.card_Ioi]
    rfl
  rw [normal,factors,Lattice.sine,he]
  simp only [Pi.zero_apply,hp,prod_pow_eq_pow_sum,degree_sum]
  congr 1
  rw [factorials,← Equiv.prod_comp (Fin.revPerm (n := n)) (fun i => (i.val.factorial:ℝ))]
  refine prod_congr rfl fun i _ => ?_
  simp [Fin.revPerm,consecutive]
  congr 1
  omega

theorem character_origin (m : Fin n → ℤ) : character 0 m = dimension m := by
  rw [character,jet_origin,normal_origin,dimension,Complex.ofReal_mul,Complex.ofReal_pow]
  have he : (2*π*I:ℂ)^degree n = (2*I)^degree n * (π:ℂ)^degree n := by
    rw [← mul_pow]; congr 1; ring
  rw [he]
  have hf : (factorials n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factorials_pos n).ne'
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hi : (2*I:ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp

end
end HeatKernel.FirstFoot.Weyl
