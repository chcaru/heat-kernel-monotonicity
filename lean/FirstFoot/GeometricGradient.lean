/-
Compute the denominator derivative before pairing with the
inverse metric. No eigenvalue identities or radial formulas are
assumed.
-/
import FirstFoot.GeometricSine
import FirstFoot.GeometricProduct

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def diff (b i j : Fin n) (v : Vec n) : ℂ := (chart b v i:ℂ) - chart b v j

def field (b : Fin n) (x v : Vec n) :=
  ∑ i, ∑ j ∈ Ioi i, (drift (chart b x i) (chart b x j):ℂ) * diff b i j v

theorem den_direction (b : Fin n) (x v : Vec n) (h : Regular (chart b x)) :
    direction v (den b) x = den b x * (2 * (π:ℂ)^2) * field b x v := by
  let A := fun (i j : Fin n) (s : ℝ) =>
    factor ((chart b x i+s*chart b v i) - (chart b x j+s*chart b v j))
  let C := fun i j => 2 * (π:ℂ)^2 * (drift (chart b x i) (chart b x j):ℂ) * diff b i j v
  have hp := log_product univ (fun i s => ∏ j ∈ Ioi i, A i j s) (fun i => ∑ j ∈ Ioi i, C i j)
    (fun i _ => log_product (Ioi i) (A i) (C i) fun j hj =>
      factor_deriv _ _ _ _ (h i j (mem_Ioi.mp hj)))
  have he : (fun s : ℝ => den b (s • v + x)) = fun s => ∏ i, ∏ j ∈ Ioi i, A i j s := by
    funext s
    rw [den,sine_formula (chart_sum b _),chart_line]
    rfl
  have hd := along ((den_smooth b).of_le (by norm_num)) v x 0
  rw [he,zero_smul,zero_add] at hd
  have hz := congrFun he 0
  simp only [zero_smul,zero_add] at hz
  rw [hd.unique hp,← hz,field,mul_assoc]
  simp only [C,mul_assoc,mul_sum]

theorem diff_unit (b i j k : Fin n) :
    diff b i j (unit k) =
      ((if k = i then 1 else 0) - (if k = j then 1 else 0)) -
        ((if i = b then 1 else 0) - (if j = b then 1 else 0)) := by
  have hs : ∑ l, unit k l = 1 := by simp [unit]
  have he (l : Fin n) : unit k l = if k = l then 1 else 0 := by
    simp [unit,Pi.single_apply,eq_comm]
  simp only [diff,chart,hs]
  simp only [he,Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_one,
    Complex.ofReal_zero]
  ring

theorem diff_ones (b i j : Fin n) :
    diff b i j 1 = -(n:ℂ) * ((if i = b then 1 else 0) - (if j = b then 1 else 0)) := by
  simp only [diff,chart,Pi.one_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Complex.ofReal_sub,Complex.ofReal_one,apply_ite Complex.ofReal,
    Complex.ofReal_natCast,Complex.ofReal_zero]
  split_ifs <;> ring

end
end HeatKernel.FirstFoot.Geometric
