/-
The endpoint derivatives obey the same scalar heat equations.
-/
import FirstFoot.GaussTime

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

def act (t x : ℝ) (M : ℕ → ℝ) (k : ℕ) :=
  k * M (k-1) - 2*t*M (k+1) + x*M k

def column (σ : ℕ) (y t x : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => moment σ k y t x
  | r+1 => act t x (column σ y t x r)

variable {t v : ℝ} {γ : ℝ → ℝ} (σ : ℕ) (y : ℝ)

theorem shift_space (ht : 0 < t) (x : ℝ) (r k : ℕ) :
    HasDerivAt (fun z => column σ y t z r k) (column σ y t x r (k+1)) x := by
  induction r generalizing k with
  | zero =>
    have hd := (moment_deriv σ k y ht x).comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
    refine hd.congr_deriv ?_
    rw [linear_apply,mul_zero,mul_one,zero_add]
    rfl
  | succ r ih =>
    refine ((((ih (k-1)).const_mul (k:ℝ)).fun_sub
      ((ih (k+1)).const_mul (2*t))).fun_add ((hasDerivAt_id' x).fun_mul (ih k))).congr_deriv ?_
    simp only [column,act]
    cases k <;> simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Nat.add_sub_cancel,Nat.reduceSub] <;> ring

theorem shift_path (ht : 0 < t) (h : HasDerivAt γ v t) (r k : ℕ) :
    HasDerivAt (fun s => column σ y s (γ s) r k)
      (-column σ y t (γ t) r (k+2)+v*column σ y t (γ t) r (k+1)) t := by
  induction r generalizing k with
  | zero =>
    have hd := (moment_deriv σ k y ht (γ t)).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk h)
    refine hd.congr_deriv ?_
    rw [linear_apply,mul_one,mul_comm _ v]
    rfl
  | succ r ih =>
    refine ((((ih (k-1)).const_mul (k:ℝ)).fun_sub
      (((hasDerivAt_id' t).const_mul 2).fun_mul (ih (k+1)))).fun_add
        (h.fun_mul (ih k))).congr_deriv ?_
    simp only [column,act]
    rw [show k+2-1 = k+1 by omega]
    cases k <;> simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,
      Nat.add_sub_cancel,Nat.reduceSub] <;> ring

end Gaussian

end
end HeatKernel.FirstFoot
