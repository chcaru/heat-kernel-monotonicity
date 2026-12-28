/-
Curvatures of the ordinary determinant and the bilinear relation on neighboring sizes.
-/
import ClassicalGroups.HalfRatio

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem H_eq (ht : 0 < t) (n : ℕ) (s : ℝ) : H n t s = exp (L n t s) :=
  (exp_log (H_pos n ht s)).symm

theorem ratio_identity (hn : 0 < n) (ht : 0 < t) :
    fraction n t = opposite n t * ratio n t^2 * ratio (n-1) t * ratio (n+1) t := by
  cases n with
  | zero => omega
  | succ n =>
    have ha : H n t (-(1/2)) = H n t (1/2) := by
      rw [H_eq ht,H_eq ht _ (1/2),even_L ht]
    have hb : H (n+2) t (1/2+1/2) = H (n+2) t 0 := by
      obtain ⟨F⟩ := factors (show 0 < n+2 by omega) ht
      rw [H_eq ht,H_eq ht _ 0,F.even _ 0 (by rw [P_add,P_half,P_zero];norm_num)]
    simp only [fraction,opposite,toda ht n,sub_self,zero_sub,zero_add,ha,hb,Nat.add_sub_cancel,
      ratio]
    have := H_pos (n+1) ht (1/2)
    have := H_pos n ht 0
    have := H_pos (n+2) ht 0
    field_simp

theorem ordinary (ht : 0 < t) (n : ℕ) :
    realE n 0 t = fun x => normalization n t * exp (L n t x) := by
  ext x
  rw [realE,E_eq _ ht,H_eq ht]
  rfl

theorem ordinary_zero (ht : 0 < t) (n : ℕ) : realE n 0 t 0 = standard n t := by
  rw [ordinary ht,standard,H_eq ht]

theorem ordinary_half (ht : 0 < t) (n : ℕ) :
    realE n 0 t (1/2) = standard n t * ratio n t := by
  rw [ordinary ht,standard,ratio]
  simp only [← H_eq ht]
  have := H_pos n ht 0
  field_simp

theorem ordinary_first (b : Fin n) (ht : 0 < t) (hs : s = 0 ∨ s = 1/2) :
    deriv (realE n 0 t) s = 0 := by
  rw [(first_series b ht (by decide : 0 ≤ 1) s).deriv]
  rw [← tsum_zero (α := ℝ) (β := ℤ)]
  apply tsum_congr
  intro k
  rcases hs with rfl|rfl
  · simp
  rw [show speed k*(1/2) = (k:ℝ)*π by unfold speed;ring,sin_int_mul_pi,mul_zero]

theorem ordinary_second (b : Fin n) (ht : 0 < t) (hs : s = 0 ∨ s = 1/2) :
    deriv (deriv (realE n 0 t)) s = realE n 0 t s * (4*t^2*R n t s-2*n*t) := by
  have hf : ContDiff ℝ ∞ (realE n 0 t) := by
    rw [ordinary ht];exact contDiff_const.mul (log_smooth n ht).exp
  have he : deriv (realE n 0 t) = fun s => realE n 0 t s * deriv (L n t) s := by
    rw [ordinary ht]
    ext x
    rw [((((log_smooth n ht).differentiable (by simp)) x).hasDerivAt.exp.const_mul _).deriv]
    ring
  conv_lhs => arg 1;rw [he]
  rw [deriv_fun_mul (hf.differentiable (by simp) s) ((ds (log_smooth n ht)).differentiable
    (by simp) s),ordinary_first b ht hs,L_second ht,zero_mul,zero_add]
end
end HeatKernel.FirstFoot.Ensemble
