/-
Exact translation law of each Laurent coefficient and its turn score.
-/
import FirstFoot.SlopeBulk

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {t y : ℝ}

def level (m : ℕ) (t y : ℝ) (k : ℤ) :=
  deriv (fun u => log (Edge.coeff m t u k)) y

theorem translation (m : ℕ) (ht : 0 < t) (y x : ℝ) :
    (bank m m y 1).eval t (x+2*t) = exp ((m+1)*(x+t))*(bank m m y 1).eval t x := by
  rw [columns_period (columns m 1 m y) ht,mul_pow,← pow_mul,(Nat.even_mul_succ_self m).neg_one_pow,
    one_mul,← exp_nat_mul,Nat.cast_succ]

theorem period (m : ℕ) (ht : 0 < t) (y : ℝ) (k : ℤ) :
    Edge.coeff m t y k =
      exp ((2*(k+y)+(m+1))*t) * Edge.coeff m t y (k+↑(m+1:ℕ)) := by
  let a (j : ℤ) := exp ((2*(j+y)+(m+1))*t) * Edge.coeff m t y (j+↑(m+1:ℕ))
  suffices h : Edge.IsCoeff m t y a from congrFun ((Edge.coeff_spec m ht y).unique h) k
  intro x
  have he := ((Equiv.addRight (↑(m+1:ℕ):ℤ)).hasSum_iff.mpr
    (Edge.coeff_spec m ht y (x+2*t))).mul_left (exp (-((m+1)*(x+t))))
  rw [translation m ht,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at he
  refine he.congr_fun fun j => ?_
  simp only [a,Function.comp_apply,Equiv.coe_addRight,Int.cast_add,Int.cast_natCast,
    Nat.cast_succ,← mul_assoc,← exp_add]
  congr 2
  ring

theorem level_deriv (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (k : ℤ) :
    HasDerivAt (fun u => log (Edge.coeff m t u k)) (level m t y k) y := by
  have hd := (coefficients m 1 m ht 0).deriv (k-1) y
  have he : (fun u => (coefficients m 1 m ht 0).f u (k-1)) =
      fun u => Edge.coeff m t u k := by
    funext u
    simpa only [sub_add_cancel,middle] using (Edge.coeff_eq m ht u (k-1)).symm
  rw [he] at hd
  exact (hd.log (Edge.coeff_pos hm ht hy hu k).ne').differentiableAt.hasDerivAt

theorem level_period (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (k : ℤ) :
    level m t y (k+↑(m+1:ℕ)) = level m t y k - 2*t := by
  have hd := ((((hasDerivAt_id' y).const_add (k:ℝ)).const_mul 2).add_const (m+1:ℝ)).mul_const t
  have he := hd.fun_add (level_deriv hm ht hy hu (k+↑(m+1:ℕ)))
  have h := (level_deriv hm ht hy hu k).unique (he.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h0 h1
    rw [period m ht u k,Real.log_mul (exp_pos _).ne' (Edge.coeff_pos hm ht h0 h1 _).ne',
      Real.log_exp]))
  linarith only [h]

end SlopeLimit

end
end HeatKernel.FirstFoot
