/-
The finite odds ratio becomes increasing under a fixed exponential tilt.
-/
import ClassicalGroups.WindCost

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Middle.Travel
noncomputable section

open ThetaRows Winding RayCount

variable {n : ℕ} {T t : ℝ} (a : Travel n)


def cost (T : ℝ) (i : ℕ) := if i%2 = 0 then a.loss T (i/2) else 0

theorem cost_sum (T : ℝ) (m : ℕ) :
    ∑ i ∈ range (2*m), a.cost T i*a.shifted T i =
      exp (2*T)* ∑ i ∈ range m, a.loss T i * a.price T i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    have h : a.cost T (2*m+1) = 0 := if_neg (by omega)
    have h' : a.cost T (2*m) = a.loss T m := by simp [cost]
    rw [h,h',zero_mul,add_zero,shifted,a.even]; ring

theorem shifted_slope (ht : 0 < T) (i : ℕ) :
    ∃ v, HasDerivAt (fun t => a.shifted t i) v T ∧ -(a.cost T i) * a.shifted T i ≤ v := by
  have he : HasDerivAt (fun t => exp (2*t)) (exp (2*T)*2) T := by
    simpa using ((hasDerivAt_id' T).const_mul 2).exp
  have h := (a.path.velocity ↑(i/2:ℕ) T ht)
  have hp : HasDerivAt (fun t => a.price t (i/2)) (a.price T (i/2) * -a.path.v T ↑(i/2:ℕ)) T :=
    h.neg.exp
  have hq := a.price_pos T (i/2)
  by_cases hi : i%2=0
  · simp only [cost,shifted,odds,if_pos hi]
    refine ⟨_,he.fun_mul hp,?_⟩
    have h' : 0 ≤ 2 + a.loss T (i/2) - a.path.v T ↑(i/2:ℕ) := by
      unfold loss; linarith [le_max_left (a.path.v T ↑(i/2:ℕ)-2) 0]
    linarith only [mul_nonneg h' (mul_pos (exp_pos (2*T)) hq).le]
  simp only [cost,shifted,odds,if_neg hi,neg_zero,zero_mul]
  refine ⟨_,he.fun_mul (hp.inv hq.ne'),?_⟩
  have hv := a.vpos ht (i/2)
  simp only [mul_neg,neg_neg]
  positivity

theorem ratio_nonneg (ht : 0 < T) (he : exp (-2*T)*n ≤ 1/8) {m : ℕ} (hm : 0 < m) :
    ∃ d : ℝ, HasDerivAt (a.oddsRatio m) d T ∧ 0 ≤ d := by
  choose v hd hv using a.shifted_slope ht
  refine ratio_slope (fun i => (mul_pos (exp_pos _) (a.odds_pos _ _)).le) hd
    (fun i => ?_) hv (a.middle_pos ht m) ?_
  · unfold cost loss;split;exact le_max_right _ _;exact le_rfl
  rw [a.cost_sum]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (a.middle_pos ht m).le) (a.shifted_lower ht hm)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (a.cost_bound ht he m) (exp_pos _).le
end
end HeatKernel.FirstFoot.Middle.Travel
