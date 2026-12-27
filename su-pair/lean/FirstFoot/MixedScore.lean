/-
Identify the time derivative of the spatial logarithmic slope of coefficient one.
-/
import FirstFoot.MixedRate

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y : ℝ}

def rowA (m : ℕ) (c y : ℝ) := byTime m (m+1) 0 c y
def rowB (m : ℕ) (c y : ℝ) := byTime m (m+1) 1 c y
def score (m : ℕ) (y t : ℝ) := deriv (fun u => log (Edge.coeff m t u 1)) y
def delta (m : ℕ) (t c y : ℝ) := change (rowA m c y) (rowB m c y) t

theorem at_one (m : ℕ) (ht : 0 < t) (c y : ℝ) :
    (coefficients m 1 (m+1) ht c).f y 0 = -Edge.coeff m t y 1 := by
  rw [coefficient_flip,coefficient_tilt m 1 m ht c,
    show Edge.coeff m t y 1 = middle m ht y 0 from Edge.coeff_eq m ht y 0]
  simp [twist,stretch,middle]

theorem rowA_zero (m : ℕ) (ht : 0 < t) (c y : ℝ) :
    atTime (rowA m c y) t 0 = -Edge.coeff m t y 1 := by
  rw [atTime,rowA,byTime_base _ _ _ _ ht,at_one]

theorem coeff_deriv (m : ℕ) (ht : 0 < t) (c y : ℝ) :
    HasDerivAt (fun u => Edge.coeff m t u 1) (-atTime (rowB m c y) t 0) y := by
  rw [atTime,rowB,byTime_change _ _ _ _ ht]
  apply ((coefficients m 1 (m+1) ht c).deriv 0 y).neg.congr_of_eventuallyEq
  filter_upwards with u
  rw [Pi.neg_apply,at_one,neg_neg]

theorem log_coeff_deriv (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (c : ℝ) :
    HasDerivAt (fun u => log (Edge.coeff m t u 1)) (ratio (rowA m c y) (rowB m c y) t) y := by
  have hp := (Edge.coeff_pos hm ht hy hu 1).ne'
  apply ((coeff_deriv m ht c y).log hp).congr_deriv
  rw [ratio,rowA_zero _ ht,div_neg,neg_div]

theorem score_deriv (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (c : ℝ) :
    HasDerivAt (score m y) (delta m t c y 0) t := by
  have hn : atTime (rowA m c y) t 0 ≠ 0 := by
    rw [rowA_zero _ ht]
    exact neg_ne_zero.mpr (Edge.coeff_pos hm ht hy hu 1).ne'
  apply (ratio_deriv _ _ ht hn).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu'
  exact (log_coeff_deriv hm hu' hy hu c).deriv

end Mixed

end
end HeatKernel.FirstFoot
