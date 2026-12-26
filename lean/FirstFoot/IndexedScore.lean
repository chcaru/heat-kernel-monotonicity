/-
The unnormalized score at a general positive coefficient equals the first score at a translated turn.
-/
import FirstFoot.IntegralCoeff
import FirstFoot.MixedTrace

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t y : ℝ} {m : ℕ}

theorem one_translated (m p : ℕ) (ht : 0 < t) (y : ℝ) :
    Edge.coeff m t (y+p) 1 = wave m p * Edge.coeff m t y (p+1) := by
  rw [← Int.cast_natCast p,coeff_turn m ht,Pi.smul_apply,smul_eq_mul,slide,add_comm (1:ℤ)]

theorem one_ne (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    Edge.coeff m t (y+p) 1 ≠ 0 := by
  rw [one_translated m p ht]
  exact mul_ne_zero (wave_ne _ _) (Edge.coeff_pos hm ht hy hu _).ne'

theorem translated_ne (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (c : ℝ) :
    (A m ht c).f (y+p) 0 ≠ 0 := by
  rw [A,at_one]
  exact neg_ne_zero.mpr (one_ne p hm ht hy hu)

theorem translated_log (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (c : ℝ) :
    HasDerivAt (fun u => log (Edge.coeff m t u 1))
      (ratio (rowA m c (y+p)) (rowB m c (y+p)) t) (y+p) := by
  apply ((coeff_deriv m ht c _).log (one_ne p hm ht hy hu)).congr_deriv
  rw [ratio,rowA_zero _ ht,div_neg,neg_div]

theorem translated_deriv (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (c : ℝ) :
    HasDerivAt (score m (y+p)) (delta m t c (y+p) 0) t := by
  have hn : atTime (rowA m c (y+p)) t 0 ≠ 0 := by
    rw [rowA_zero _ ht]
    exact neg_ne_zero.mpr (one_ne p hm ht hy hu)
  apply (ratio_deriv _ _ ht hn).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu'
  exact (translated_log p hm hu' hy hu c).deriv

end Mixed

end
end HeatKernel.FirstFoot
