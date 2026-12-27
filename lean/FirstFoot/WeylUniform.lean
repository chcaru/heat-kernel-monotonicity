/-
An everywhere continuous spectral sum on angle lists, in a
polynomial realization. The comparison on the trace hyperplane
uses ordinary alternants and finite differences at the walls.
-/
import FirstFoot.WeylTableBound
import FirstFoot.WeylGaussianBound

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def polySector (hn : 0 < n) (t : ℝ) (h : ℤ) (u : Vec n) :=
  ∑' m : Fiber n h, weight t m.val * polynomial hn m.val u

def polyHeat (hn : 0 < n) (t : ℝ) (u : Vec n) :=
  (∑ h : Fin n, polySector hn t h.val u) / (n.factorial:ℂ)

theorem polySector_cont (hn : 0 < n) (ht : 0 < t) (h : ℤ) :
    Continuous (polySector hn t h) := by
  let C := (n.factorial:ℝ) * exp (loss n h t)
  refine continuous_tsum (fun m : Fiber n h => continuous_const.mul (polynomial_cont hn m.val))
    ((weight_sum (n := n) (half_pos ht) h).norm.mul_left C) ?_
  intro m u
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (polynomial_bound hn m.val u) (norm_nonneg _)) ?_
  have he := weight_drop hn ht m.val
  rw [m.property] at he
  unfold C
  rw [mul_left_comm,mul_assoc (n.factorial:ℝ)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem polyHeat_cont (hn : 0 < n) (ht : 0 < t) : Continuous (polyHeat hn t) :=
  (continuous_finsetSum _ fun h _ => polySector_cont hn ht h.val).div_const _

theorem polySector_clear (hn : 0 < n) (t : ℝ) (h : ℤ) (hu : ∑ i, u i = 0) :
    polySector hn t h u * delta u = sector t u h * delta u := by
  rw [polySector,sector,← tsum_mul_right,← tsum_mul_right]
  refine tsum_congr fun m => ?_
  rw [show summand t u m.val = weight t m.val * character u m.val by
      unfold summand weight; ring,
    mul_assoc,mul_assoc,polynomial_clear hn hu,character_clear hu]

theorem polyHeat_eq (hn : 0 < n) (ht : 0 < t) (hu : ∑ i, u i = 0) :
    polyHeat hn t u = kernel t u := by
  apply recover_walls hn ht hu (polyHeat_cont hn ht).continuousAt
  intro v hv
  simp only [polyHeat,kernel,div_mul_eq_mul_div,sum_mul,polySector_clear hn t _ hv]

end
end HeatKernel.FirstFoot.Weyl
