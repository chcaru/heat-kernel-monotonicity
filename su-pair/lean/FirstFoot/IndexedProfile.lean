/-
The profile at coefficient j and its Gaussian correction, with the score translation proved on the open edge.
-/
import FirstFoot.IndexedIdentity
import FirstFoot.MixedProfile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {y t : ℝ}

def indexedProfile (m j : ℕ) (t y : ℝ) :=
  exp (t * (j+y:ℝ)^2 / (m+1)) * Edge.coeff m t y j / sin (π*y)^m

def indexedCorrected (m j : ℕ) (t y : ℝ) :=
  exp (t*m/(m+1)*(y-j/(m:ℝ))^2) * indexedProfile m j t y

def indexedSlope (m j : ℕ) (y t : ℝ) := deriv (fun u => log (indexedCorrected m j t u)) y

theorem indexed_pos (j : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    0 < indexedProfile m j t y :=
  div_pos (mul_pos (exp_pos _) (Edge.coeff_pos hm ht hy hu _)) (pow_pos (sine hy hu) _)

theorem indexed_corrected_pos (j : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    0 < indexedCorrected m j t y :=
  mul_pos (exp_pos _) (indexed_pos j hm ht hy hu)

theorem log_index (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (fun u => log (Edge.coeff m t u (p+1))) (score m (y+p) t) y := by
  have he : HasDerivAt (fun u => log (Edge.coeff m t u 1)) (score m (y+p) t) (y+p) :=
    (translated_log p hm ht hy hu 0).differentiableAt.hasDerivAt
  have hd := (he.comp y ((hasDerivAt_id' y).add_const (p:ℝ))).sub_const (log (wave m p))
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h0 h1
  simp only [Function.comp_apply,one_translated m p ht,
    log_mul (wave_ne m p) (Edge.coeff_pos hm ht h0 h1 (p+1)).ne',add_sub_cancel_left]

end Mixed

end
end HeatKernel.FirstFoot
