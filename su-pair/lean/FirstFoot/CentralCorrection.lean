/-
Removing the shortest Gaussian in inverse time. Both the spatial
logarithmic slope and the two-point ratio cancel the same scalar.
-/
import FirstFoot.CentralProjection
import FirstFoot.RightRange

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Central
noncomputable section

open ThetaRows Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {m : ℕ} {j : ℤ} {D T t : ℝ}

variable {k n : ℕ} {a b : ℝ}

def corrected (m k : ℕ) (T D : ℝ) :=
  exp (T*m/(m+1)*(D-k/(m:ℝ))^2) * Weyl.density (π^2/T) (edge m k D)

def score (m k : ℕ) (D T : ℝ) := deriv (fun y => log (corrected m k T y)) D

def ratio (m k : ℕ) (a b T : ℝ) := corrected m k T b / corrected m k T a

theorem corrected_eq (m k : ℕ) (ht : 0 < T) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    corrected m k T D = multiplier m (π^2/T) * Mixed.indexedCorrected m k T D := by
  rw [corrected,density_edge m k (PhysicalTime.inverse_pos ht) hD,Weyl.reciprocal ht,
    mul_left_comm,Mixed.indexedCorrected,SignedChange.rawZ,Mixed.indexedProfile,Int.cast_natCast]

theorem score_eq (hm : 0 < m) (k : ℕ) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    Set.EqOn (Mixed.indexedSlope m k D) (score m k D) (Set.Ioi 0) := by
  intro T ht
  have he : (fun y => log (corrected m k T y)) =ᶠ[𝓝 D]
      (fun y => log (multiplier m (π^2/T)) + log (Mixed.indexedCorrected m k T y)) := by
    filter_upwards [Ioo_mem_nhds hD.1 hD.2] with y hy
    rw [corrected_eq m k ht hy,log_mul (multiplier_pos m (PhysicalTime.inverse_pos ht)).ne'
      (Mixed.indexed_corrected_pos k hm ht hy.1 hy.2).ne']
  rw [score,Mixed.indexedSlope,he.deriv_eq,deriv_const_add]

theorem score_event (hm : 0 < m) (k : ℕ) (ht : 0 < T) (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    score m k D =ᶠ[𝓝 T] Mixed.indexedSlope m k D := by
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (score_eq hm k hD hs).symm

theorem ratio_eq (m k : ℕ) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    Set.EqOn (fun T => Mixed.indexedCorrected m k T b / Mixed.indexedCorrected m k T a)
      (ratio m k a b) (Set.Ioi 0) := by
  intro T ht
  rw [ratio,corrected_eq m k ht hb,corrected_eq m k ht ha,
    mul_div_mul_left _ _ (multiplier_pos m (PhysicalTime.inverse_pos ht)).ne']

end
end HeatKernel.FirstFoot.Central
