/-
Classification of every inner projection by the same algebraic sign.
-/
import FirstFoot.OpenProjection

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open ThetaRows SignType

variable {m j : ℕ} {T : ℝ}

theorem projection_mixed_sign (hj : 0 < j) (hm : j < m) (ht : 0 < T) :
    sign (deriv (Mixed.indexedSlope m j ((j:ℝ)/m)) T) = sign (2*(j:ℝ)-m) := by
  rcases lt_trichotomy (2*j) m with h|h|h
  · have hd : (j:ℝ)/m ∈ leftInterval (m+1) j := ⟨(projection_inside hj hm).1,le_rfl⟩
    exact (sign_neg (left_mixed_neg hj (by omega) ht hd)).trans (sign_neg
      (sub_neg.mpr (by exact_mod_cast h : 2*(j:ℝ) < m))).symm
  · subst m
    rw [half_projection hj,(central_mixed hj ht).deriv,Nat.cast_mul,Nat.cast_ofNat,sub_self]
  have hd : (j:ℝ)/m ∈ rightInterval (m+1) j := ⟨le_rfl,(projection_inside hj hm).2⟩
  exact (sign_pos (right_mixed_pos hm (by omega) ht hd)).trans (sign_pos
    (sub_pos.mpr (by exact_mod_cast h : (m:ℝ) < 2*j))).symm

theorem projection_mean_sign (hj : 0 < j) (hm : j < m) (ht : 0 < T) :
    sign ((projectionLaw hj hm ht).mean-j) = sign (2*(j:ℝ)-m) := by
  have h := projection_mixed_sign hj hm ht
  rwa [(projection_mixed hj hm ht).deriv,sign_mul,sign_pos (by norm_num : (0:ℝ) < 2),one_mul] at h

theorem projection_uncorrected (hj : 0 < j) (hm : j < m) (ht : 0 < T) :
    HasDerivAt (fun y => log (Mixed.indexedProfile m j T y))
      (Mixed.indexedSlope m j ((j:ℝ)/m) T) ((j:ℝ)/m) := by
  obtain ⟨h0,h1⟩ := projection_inside hj hm
  cases j with
  | zero => omega
  | succ p =>
    have hp : 0 < m := by omega
    refine (Mixed.indexed_profile_deriv p hp ht h0 h1).congr_deriv ?_
    rw [Mixed.indexedSlope,(Mixed.indexed_corrected_deriv p hp ht h0 h1).deriv,Nat.cast_succ]
    have hu : (0:ℝ) < m := by positivity
    field_simp

theorem projection_response (hj : 0 < j) (hm : j < m) (ht : 0 < T) :
    HasDerivAt (fun t => deriv (fun y => log (Mixed.indexedProfile m j t y)) ((j:ℝ)/m))
      (2*((projectionLaw hj hm ht).mean-j)) T := by
  apply (projection_mixed hj hm ht).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with t hs
  exact (projection_uncorrected hj hm hs).deriv

end
end HeatKernel.FirstFoot
