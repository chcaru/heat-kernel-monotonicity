/-
The projection law uses the same CDF definition in every case, including the central case.
-/
import FirstFoot.OpenLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open ThetaRows

variable {m j : ℕ} {T : ℝ}

theorem projection_inside (hj : 0 < j) (hm : j < m) :
    (j:ℝ)/m ∈ Set.Ioo (0:ℝ) 1 := by
  have hu : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact ⟨by positivity,(div_lt_one hu).mpr (by exact_mod_cast hm)⟩

theorem half_projection (hj : 0 < j) : (j:ℝ)/↑(2*j:ℕ) = 1/2 := by
  push_cast
  field_simp

def projectionLaw (hj : 0 < j) (hm : j < m) (ht : 0 < T) :=
  windingLaw (show 0 < m by omega) hj ht (projection_inside hj hm)

theorem projectionLaw_spec (hj : 0 < j) (hm : j < m) (ht : 0 < T) :
    LawFrom m (j-1) ht ((j:ℝ)/m) (projectionLaw hj hm ht) ∧
    (∀ r, LawFrom m (j-1) ht ((j:ℝ)/m) r → r = projectionLaw hj hm ht) ∧
    (projectionLaw hj hm ht).Full :=
  windingLaw_spec (by omega) hj ht (projection_inside hj hm)

theorem projection_mixed (hj : 0 < j) (hm : j < m) (ht : 0 < T) :
    HasDerivAt (Mixed.indexedSlope m j ((j:ℝ)/m)) (2*((projectionLaw hj hm ht).mean-j)) T :=
  windingLaw_mixed (by omega) hj ht (projection_inside hj hm)

theorem projection_slope_sign (hj : 0 < j) (hm : j < m) (ht : 0 < T) :
    SignType.sign (Mixed.indexedSlope m j ((j:ℝ)/m) T) = SignType.sign (2*(j:ℝ)-m) := by
  rcases lt_trichotomy (2*j) m with h|h|h
  · have hd : (j:ℝ)/m ∈ leftInterval (m+1) j := ⟨(projection_inside hj hm).1,le_rfl⟩
    exact (sign_neg (left_slope_neg hj (by omega) ht hd)).trans (sign_neg
      (sub_neg.mpr (by exact_mod_cast h : 2*(j:ℝ) < m))).symm
  · subst m
    rw [half_projection hj,central_slope hj ht,Nat.cast_mul,Nat.cast_ofNat,sub_self]
  have hd : (j:ℝ)/m ∈ rightInterval (m+1) j := ⟨le_rfl,(projection_inside hj hm).2⟩
  exact (sign_pos (right_slope_pos hm (by omega) ht hd)).trans (sign_pos
    (sub_pos.mpr (by exact_mod_cast h : (m:ℝ) < 2*j))).symm

end
end HeatKernel.FirstFoot
