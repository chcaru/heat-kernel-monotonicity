/-
Location of the unique maximizer including the shift of order 1/m.
-/
import ClassicalGroups.MidVariation

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
def placeCost (C : ℝ) := 121*(C+10000)+144*(C+10000)^2

namespace Fine
variable (W : Fine m T z C)
include W

theorem mean (hw : w ∈ Set.Icc (0:ℝ) 1) (he : variation m T w = 0) :
    ∃ v ∈ Set.Icc (0:ℝ) 1, -variation m T (1/2) = rateOfChange m T v*(w-1/2) := by
  obtain ⟨v,hv,h⟩ := compare_points half_in hw (g := rateOfChange m T) (fun _ hx =>
    W.d_variation hx)
  rw [he,zero_sub] at h
  exact ⟨v,Set.uIcc_subset_Icc half_in hw hv,h⟩

theorem displacement (hw : w ∈ Set.Icc (0:ℝ) 1) (he : variation m T w = 0) :
    |w-1/2| ≤ 2*(C+10000)*unit m := by
  obtain ⟨v,hv,h⟩ := W.mean hw he
  have hd : 1/2 ≤ |rateOfChange m T v| := by
    linarith [neg_le_abs (rateOfChange m T v),W.negative_rate hv]
  have hh := W.half_variation
  rw [← abs_neg,h,abs_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hd (abs_nonneg (w-1/2))]

theorem position (hw : w ∈ Set.Icc (0:ℝ) 1) (he : variation m T w = 0) :
    |w-(1/2-curvature z*unit m/16)| ≤ placeCost C*delta m z*unit m := by
  obtain ⟨v,hv,h⟩ := W.mean hw he
  have hp := W.u_pos
  have hc := W.cost
  have ha := mul_le_mul (W.rate_estimate hv) (W.displacement hw he) (abs_nonneg _)
    (by positivity)
  rw [← abs_mul] at ha
  have hb := mul_le_mul_of_nonneg_left W.u_delta
    (show 0 ≤ 6*(C+10000)^2*unit m by positivity)
  have hd : |2*curvature z*(w-(1/2-curvature z*unit m/16))| ≤
      placeCost C*delta m z*unit m := by
    have ht := W.corrected_variation
    rw [abs_le] at ha ht
    rw [placeCost,abs_le]
    constructor <;> linarith only [ht.1,ht.2,h,ha.1,ha.2,hb]
  rw [abs_mul] at hd
  exact (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ |2*curvature z| by
    linarith [le_abs_self (2*curvature z),(curv_bounds W.toScale).1])).trans hd

end Fine
end
end HeatKernel.FirstFoot.Layer
