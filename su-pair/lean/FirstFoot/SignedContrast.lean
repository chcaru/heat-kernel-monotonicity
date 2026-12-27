/-
An index contrast has a strictly positive running integral even off the sign segments.
-/
import FirstFoot.SignedLimits

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open SlopeLimit

variable {m j k : ℕ} {D T : ℝ}

def contrast (hm : 0 < m) (hj : 0 < j) (hk : 0 < k) (hD : D ∈ Ioo (0:ℝ) 1) (t : ℝ) :=
  loss hm hk hD t - loss hm hj hD t

def accumulated (m : ℕ) (j k : ℤ) (D t : ℝ) :=
  (level m t D j - level m t D k)/2

theorem slope_gap (hm : 0 < m) (j k : ℕ) (ht : 0 < T) (hD : D ∈ Ioo (0:ℝ) 1) :
    accumulated m j k D T = (Mixed.indexedSlope m j D T-Mixed.indexedSlope m k D T)/2 := by
  rw [SliceLimit.slope_formula j hm ht hD.1 hD.2,SliceLimit.slope_formula k hm ht hD.1 hD.2,
    SliceLimit.score,SliceLimit.score,accumulated]
  ring

theorem accumulated_limit (hm : 0 < m) (hj : 0 < j) (hk : 0 < k) (hD : D ∈ Ioo (0:ℝ) 1) :
    Tendsto (accumulated m j k D) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := ((SliceLimit.start_slope hj hm hD.1 hD.2).sub
    (SliceLimit.start_slope hk hm hD.1 hD.2)).div_const 2
  rw [sub_zero,zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (slope_gap hm j k ht hD).symm

theorem contrast_finite (hm : 0 < m) (hj : 0 < j) (hk : 0 < k) (hD : D ∈ Ioo (0:ℝ) 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, contrast hm hj hk hD t) =
      accumulated m j k D b - accumulated m j k D a := by
  obtain ⟨hi,he⟩ := finite hm hj hD ha hb
  obtain ⟨hi',he'⟩ := finite hm hk hD ha hb
  unfold contrast
  rw [intervalIntegral.integral_sub hi' hi,slope_gap (by omega) j k hb hD,slope_gap (by omega) j k ha hD]
  linarith only [he,he']

theorem running (hm : 0 < m) (hj : 0 < j) (hk : 0 < k) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) :
    Tendsto (fun a => ∫ t in a..T, contrast hm hj hk hD t) (𝓝[>] (0:ℝ))
      (𝓝 (accumulated m j k D T)) := by
  have h := (accumulated_limit (by omega : 0 < m) hj hk hD).const_sub (accumulated m j k D T)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (contrast_finite hm hj hk hD ha ht).symm

end SignedChange

end
end HeatKernel.FirstFoot
