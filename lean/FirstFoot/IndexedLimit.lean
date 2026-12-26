/-
The zero-time normalization passes directly from the angular estimate to every corrected slope.
-/
import FirstFoot.IndexedSlope
import FirstFoot.SlopeLimit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

variable {m : ℕ} {y : ℝ}

theorem indexed_zero (p : ℕ) (hm : 0 < m) (hy : 0 < y) (hu : y < 1) :
    Tendsto (Mixed.indexedSlope m (p+1) y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let b := 2*y - 2*((p+1:ℝ)+y)/(m+1)
  have ht : Tendsto (fun t : ℝ => t*b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const b
  have hs := (angular_limit hm hy hu (↑(p+1:ℕ))).add ht
  simp only [zero_add] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : angular m y (↑(p+1:ℕ)) t =
      deriv (fun z => log (Mixed.indexedProfile m (p+1) t z)) y := by
    simp only [angular,edge,Int.cast_natCast,Mixed.indexedProfile]
  change angular m y (↑(p+1:ℕ)) t + t*b = _
  rw [he,(Mixed.indexed_profile_deriv p hm ht hy hu).deriv,Mixed.indexedSlope,
    (Mixed.indexed_corrected_deriv p hm ht hy hu).deriv]
  unfold b
  ring

theorem indexed_neg (p : ℕ) (hm : 0 < m) (hy : 0 < y) (hu : y < 1)
    (h : StrictAntiOn (Mixed.indexedSlope m (p+1) y) (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    Mixed.indexedSlope m (p+1) y t < 0 := by
  have hb : 0 < t/2 := by positivity
  refine (h hb ht (by linarith : t/2 < t)).trans_le ?_
  apply ge_of_tendsto (indexed_zero p hm hy hu)
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  exact (h hs.1 hb hs.2).le

end SlopeLimit

end
end HeatKernel.FirstFoot
