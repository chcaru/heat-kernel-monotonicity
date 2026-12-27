/-
The positive excess on the right has an exact improper integral. Its slope attains the full interval.
-/
import FirstFoot.RightMixed
import FirstFoot.IndexedRange

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open MeasureTheory

variable {n j : ℕ} {T D : ℝ}

theorem Sharp.increasing {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Set.Ioi 0))
    (h : StrictMonoOn f (Set.Ioi 0)) (h0 : Tendsto f (𝓝[>] 0) (𝓝 a))
    (ht : Tendsto f atTop (𝓝 b)) : Set.BijOn f (Set.Ioi 0) (Set.Ioo a b) := by
  have hb := Sharp.bijective hc.neg (fun _ hx _ hy hl => neg_lt_neg (h hx hy hl)) h0.neg ht.neg
  refine ⟨fun x hx => ?_,h.injOn,fun y hy => ?_⟩
  · obtain ⟨h1,h2⟩ := hb.mapsTo hx
    exact ⟨neg_lt_neg_iff.mp h2,neg_lt_neg_iff.mp h1⟩
  obtain ⟨x,hx,he⟩ := hb.surjOn (show -y ∈ Set.Ioo (-b) (-a) from ⟨neg_lt_neg hy.2,neg_lt_neg hy.1⟩)
  exact ⟨x,hx,neg_injective he⟩

def rightExcess (hj : j < n-1) (hn : n ≤ 2*j) (hD : D ∈ rightInterval n j) (t : ℝ) :=
  if ht : 0 < t then (windingRight hj hn ht hD).mean - (j:ℝ) else 0

theorem right_slope_limits (hj : j < n-1) (hn : n ≤ 2*j) (hD : D ∈ rightInterval n j) :
    Tendsto (Mixed.indexedSlope (n-1) j D) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (Mixed.indexedSlope (n-1) j D) atTop (𝓝 (-SliceLimit.deficit (n-1) j D)) := by
  obtain ⟨hy,hu⟩ := right_open hj hn hD
  exact ⟨SliceLimit.start_slope (by omega) (by omega) hy hu,SliceLimit.end_slope (by omega) hj.le hy hu⟩

theorem right_integral (hj : j < n-1) (hn : n ≤ 2*j) (hD : D ∈ rightInterval n j) :
    IntegrableOn (rightExcess hj hn hD) (Set.Ioi 0) ∧
      2 * (∫ t in Set.Ioi (0:ℝ), rightExcess hj hn hD t) = -SliceLimit.deficit (n-1) j D := by
  obtain ⟨h0,hTop⟩ := right_slope_limits hj hn hD
  have hl := h0.neg
  rw [neg_zero] at hl
  refine Sharp.integral_from_limits hl hTop.neg (fun t ht => ?_) (fun t ht => ?_)
  · apply (right_mixed hj hn ht hD).neg.congr_deriv
    rw [rightExcess,dif_pos ht]
    ring
  rw [rightExcess,dif_pos ht]
  exact (sub_pos.mpr (right_mean hj hn ht hD).2).le

theorem right_slope_range (hj : j < n-1) (hn : n ≤ 2*j) (hD : D ∈ rightInterval n j) :
    Set.BijOn (Mixed.indexedSlope (n-1) j D) (Set.Ioi 0)
      (Set.Ioo 0 (-SliceLimit.deficit (n-1) j D)) :=
  Sharp.increasing (fun _ ht => (right_mixed hj hn ht hD).continuousAt.continuousWithinAt)
    (right_slope_strictMonoOn hj hn hD) (right_slope_limits hj hn hD).1 (right_slope_limits hj hn hD).2

end
end HeatKernel.FirstFoot
